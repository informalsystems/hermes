//! One-shot message builder for the loopback PQ interop testnet. Reads JSON
//! from stdin and returns a hex-encoded SDK message. The harness owns signing
//! keys and broadcasts the message. The receiving chain verifies each proof.
#![forbid(unsafe_code)]

use std::{
    error::Error,
    io::{self, Read, Write},
    net::{SocketAddr, TcpStream},
    time::Duration,
};

use ibc_proto::ibc::core::channel::v1::Packet as RawPacket;
use ibc_relayer_types::{
    clients::ics07_tendermint::paired::encode_header,
    core::{
        ics02_client::msgs::update_client::MsgUpdateClient,
        ics04_channel::{
            msgs::{acknowledgement::MsgAcknowledgement, recv_packet::MsgRecvPacket},
            packet::Packet,
        },
        ics23_commitment::merkle::convert_tm_to_ics_merkle_proof,
        ics24_host::{
            identifier::ChainId,
            path::{AcksPath, CommitmentsPath, Path, IBC_QUERY_PATH},
        },
    },
    proofs::Proofs,
    signer::Signer,
    tx_msg::Msg,
    Height,
};
use prost::Message;
use serde::Deserialize;
use serde_json::{json, Value};
use subtle_encoding::{base64, hex};
use tendermint::merkle::proof::ProofOps;

type Result<T> = std::result::Result<T, Box<dyn Error>>;
const LIMIT: u64 = 8 * 1024 * 1024;
const TIMEOUT: Duration = Duration::from_secs(5);

#[derive(Deserialize)]
struct Request {
    rpc: String,
    chain_id: String,
    signer: String,
    target: u64,
    #[serde(flatten)]
    action: Action,
}

#[derive(Deserialize)]
#[serde(tag = "action", rename_all = "lowercase")]
enum Action {
    Update {
        client_id: String,
        trusted: u64,
        native: bool,
        trusted_native: bool,
    },
    Recv {
        packet: String,
    },
    Ack {
        packet: String,
        ack: String,
    },
}

struct Rpc(SocketAddr);

impl Rpc {
    fn new(url: &str) -> Result<Self> {
        let address: SocketAddr = url
            .strip_prefix("http://")
            .or_else(|| url.strip_prefix("tcp://"))
            .ok_or("expected an HTTP or TCP RPC URL")?
            .trim_end_matches('/')
            .parse()?;
        if !address.ip().is_loopback() {
            return Err("the testnet helper only connects to loopback addresses".into());
        }
        Ok(Self(address))
    }

    fn call(&self, method: &str, params: Value) -> Result<Value> {
        let body = json!({"jsonrpc":"2.0", "id":1, "method":method, "params":params}).to_string();
        let mut stream = TcpStream::connect_timeout(&self.0, TIMEOUT)?;
        stream.set_read_timeout(Some(TIMEOUT))?;
        stream.set_write_timeout(Some(TIMEOUT))?;
        // CometBFT serves HTTP/1.0 replies delimited by connection close.
        write!(
            stream,
            "POST / HTTP/1.0\r\nHost: {}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
            self.0, body.len()
        )?;
        let mut reply = String::new();
        stream.take(LIMIT + 1).read_to_string(&mut reply)?;
        if reply.len() as u64 > LIMIT {
            return Err("RPC response over limit".into());
        }
        let (headers, body) = reply.split_once("\r\n\r\n").ok_or("missing HTTP headers")?;
        if headers.split_whitespace().nth(1) != Some("200") {
            return Err(format!(
                "{method} HTTP error: {}",
                headers.lines().next().unwrap_or("")
            )
            .into());
        }
        let mut response: Value = serde_json::from_str(body)?;
        if response["id"] != 1 || !response["result"].is_object() {
            return Err(format!("{method} RPC error: {}", response["error"]).into());
        }
        Ok(response["result"].take())
    }

    fn validators(&self, height: u64, native: bool) -> Result<Vec<Value>> {
        let method = if native {
            "pq_validators"
        } else {
            "validators"
        };
        let mut validators = Vec::new();
        let mut expected = None;
        for page in 1..=100 {
            let response = self.call(
                method,
                json!({
                    "height":height.to_string(), "page":page.to_string(), "per_page":"100"
                }),
            )?;
            let vals = response["validators"]
                .as_array()
                .ok_or("missing validators")?;
            let total: usize = response["total"].as_str().ok_or("missing total")?.parse()?;
            if response["block_height"] != height.to_string()
                || vals.is_empty()
                || vals.len() > 100
                || response["count"] != vals.len().to_string()
                || *expected.get_or_insert(total) != total
                || validators.len() + vals.len() > total
            {
                return Err(format!("inconsistent {method} response at {height}").into());
            }
            validators.extend_from_slice(vals);
            if validators.len() == total {
                return Ok(validators);
            }
        }
        Err("validator set exceeds testnet limit".into())
    }

    fn proof(&self, path: Path, target: Height) -> Result<Proofs> {
        let key = path.into_bytes();
        // Block H commits the application root after executing block H-1.
        let height = target.revision_height() - 1;
        let response = self.call(
            "abci_query",
            json!({
                "path":format!("/{IBC_QUERY_PATH}"),
                "data":String::from_utf8(hex::encode_upper(&key))?,
                "height":height.to_string(), "prove":true,
            }),
        )?;
        parse_proof(&response["response"], &key, target)
    }
}

fn parse_proof(response: &Value, key: &[u8], target: Height) -> Result<Proofs> {
    if response["code"] != 0 || response["height"] != (target.revision_height() - 1).to_string() {
        return Err(format!("query failed or wrong proof height: {}", response["log"]).into());
    }
    if base64::decode(response["key"].as_str().ok_or("no key")?)? != key
        || base64::decode(response["value"].as_str().ok_or("no value")?)?.is_empty()
    {
        return Err("missing packet commitment or acknowledgement".into());
    }
    let ops: ProofOps = serde_json::from_value(
        response
            .get("proofOps")
            .unwrap_or(&response["proof_ops"])
            .clone(),
    )?;
    if ops.ops.len() != 2 || ops.ops[0].key != key || ops.ops[1].key != b"ibc" {
        return Err("unexpected IBC proof path".into());
    }
    let proof = convert_tm_to_ics_merkle_proof(&ops)?;
    if proof
        .proofs
        .iter()
        .any(|p| !matches!(p.proof, Some(ics23::commitment_proof::Proof::Exist(_))))
    {
        return Err("expected two membership proofs".into());
    }
    Ok(Proofs::new(
        proof.try_into()?,
        None,
        None,
        None,
        None,
        target,
    )?)
}

fn decode_packet(packet: &str) -> Result<Packet> {
    Ok(RawPacket::decode(hex::decode(packet.to_ascii_lowercase())?.as_slice())?.try_into()?)
}

fn build(req: Request) -> Result<Vec<u8>> {
    let rpc = Rpc::new(&req.rpc)?;
    let revision = ChainId::from_string(&req.chain_id).version();
    let signer: Signer = req.signer.parse()?;
    if req.target < 2 || req.target > i64::MAX as u64 {
        return Err("target must commit a positive application height".into());
    }
    let target = Height::new(revision, req.target)?;
    match req.action {
        Action::Update {
            client_id,
            trusted,
            native,
            trusted_native,
        } => {
            if trusted >= req.target || (trusted_native && !native) {
                return Err("invalid trusted height or attempted downgrade".into());
            }
            let trusted_height = Height::new(revision, trusted)?;
            let method = if native { "pq_commit" } else { "commit" };
            let commit = rpc.call(method, json!({"height":req.target.to_string()}))?;
            // The driver selects native mode starting at the transition
            // block, and never falls back to the projected RPC on failure.
            if native != commit["signed_header"]["hashed_params"].is_object() {
                return Err("commit view does not match requested signing mode".into());
            }
            let validators = rpc.validators(req.target, native)?;
            let trusted_validators = rpc.validators(trusted + 1, trusted_native)?;
            let header = encode_header(
                &req.chain_id,
                trusted_height,
                target,
                &commit,
                &validators,
                &trusted_validators,
            )?;
            Ok(MsgUpdateClient::new(client_id.parse()?, header, signer).get_sign_bytes())
        }
        Action::Recv { packet } => {
            let packet = decode_packet(&packet)?;
            let path = CommitmentsPath {
                port_id: packet.source_port.clone(),
                channel_id: packet.source_channel.clone(),
                sequence: packet.sequence,
            };
            let proofs = rpc.proof(path.into(), target)?;
            Ok(MsgRecvPacket::new(packet, proofs, signer).get_sign_bytes())
        }
        Action::Ack { packet, ack } => {
            let packet = decode_packet(&packet)?;
            let ack = hex::decode(ack.to_ascii_lowercase())?;
            if ack.is_empty() {
                return Err("empty acknowledgement".into());
            }
            let path = AcksPath {
                port_id: packet.destination_port.clone(),
                channel_id: packet.destination_channel.clone(),
                sequence: packet.sequence,
            };
            let proofs = rpc.proof(path.into(), target)?;
            Ok(MsgAcknowledgement::new(packet, ack.into(), proofs, signer).get_sign_bytes())
        }
    }
}

fn main() -> Result<()> {
    let request = serde_json::from_reader(io::stdin().lock().take(LIMIT))?;
    let msg = build(request)?;
    println!("{}", String::from_utf8(hex::encode(msg))?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ibc_proto::ibc::core::channel::v1::{
        MsgAcknowledgement as RawAck, MsgRecvPacket as RawRecv,
    };
    use std::{
        io::{BufRead, BufReader},
        net::TcpListener,
        thread,
    };

    #[test]
    fn rejects_non_local_rpc_and_downgrades() {
        assert!(Rpc::new("http://192.0.2.1:26657").is_err());
        assert!(Rpc::new("http://localhost:26657").is_err());
        let req = serde_json::from_value(json!({
            "rpc": "http://127.0.0.1:26657", "chain_id": "hub-1",
            "action": "update", "client_id":"07-tendermint-0", "signer": "relayer",
            "trusted": 3, "target": 5, "native": false, "trusted_native": true,
        }))
        .unwrap();
        assert!(build(req).unwrap_err().to_string().contains("downgrade"));
    }

    fn mock_query(key: &'static str) -> (String, thread::JoinHandle<()>) {
        let socket = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", socket.local_addr().unwrap());
        let server = thread::spawn(move || {
            let (mut stream, _) = socket.accept().unwrap();
            stream.set_read_timeout(Some(TIMEOUT)).unwrap();
            let mut reader = BufReader::new(&stream);
            let mut size = 0;
            loop {
                let mut line = String::new();
                assert!(reader.read_line(&mut line).unwrap() > 0);
                if line == "\r\n" {
                    break;
                }
                if let Some(length) = line.strip_prefix("Content-Length: ") {
                    size = length.trim().parse().unwrap();
                }
            }
            let mut payload = vec![0; size];
            reader.read_exact(&mut payload).unwrap();
            let request: Value = serde_json::from_slice(&payload).unwrap();
            assert_eq!(request["method"], "abci_query");
            assert_eq!(
                request["params"],
                json!({
                    "path":"/store/ibc/key", "height":"13", "prove":true,
                    "data":String::from_utf8(hex::encode_upper(key)).unwrap()
                })
            );
            // Empty ExistenceProof messages only exercise the relay codec.
            // Live chain verification exercises the proof contents.
            let key = String::from_utf8(base64::encode(key)).unwrap();
            let reply = json!({"id":1, "result":{"response":{
                "height":"13", "code":0, "key":key, "value":"AQ==",
                "proofOps":{"ops":[
                    {"type":"ics23:iavl", "key":key, "data":"CgA="},
                    {"type":"ics23:simple", "key":"aWJj", "data":"CgA="}
                ]}
            }}});
            write!(stream, "HTTP/1.0 200 OK\r\n\r\n{reply}").unwrap();
        });
        (url, server)
    }

    #[test]
    fn recv_and_ack_use_counterparty_paths_and_correct_height() {
        let packet = RawPacket {
            sequence: 12,
            source_port: "transfer".into(),
            source_channel: "channel-2".into(),
            destination_port: "transfer".into(),
            destination_channel: "channel-5".into(),
            data: vec![1],
            timeout_timestamp: 1_000_000,
            ..Default::default()
        };
        for (action, path) in [
            (
                "recv",
                "commitments/ports/transfer/channels/channel-2/sequences/12",
            ),
            ("ack", "acks/ports/transfer/channels/channel-5/sequences/12"),
        ] {
            let (rpc, server) = mock_query(path);
            let msg = build(
                serde_json::from_value(json!({
                    "action":action, "rpc":rpc, "chain_id":"hub-7", "target":14,
                    "packet":String::from_utf8(hex::encode(packet.encode_to_vec())).unwrap(),
                    "signer":"relayer", "ack":"0102"
                }))
                .unwrap(),
            )
            .unwrap();
            server.join().unwrap();
            let height = if action == "recv" {
                let recv = RawRecv::decode(msg.as_slice()).unwrap();
                assert_eq!(recv.packet.unwrap().sequence, 12);
                assert!(!recv.proof_commitment.is_empty());
                recv.proof_height.unwrap()
            } else {
                let ack = RawAck::decode(msg.as_slice()).unwrap();
                assert_eq!(ack.acknowledgement, vec![1, 2]);
                assert!(!ack.proof_acked.is_empty());
                ack.proof_height.unwrap()
            };
            assert_eq!((height.revision_number, height.revision_height), (7, 14));
        }
    }
}
