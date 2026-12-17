//! ICS-07 update encoding for the two RPC views in CometBFT PR #6222.
//!
//! tendermint-rs only understands the legacy validator key and signature.
//! Decode the common fields with its serializers and model the extended
//! messages here. Keep the resulting Any opaque all the way to the SDK.

use std::collections::HashSet;

use ibc_proto::google::protobuf::Any;
use ibc_proto::ibc::core::client::v1::Height as RawHeight;
use prost::Message;
use serde::Deserialize as _;
use serde_derive::Deserialize;
use serde_json::Value;
use tendermint::crypto::{default::Sha256, Sha256 as _};
use tendermint::merkle::simple_hash_from_byte_vectors;
use tendermint_proto::{
    google::protobuf::Timestamp,
    serializers::{bytes::base64string, bytes::hexstring, from_str},
    types::{BlockId, BlockIdFlag, Header},
};

use super::header::TENDERMINT_HEADER_TYPE_URL;
use crate::core::ics24_host::identifier::ChainId;
use crate::Height;

const ML_DSA_65_KEY: usize = 1952;
const ML_DSA_65_SIGNATURE: usize = 3309;
const PAIRED_KEY: usize = ML_DSA_65_KEY + 32 + 8;

#[derive(Clone, PartialEq, Message)]
struct UpdateHeader {
    #[prost(message, required, tag = "1")]
    signed_header: SignedHeader,
    #[prost(message, required, tag = "2")]
    validator_set: ValidatorSet,
    #[prost(message, required, tag = "3")]
    trusted_height: RawHeight,
    #[prost(message, required, tag = "4")]
    trusted_validators: ValidatorSet,
}

#[derive(Clone, PartialEq, Message, Deserialize)]
struct SignedHeader {
    #[prost(message, required, tag = "1")]
    header: Header,
    #[prost(message, required, tag = "2")]
    commit: Commit,
    #[prost(message, optional, tag = "3")]
    hashed_params: Option<HashedParams>,
}

#[derive(Clone, PartialEq, Message, Deserialize)]
struct HashedParams {
    #[prost(int64, tag = "1")]
    #[serde(with = "from_str", default)]
    block_max_bytes: i64,
    #[prost(int64, tag = "2")]
    #[serde(with = "from_str", default)]
    block_max_gas: i64,
    #[prost(bytes, tag = "3")]
    #[serde(with = "base64string")]
    pq_validators_hash: Vec<u8>,
    #[prost(bytes, tag = "4")]
    #[serde(with = "base64string")]
    pq_next_validators_hash: Vec<u8>,
}

#[derive(Clone, PartialEq, Message, Deserialize)]
struct Commit {
    #[prost(int64, tag = "1")]
    #[serde(with = "from_str")]
    height: i64,
    #[prost(int32, tag = "2")]
    round: i32,
    #[prost(message, required, tag = "3")]
    block_id: BlockId,
    #[prost(message, repeated, tag = "4")]
    signatures: Vec<CommitSig>,
}

#[derive(Clone, PartialEq, Message, Deserialize)]
struct CommitSig {
    #[prost(enumeration = "BlockIdFlag", tag = "1")]
    block_id_flag: i32,
    #[prost(bytes, tag = "2")]
    #[serde(with = "hexstring")]
    validator_address: Vec<u8>,
    #[prost(message, required, tag = "3")]
    timestamp: Timestamp,
    #[prost(bytes, tag = "4")]
    #[serde(with = "base64string")]
    signature: Vec<u8>,
    #[prost(bytes, tag = "5")]
    #[serde(with = "base64string", default)]
    legacy_signature: Vec<u8>,
}

#[derive(Clone, PartialEq, Message)]
struct ValidatorSet {
    #[prost(message, repeated, tag = "1")]
    validators: Vec<Validator>,
    #[prost(message, required, tag = "2")]
    proposer: Validator,
    // CometBFT omits total_voting_power and recomputes it at verification.
}

#[derive(Clone, PartialEq, Message, Deserialize)]
struct Validator {
    #[prost(bytes, tag = "1")]
    #[serde(with = "hexstring")]
    address: Vec<u8>,
    #[prost(message, required, tag = "2")]
    pub_key: PublicKey,
    #[prost(int64, tag = "3")]
    #[serde(with = "from_str")]
    voting_power: i64,
    #[prost(int64, tag = "4")]
    #[serde(with = "from_str", default)]
    proposer_priority: i64,
}

#[derive(Clone, PartialEq, Message, Deserialize)]
#[serde(transparent)]
struct PublicKey {
    #[prost(oneof = "Key", tags = "1, 6")]
    sum: Option<Key>,
}

#[derive(Clone, PartialEq, prost::Oneof, Deserialize)]
#[serde(tag = "type", content = "value")]
enum Key {
    #[prost(bytes, tag = "1")]
    #[serde(rename = "tendermint/PubKeyEd25519", with = "base64string")]
    Ed25519(Vec<u8>),
    #[prost(bytes, tag = "6")]
    #[serde(rename = "cometbft/PubKeyMlDsa65Ed25519", with = "base64string")]
    Paired(Vec<u8>),
}

#[derive(Clone, PartialEq, Message)]
struct SimpleValidator {
    #[prost(message, required, tag = "1")]
    pub_key: PublicKey,
    #[prost(int64, tag = "2")]
    voting_power: i64,
}

impl PublicKey {
    // Paired key = packed ML-DSA-65 || Ed25519 || big-endian disable height.
    fn identity(&self) -> Result<(&[u8], Option<i64>), String> {
        match &self.sum {
            Some(Key::Ed25519(key)) if key.len() == 32 => Ok((key, None)),
            Some(Key::Paired(key)) if key.len() == PAIRED_KEY => {
                let (primary, rest) = key.split_at(ML_DSA_65_KEY);
                let (ed, height) = rest.split_at(32);
                let sunset = i64::from_be_bytes(height.try_into().map_err(|_| "invalid sunset")?);
                if sunset < 0 || primary.iter().all(|&b| b == 0) {
                    return Err("invalid ML-DSA key or sunset".into());
                }
                Ok((ed, Some(sunset)))
            }
            _ => Err("missing or malformed public key".into()),
        }
    }
}

impl ValidatorSet {
    fn parse(values: &[Value], proposer: Option<&[u8]>) -> Result<Self, String> {
        let validators: Vec<Validator> = values
            .iter()
            .map(|v| Validator::deserialize(v).map_err(|e| format!("invalid validator: {e}")))
            .collect::<Result<_, _>>()?;
        let first = validators.first().ok_or("empty validator set")?;
        let (_, mode) = first.pub_key.identity()?;
        let mut seen = HashSet::new();
        for val in &validators {
            let (ed, sunset) = val.pub_key.identity()?;
            if mode != sunset
                || val.voting_power <= 0
                || ed.iter().all(|&b| b == 0)
                || val.address != Sha256::digest(ed)[..20]
                || !seen.insert(&val.address)
            {
                return Err("inconsistent validator identity, voting power or sunset".into());
            }
        }
        // The trusted set RPC has no proposer field. ICS-07 only needs a
        // member of that set, and excludes proposer metadata from its hash.
        let proposer = match proposer {
            Some(addr) => validators
                .iter()
                .find(|v| v.address == addr)
                .ok_or("header proposer missing from validator set")?,
            None => first,
        }
        .clone();
        Ok(Self {
            validators,
            proposer,
        })
    }

    fn root(&self, project: bool) -> Result<[u8; 32], String> {
        let mut leaves = Vec::with_capacity(self.validators.len());
        for v in &self.validators {
            let pub_key = if project {
                PublicKey {
                    sum: Some(Key::Ed25519(v.pub_key.identity()?.0.to_vec())),
                }
            } else {
                v.pub_key.clone()
            };
            leaves.push(
                SimpleValidator {
                    pub_key,
                    voting_power: v.voting_power,
                }
                .encode_to_vec(),
            );
        }
        Ok(simple_hash_from_byte_vectors::<Sha256>(&leaves))
    }
}

impl SignedHeader {
    fn check(&self, set: &ValidatorSet) -> Result<(), String> {
        let (_, sunset) = set.proposer.pub_key.identity()?;
        let dual = sunset.is_some_and(|s| s == 0 || self.header.height < s);
        if let Some(params) = &self.hashed_params {
            if params.pq_validators_hash != set.root(false)?
                || params.pq_next_validators_hash.len() != 32
                || self.header.consensus_hash != Sha256::digest(params.encode_to_vec())
            {
                return Err("native validator commitments do not match header".into());
            }
        } else if sunset.is_some() {
            return Err("missing paired consensus hash preimage".into());
        }
        if self.header.validators_hash != set.root(dual)? {
            return Err("validator set does not match header".into());
        }
        let header = tendermint::block::Header::try_from(self.header.clone())
            .map_err(|e| format!("invalid header: {e}"))?;
        if self.commit.block_id.hash != header.hash().as_bytes() {
            return Err("commit does not identify this header".into());
        }
        if self.commit.signatures.len() != set.validators.len() {
            return Err("wrong number of signatures".into());
        }
        let signature_len = if sunset.is_some() {
            ML_DSA_65_SIGNATURE
        } else {
            64
        };
        for (sig, val) in self.commit.signatures.iter().zip(&set.validators) {
            let valid = match sig.block_id_flag() {
                BlockIdFlag::Absent => {
                    sig.validator_address.is_empty()
                        && sig.signature.is_empty()
                        && sig.legacy_signature.is_empty()
                }
                BlockIdFlag::Commit | BlockIdFlag::Nil => {
                    sig.validator_address == val.address
                        && sig.signature.len() == signature_len
                        && sig.legacy_signature.len() == if dual { 64 } else { 0 }
                }
                BlockIdFlag::Unknown => false,
            };
            if !valid {
                return Err("invalid commit signature layout or validator order".into());
            }
        }
        Ok(())
    }
}

/// Build an ICS-07 header from the RPC result object and two ordered sets of
/// validator records. Fetch the trusted set at trusted height + 1. During
/// initial migration its view must match the destination's stored trust anchor.
/// This checks wire consistency. The destination verifies signatures and trust.
pub fn encode_header(
    chain_id: &str,
    trusted_height: Height,
    target_height: Height,
    commit: &Value,
    validators: &[Value],
    trusted_validators: &[Value],
) -> Result<Any, String> {
    let signed_header = SignedHeader::deserialize(&commit["signed_header"])
        .map_err(|e| format!("invalid signed header: {e}"))?;
    let h = &signed_header.header;
    if h.chain_id != chain_id
        || ChainId::chain_version(chain_id) != target_height.revision_number()
        || trusted_height.revision_number() != target_height.revision_number()
        || trusted_height >= target_height
        || u64::try_from(h.height) != Ok(target_height.revision_height())
        || h.height != signed_header.commit.height
    {
        return Err("chain ID, trusted height or target height mismatch".into());
    }
    let validator_set = ValidatorSet::parse(validators, Some(&h.proposer_address))?;
    signed_header.check(&validator_set)?;
    let update = UpdateHeader {
        signed_header,
        validator_set,
        trusted_height: trusted_height.into(),
        trusted_validators: ValidatorSet::parse(trusted_validators, None)?,
    };
    Ok(Any {
        type_url: TENDERMINT_HEADER_TYPE_URL.to_string(),
        value: update.encode_to_vec(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use subtle_encoding::base64;
    use tendermint_testgen::{Generator, LightBlock};

    fn b64(bytes: impl AsRef<[u8]>) -> String {
        String::from_utf8(base64::encode(bytes)).unwrap()
    }

    // Construct a dual-signed wire fixture from an ordinary testgen block.
    // Signature contents are placeholders. Authentication belongs to ICS-07.
    fn fixture() -> (Value, Vec<Value>, Vec<Value>) {
        let block = LightBlock::new_default(8).generate().unwrap();
        let mut response = json!({"signed_header": block.signed_header});
        let validators = block
            .validators
            .validators()
            .iter()
            .map(|v| {
                let val: tendermint_proto::types::Validator = v.clone().into();
                json!(val)
            })
            .collect::<Vec<_>>();
        let mut paired = validators.clone();
        for val in &mut paired {
            let mut key = vec![42; ML_DSA_65_KEY];
            key.extend(base64::decode(val["pub_key"]["value"].as_str().unwrap()).unwrap());
            key.extend_from_slice(&10_i64.to_be_bytes());
            val["pub_key"] = json!({"type": "cometbft/PubKeyMlDsa65Ed25519", "value": b64(key)});
        }

        let signed = &mut response["signed_header"];
        let root = ValidatorSet::parse(&paired, None)
            .unwrap()
            .root(false)
            .unwrap();
        let params = json!({
            "block_max_bytes": "55600190", "block_max_gas": "-1",
            "pq_validators_hash": b64(root), "pq_next_validators_hash": b64(root)
        });
        let encoded = HashedParams::deserialize(&params).unwrap().encode_to_vec();
        signed["hashed_params"] = params;
        signed["header"]["consensus_hash"] =
            json!(tendermint::Hash::Sha256(Sha256::digest(encoded)));
        let header: tendermint::block::Header =
            serde_json::from_value(signed["header"].clone()).unwrap();
        signed["commit"]["block_id"]["hash"] = json!(header.hash());
        for sig in signed["commit"]["signatures"].as_array_mut().unwrap() {
            sig["legacy_signature"] = sig["signature"].take();
            sig["signature"] = json!(b64([42u8; ML_DSA_65_SIGNATURE]));
        }
        (response, validators, paired)
    }

    fn encode(commit: &Value, current: &[Value], trusted: &[Value]) -> Result<Any, String> {
        encode_header(
            "test-chain",
            Height::new(0, 7).unwrap(),
            Height::new(0, 8).unwrap(),
            commit,
            current,
            trusted,
        )
    }

    #[test]
    fn preserves_paired_and_projected_views() {
        let (mut res, ed, paired) = fixture();
        let native = encode(&res, &paired, &paired).unwrap();
        assert_eq!(native.type_url, TENDERMINT_HEADER_TYPE_URL);
        let wire = UpdateHeader::decode(native.value.as_slice()).unwrap();
        assert_eq!(wire.trusted_height.revision_height, 7);
        assert_eq!(wire.validator_set, wire.trusted_validators);
        assert_eq!(wire.signed_header.hashed_params.unwrap().block_max_gas, -1);
        assert_eq!(
            wire.signed_header.commit.signatures[0]
                .legacy_signature
                .len(),
            64
        );
        assert_eq!(
            wire.signed_header.commit.signatures[0].signature.len(),
            ML_DSA_65_SIGNATURE
        );

        let signed = &mut res["signed_header"];
        signed["hashed_params"].take();
        for sig in signed["commit"]["signatures"].as_array_mut().unwrap() {
            sig["signature"] = sig["legacy_signature"].take();
        }
        let legacy = encode(&res, &ed, &ed).unwrap();
        let standard =
            ibc_proto::ibc::lightclients::tendermint::v1::Header::decode(legacy.value.as_slice())
                .unwrap();
        assert_eq!(standard.encode_to_vec(), legacy.value);
        assert!(encode(&res, &paired, &paired).is_err());
    }

    #[test]
    fn rejects_unbound_or_malformed_input() {
        let (mut res, ed, mut paired) = fixture();
        assert!(encode(&res, &ed, &ed).is_err());
        assert!(encode(&res, &paired, &[]).is_err());
        let signed = &mut res["signed_header"];
        signed["commit"]["height"] = json!("7");
        assert!(encode(&res, &paired, &paired).is_err());
        res["signed_header"]["commit"]["height"] = json!("8");
        res["signed_header"]["hashed_params"]["pq_next_validators_hash"] = json!(b64([0; 32]));
        assert!(encode(&res, &paired, &paired).is_err());
        paired[0]["pub_key"]["value"] = json!(b64([0; 32]));
        assert!(ValidatorSet::parse(&paired, None).is_err());
    }
}
