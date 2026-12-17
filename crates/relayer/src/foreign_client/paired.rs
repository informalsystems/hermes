//! Native ICS-07 update construction for CometBFT PR #6222. Keep the extended
//! SignedHeader opaque to tendermint-rs, which would drop the new fields.

use anyhow::{bail, ensure, Context, Result};
use ibc_proto::google::protobuf::Any;
use ibc_relayer_types::clients::ics07_tendermint::paired::encode_header;
use ibc_relayer_types::core::ics24_host::identifier::ClientId;
use ibc_relayer_types::timestamp::Timestamp;
use ibc_relayer_types::Height;
use serde_json::{json, Value};
use tendermint_rpc::HttpClient;

use super::{ForeignClient, ForeignClientError};
use crate::chain::cosmos::{config::CosmosSdkConfig, query::abci_query};
use crate::chain::handle::ChainHandle;
use crate::chain::requests::QueryHeight;
use crate::config::ChainConfig;
use crate::util::block_on;

impl<DstChain: ChainHandle, SrcChain: ChainHandle> ForeignClient<DstChain, SrcChain> {
    pub(super) fn paired_headers(
        &self,
        trusted: Height,
        target: Height,
    ) -> Result<Option<(Vec<Any>, Timestamp)>, ForeignClientError> {
        let failure = |description| {
            ForeignClientError::paired_update(self.id.clone(), self.dst_chain.id(), description)
        };
        let ChainConfig::CosmosSdk(dst) = self
            .dst_chain
            .config()
            .map_err(|e| failure(e.to_string()))?
        else {
            return Ok(None);
        };
        let Some(&activation) = dst.paired_clients.get(&self.id) else {
            return Ok(None);
        };

        let ChainConfig::CosmosSdk(src) = self
            .src_chain
            .config()
            .map_err(|e| failure(e.to_string()))?
        else {
            return Err(failure("paired updates require a Cosmos SDK source".into()));
        };

        block_on(build(&src, &dst, &self.id, trusted, target, activation))
            .map_err(|e| failure(format!("{e:#}")))
    }
}

// This read only chooses which proof to build. The on-chain verifier checks
// the actual lock and trusted roots atomically with the submitted message.
async fn is_locked(dst: &CosmosSdkConfig, client: &ClientId) -> Result<bool> {
    let rpc = HttpClient::builder(dst.rpc_addr.clone().try_into()?)
        .timeout(dst.rpc_timeout)
        .build()?;
    let response = abci_query(
        &rpc,
        &dst.rpc_addr,
        format!("/store/{}/key", dst.store_prefix),
        format!("clients/{client}/pairedConsensus"),
        QueryHeight::Latest.into(),
        false,
    )
    .await
    .context("querying native client status")?;
    match response.value.as_slice() {
        [] => Ok(false),
        [1] => Ok(true),
        _ => bail!("unexpected pairedConsensus metadata"),
    }
}

#[derive(Debug, PartialEq)]
struct Step {
    trusted: Height,
    target: Height,
    // For a first update *during* the dual-signed window, the destination
    // still stores the ordinary Ed25519 root at trusted+1. The update itself
    // must always include both the native commit and its ConsensusHash proof.
    legacy_anchor: bool,
}

fn steps(trusted: Height, target: Height, activation: u64, locked: bool) -> Result<Vec<Step>> {
    ensure!(
        trusted.revision_number() == target.revision_number() && trusted < target,
        "expected increasing heights in one revision"
    );
    ensure!(
        (2..=i64::MAX as u64).contains(&activation),
        "invalid activation height"
    );
    let bridge = Height::new(target.revision_number(), activation - 1)?;
    if locked {
        ensure!(
            trusted >= bridge,
            "trusted height predates paired activation"
        );
    }
    if target < bridge {
        return Ok(vec![]);
    }
    // For a late migration authenticate the next available block with both
    // certificates. This also works when the requested target is already
    // past sunset, as long as trusted+1 was still dual-signed.
    let late = !locked && trusted >= bridge;
    let first = if locked {
        target
    } else if late {
        trusted.increment()
    } else {
        bridge
    };
    let mut plan = vec![Step {
        trusted,
        target: first,
        legacy_anchor: late,
    }];
    if target > first {
        plan.push(Step {
            trusted: first,
            target,
            legacy_anchor: false,
        });
    }
    Ok(plan)
}

async fn build(
    src: &CosmosSdkConfig,
    dst: &CosmosSdkConfig,
    client: &ClientId,
    trusted: Height,
    target: Height,
    activation: u64,
) -> Result<Option<(Vec<Any>, Timestamp)>> {
    let plan = steps(trusted, target, activation, is_locked(dst, client).await?)?;
    if plan.is_empty() {
        return Ok(None);
    }
    // In untrusted-node mode Hermes normally does local light verification.
    // Never silently weaken that policy when the Rust verifier lacks ML-DSA.
    ensure!(
        src.trusted_node,
        "native updates require a trusted source RPC (trusted_node = true)"
    );
    ensure!(
        src.genesis_restart.is_none(),
        "genesis restart cannot use paired updates"
    );
    let rpc = NativeRpc {
        client: reqwest::Client::builder()
            .timeout(src.rpc_timeout)
            .redirect(reqwest::redirect::Policy::none())
            .build()?,
        addr: src.rpc_addr.to_string(),
    };
    let mut headers = Vec::new();
    let mut time = None;
    for step in plan {
        let height = step.target.revision_height();
        let commit = rpc
            .call("pq_commit", json!({"height":height.to_string()}))
            .await?;
        let signed = &commit["signed_header"];
        ensure!(
            signed["hashed_params"].is_object(),
            "missing native commitments at height {height}"
        );
        if step.legacy_anchor {
            let signatures = signed["commit"]["signatures"]
                .as_array()
                .context("missing precommits")?;
            ensure!(
                signatures.iter().any(|s| s["legacy_signature"]
                    .as_str()
                    .is_some_and(|v| !v.is_empty())),
                "legacy certificates already disabled at first migration height {height}"
            );
        }
        let validators = rpc.validators(height, false).await?;
        let trusted_validators = rpc
            .validators(step.trusted.revision_height() + 1, step.legacy_anchor)
            .await?;
        let header = encode_header(
            src.id.as_str(),
            step.trusted,
            step.target,
            &commit,
            &validators,
            &trusted_validators,
        )
        .map_err(anyhow::Error::msg)?;
        let stamp = signed["header"]["time"]
            .as_str()
            .context("missing header time")?;
        time = Some(tendermint::Time::parse_from_rfc3339(stamp)?.into());
        headers.push(header);
    }
    Ok(Some((headers, time.context("empty native header plan")?)))
}

struct NativeRpc {
    client: reqwest::Client,
    addr: String,
}

impl NativeRpc {
    async fn call(&self, method: &str, params: Value) -> Result<Value> {
        let mut response = self
            .client
            .post(&self.addr)
            .json(&json!({"jsonrpc":"2.0","id":1,"method":method,"params":params}))
            .send()
            .await?
            .error_for_status()?;
        let mut body = Vec::new();
        while let Some(chunk) = response.chunk().await? {
            ensure!(
                body.len() + chunk.len() <= 16 * 1024 * 1024,
                "{method} response exceeds 16 MiB"
            );
            body.extend_from_slice(&chunk);
        }
        let mut json: Value = serde_json::from_slice(&body)?;
        ensure!(
            json["id"] == 1 && json["error"].is_null() && json["result"].is_object(),
            "{method} failed or returned malformed JSON-RPC"
        );
        Ok(json["result"].take())
    }

    async fn validators(&self, height: u64, legacy: bool) -> Result<Vec<Value>> {
        let method = if legacy {
            "validators"
        } else {
            "pq_validators"
        };
        let mut validators = Vec::new();
        let mut total = None;
        for page in 1..=100 {
            let mut result = self
                .call(
                    method,
                    json!({
                        "height":height.to_string(), "page":page.to_string(), "per_page":"100",
                    }),
                )
                .await?;
            let parse = |key: &str| -> Result<u64> {
                let value = &result[key];
                if let Some(n) = value.as_u64() {
                    return Ok(n);
                }
                Ok(value
                    .as_str()
                    .context("missing validator pagination field")?
                    .parse()?)
            };
            let n = parse("total")?;
            ensure!(
                parse("block_height")? == height
                    && (1..=10000).contains(&n)
                    && *total.get_or_insert(n) == n,
                "invalid {method} height or total"
            );
            let count = parse("count")?;
            let entries = result["validators"]
                .as_array_mut()
                .context("missing validators")?;
            ensure!(
                count == entries.len() as u64 && (1..=100).contains(&count),
                "invalid {method} page size"
            );
            validators.append(entries);
            ensure!(validators.len() as u64 <= n, "too many {method} entries");
            if validators.len() as u64 == n {
                return Ok(validators);
            }
        }
        bail!("too many {method} pages")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn h(n: u64) -> Height {
        Height::new(1, n).unwrap()
    }

    #[test]
    fn activation_is_authenticated_by_the_last_ed25519_header() {
        assert!(steps(h(1), h(8), 10, false).unwrap().is_empty());
        let plan = steps(h(3), h(12), 10, false).unwrap();
        assert_eq!(
            plan,
            vec![
                Step {
                    trusted: h(3),
                    target: h(9),
                    legacy_anchor: false
                },
                Step {
                    trusted: h(9),
                    target: h(12),
                    legacy_anchor: false
                },
            ]
        );
        assert!(!steps(h(8), h(9), 10, false).unwrap()[0].legacy_anchor);
    }

    #[test]
    fn legacy_anchor_is_only_for_initial_dual_signed_catch_up() {
        for n in [9, 10, 22] {
            let late = steps(h(n), h(24), 10, false).unwrap();
            assert_eq!(
                late[0],
                Step {
                    trusted: h(n),
                    target: h(n + 1),
                    legacy_anchor: true
                }
            );
            assert_eq!(
                late[1],
                Step {
                    trusted: h(n + 1),
                    target: h(24),
                    legacy_anchor: false
                }
            );
            assert!(!steps(h(n), h(24), 10, true).unwrap()[0].legacy_anchor);
        }
        assert!(steps(h(7), h(11), 10, true).is_err());
        assert!(steps(h(1), h(11), 1, false).is_err());
        assert!(steps(h(1), Height::new(2, 11).unwrap(), 10, false).is_err());
    }

    fn example() -> CosmosSdkConfig {
        let config = crate::config::load(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/config/fixtures/relayer_conf_example.toml"
        ))
        .unwrap();
        let ChainConfig::CosmosSdk(chain) = config.chains.into_iter().next().unwrap() else {
            panic!("expected Cosmos SDK fixture");
        };
        chain
    }

    #[test]
    fn paired_clients_are_local_and_opt_in() {
        let mut dst = example();
        assert!(dst.paired_clients.is_empty());
        let client: ClientId = "07-tendermint-0".parse().unwrap();
        dst.paired_clients.insert(client.clone(), 10);
        dst.validate().unwrap();
        let text = toml::to_string(&ChainConfig::CosmosSdk(dst.clone())).unwrap();
        let parsed = toml::from_str::<ChainConfig>(&text).unwrap();
        assert_eq!(parsed, ChainConfig::CosmosSdk(dst.clone()));
        dst.paired_clients.insert(client, 0);
        assert!(dst.validate().is_err());
        dst.paired_clients.clear();
        dst.paired_clients.insert("08-wasm-1".parse().unwrap(), 10);
        assert!(dst.validate().is_err());
    }

    // Exercises the same planner and RPC methods used by ForeignClient.
    // See docs/paired.md for the single-validator test chain schedule.
    #[test]
    #[ignore = "requires live pqchaind at H >= 14"]
    fn live_native_headers() -> Result<()> {
        use crate::chain::cosmos::query::status::query_status;
        let mut src = example();
        src.id = "paired-1".parse()?;
        src.rpc_addr = std::env::var("PQCHAIND_RPC")?.parse()?;
        src.trusted_node = true;
        let client = "07-tendermint-0".parse()?;
        block_on(async {
            let rpc = HttpClient::new(src.rpc_addr.clone())?;
            let status = query_status(&src.id, &rpc, &src.rpc_addr).await?;
            ensure!(status.height >= h(14), "wait for block 14");
            let (headers, _) = build(&src, &src, &client, h(4), h(14), 8).await?.unwrap();
            assert_eq!(headers.len(), 2);
            let (late, _) = build(&src, &src, &client, h(9), h(14), 8).await?.unwrap();
            assert_eq!(late.len(), 2);
            let error = build(&src, &src, &client, h(11), h(14), 8)
                .await
                .unwrap_err();
            assert!(error
                .to_string()
                .contains("legacy certificates already disabled"));
            Ok(())
        })
    }
}
