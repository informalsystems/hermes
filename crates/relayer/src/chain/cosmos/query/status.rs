use ibc_relayer_types::core::ics24_host::identifier::ChainId;
use ibc_relayer_types::Height;
use serde::{Deserialize, Serialize};
use tendermint_rpc::{Client, HttpClient, Url};

use crate::chain::endpoint::ChainStatus;
use crate::error::Error;

// Hermes uses status for node identity and synchronization only. A validator's
// public key may have a new type after the legacy Ed25519 window closes.
#[derive(Deserialize, Serialize)]
pub(crate) struct StatusRequest;

impl tendermint_rpc::request::RequestMessage for StatusRequest {
    fn method(&self) -> tendermint_rpc::Method {
        tendermint_rpc::Method::Status
    }
}

impl tendermint_rpc::Request for StatusRequest {
    type Response = NodeStatus;
}

impl tendermint_rpc::SimpleRequest for StatusRequest {
    type Output = NodeStatus;
}

#[derive(Deserialize)]
pub(crate) struct NodeStatus {
    pub node_info: tendermint::node::Info,
    pub sync_info: tendermint_rpc::endpoint::status::SyncInfo,
}

impl tendermint_rpc::Response for NodeStatus {}

/// Query the chain status via an RPC query.
///
/// Returns an error if the node is still syncing and has not caught up,
/// ie. if `sync_info.catching_up` is `true`.
pub async fn query_status(
    chain_id: &ChainId,
    rpc_client: &HttpClient,
    rpc_address: &Url,
) -> Result<ChainStatus, Error> {
    let response = rpc_client
        .perform(StatusRequest)
        .await
        .map_err(|e| Error::rpc(rpc_address.clone(), e))?;

    if response.sync_info.catching_up {
        return Err(Error::chain_not_caught_up(
            rpc_address.to_string(),
            chain_id.clone(),
        ));
    }

    let time = response.sync_info.latest_block_time;

    let height = Height::new(
        ChainId::chain_version(response.node_info.network.as_str()),
        u64::from(response.sync_info.latest_block_height),
    )
    .map_err(|_| Error::invalid_height_no_source())?;

    Ok(ChainStatus {
        height,
        timestamp: time.into(),
    })
}
