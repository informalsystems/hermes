# Relaying across an ML-DSA-65 consensus upgrade

This experimental fork targets [CometBFT PR 6222](https://github.com/cometbft/cometbft/pull/6222)
and the matching in-place `07-tendermint` client. The stock and upgraded clients
can follow the same chain during the Ed25519 compatibility window. Keep the
existing client IDs, connections and channels.

## Configure the standard Hermes CLI

Use the Rust toolchain in `rust-toolchain.toml` and the committed lockfile.

```sh
RUSTFLAGS='-D warnings' CARGO_INCREMENTAL=0 cargo build --locked -p ibc-relayer-cli
```

1. Arrange for the destination application to call `EnablePairedUpdates` for
   the selected existing client. This authorizes the transition on chain.
2. In the **destination** Cosmos SDK chain section of your existing Hermes
   configuration, map that local client ID to the **source** chain's first
   ML-DSA-65 block height. For a client hosted on `native-1` that tracks
   `hub-1` with activation at height 140, add this setting under `native-1`.

   ```toml
   paired_clients = { "07-tendermint-0" = 140 }
   ```

3. Use a trusted RPC you control on `hub-1`. Set `trusted_node = true` for that
   source. This is a chain-wide Hermes setting, including any other clients
   following that source in this process. Use separate Hermes configurations
   if other paths need local Tendermint verification. For CometBFT 0.40, set
   `compat_mode = '0.38'` and prefer `event_source = { mode = 'pull', interval = '1s', max_retries = 4 }`
   to avoid decoding paired votes in websocket block events.
4. Leave legacy clients out of `paired_clients`. Their updates use the usual
   `commit` and `validators` RPCs. For bidirectional native verification, also
   configure the client on the opposite chain with that counterparty's schedule.
5. Use the existing update and packet commands with funded Hermes keys and
   the normal RPC and gRPC endpoints. The following example assumes the
   original transfer channel on `native-1` is `channel-0`.

   ```sh
   target/debug/hermes --config config.toml update client --host-chain native-1 --client 07-tendermint-0
   target/debug/hermes --config config.toml clear packets --chain native-1 --port transfer --channel channel-0
   ```

Hermes queries the host's `clients/<client-id>/pairedConsensus` metadata to
choose the trusted validator representation. The destination independently
verifies its state, signatures, commitments and trust threshold. Before
activation minus one, Hermes uses its existing update path. An update crossing
activation includes the last Ed25519-signed block with its authenticated
native next-set root, then the requested paired block. A client that already
advanced via the legacy view can catch up using the first block above its
trusted height if that block was dual-signed and is still available. Only
its first trusted validator set uses the projection. All paired target
headers come from `pq_commit` and `pq_validators`. A missing
proof or failed RPC ends the attempt. Once locked, the destination requires
native proofs even if another relayer tries to submit a projected header.

## Boundaries

- Migrate every remaining legacy client before disabling Ed25519 certificates
  on its source. A legacy-only client cannot follow ML-DSA-only commits.
- The Rust encoder checks wire data, validator commitments and header hashes.
  The destination performs cryptographic signature verification. Native mode
  refuses a source with `trusted_node = false`. The local misbehaviour detector
  and automatic validator-set bisection do not understand paired headers.
  Use explicit intermediate updates if validator turnover requires them.
- This path updates existing clients within one chain revision. Genesis restart
  and creation of a native-only trust anchor are outside its scope. Check
  gas, transaction and RPC size limits for larger validator sets.
- The existing Hermes version diagnostics may warn about SDK 0.55 and IBC-Go
  v11. This fork does not certify all features of those releases.

## Testnet message builder

The `hermes-pq` binary is a separate, one-shot adapter for the IBC-Go
`contrib/pq-testnet` harness. It uses the same native header encoder and
Hermes packet and acknowledgement messages. It fetches the commitment
proof from the source's loopback CometBFT RPC at application height H−1,
returns a hex-encoded protobuf message to the harness on stdout, and
never reads a signing key. The harness selects heights, signs and broadcasts.
Use the standard CLI above to run the regular wallet and relay workflows.

```sh
RUSTFLAGS='-D warnings' CARGO_INCREMENTAL=0 cargo build --locked -p ibc-relayer-types --bin hermes-pq
```

For an end-to-end test, follow the **Standard Hermes CLI exercise** in the
matching IBC-Go fork's `contrib/pq-testnet/README.md`. Its `hermes-cli.sh`
opens a transfer channel and leaves a packet outstanding in each direction
before activation. After one chain disables Ed25519, the regular `hermes`
binary signs both client updates and clears the packets. The harness checks
the client locks, receipts, successful acknowledgements and removal of the
original packet commitments.

## Verify the update planner

```sh
RUSTFLAGS='-D warnings' CARGO_INCREMENTAL=0 cargo test --locked -p ibc-relayer --lib foreign_client::paired
```

For a live, read-only RPC test, launch the accompanying IBC-Go `pqchaind`
with a new private home and wait until height 14. Use a disposable chain
with no client registered. The absent mode key exercises first migration.

```sh
pqchaind --home "$(mktemp -d)" --chain-id paired-1 --activation 8 --sunset 12 \
  --rpc tcp://127.0.0.1:29657 --p2p tcp://127.0.0.1:29656
```

In a second terminal run the following command. It builds a pair of headers
spanning activation and sunset, checks late migration through a historical
dual-signed block and rejects a late switch with no available legacy
certificate. It does not submit a transaction.

```sh
PQCHAIND_RPC=http://127.0.0.1:29657 RUSTFLAGS='-D warnings' CARGO_INCREMENTAL=0 \
  cargo test --locked -p ibc-relayer --lib foreign_client::paired::tests::live_native_headers -- --ignored
```
