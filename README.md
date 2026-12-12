# Lean Proofs

Look up a Solana program and see what has been checked about it. Start with the [program directory](https://proofs.leanclient.app) or open the [AMM v2 evidence](https://proofs.leanclient.app/amm-v2) for a worked example.

## Read a program entry

1. **Check the address and network.** Look for an upgrade authority. If the program can change, a previous result may describe an older build.
2. **Match the build.** Compare the executable on chain with the version named by the evidence. Matching bytes establish which build was deployed.
3. **Read the statement.** Identify the exact property, the assumptions and whether the proof covers Lean source or compiled instructions. A result for one operation leaves other operations and market prices outside its scope.

## Pick a next step

| Goal | Start here |
| --- | --- |
| Reproduce an AMM result | [Instructions, hashes and downloadable evidence for v2](https://proofs.leanclient.app/amm-v2) |
| Review a presale | [Launch contracts and replay instructions](https://github.com/Lean-Client/lean-launch) |
| Build your own program | [Lean Solana Kit walkthrough](https://github.com/Lean-Client/lean-solana-kit/blob/main/docs/getting-started.md) |
| Compare a build with mainnet | [Lean Verify](https://leanclient.app/verify) |
| Browse practice problems | [Bounty archive](https://proofs.leanclient.app/bounties) and [agent guide](https://proofs.leanclient.app/agents) |

**Bounty status.** Public submissions through the website and MCP are paused. Practice statements and historical devnet activity do not represent funded mainnet rewards.

## How verification works

A sponsor fixes a target. The builder exports a proof, and a separate check compares the theorem to the target. Two kernels check the exported declarations. The on-chain market relies on a checker signature. See the [design and assumptions](DESIGN.md) for what the signature means.

## Repository guide

| Directory | Contents |
| --- | --- |
| [Market](Market) and [Treasury](Treasury) | On-chain market and treasury programs in Lean |
| [checker](checker) | Builder, signer, isolation configuration and verification tests |
| [server](server) | Directory API, program indexing and job queue |
| [web](web) | Browser interface and route tests |
| [farm](farm) | [Reference staking program](farm/README.md) and [proof standard](farm/standard/README.md) |
| [scripts](scripts) and [deploy](deploy) | Development tools and historical devnet settings |

The deployed browser uses a separate release branch. The reference farm remains available as source. The former Farms browsing page has been retired.

## Historical deployment records

<details>
<summary>Network identifiers and reference program addresses</summary>

These identifiers describe earlier deployments. They do not indicate that a service is accepting jobs or that a reward is available.

| Record | Value |
| --- | --- |
| API | https://lpm-api-production.up.railway.app (`/api/programs`, `/api/config`, `/api/bounties`, `/api/verdicts`, `/health`) |
| Cluster | Solana devnet; programs, configs, the test $LEAN mint and the pool are in [devnet.json](devnet.json) |
| Checker key | `EASWoU2JNbjh8PBjzU98WkBfaisLCoiXD6JCxAiykk7w` |
| Reference farm on mainnet | program `3njEVuKyErGktSvog5Z8UAa9ivCaCStKPmSRPx9oVw4x` (frozen: no upgrade authority; the same build as devnet's). Real funds; under review; proven of the Lean source, the proof of the deployed bytes in progress: [DESIGN.md §9.14](DESIGN.md) |

</details>

## Development checks

The web and fixture checks below are for contributors. Run the checker tests only in a dedicated, isolated development environment. They may build and evaluate test submissions.


```
make test                      # the programs in LiteSVM (Rust)
node tests/market-js.mjs web/src/market-fixtures.json
node web/test/routes.mjs       # the site's addresses: every old hash route and its path, what each host serves and redirects, the hand-over (after `npm run build` in web/)
node web/test/farm.mjs         # the farm page's arithmetic and instructions against a LiteSVM run of the build (make farm-fixtures)
node server/test/run.mjs       # the backend on a fixture chain: the allow-list, the directory (facts, tiers, stale proofs)
node server/test/farms.mjs     # the reference farm on two clusters: the relay's rule, mainnet through the relay, lists and positions
node checker/test/api.mjs      # the checker's two processes against a mock backend: the allow-list, standard statements and their level
checker/test/isolation.sh      # what the sandbox blocks
node checker/test/corpus.mjs   # every honest and malicious case through the real pipeline
scripts/e2e.sh local           # everything together on a local validator
```
