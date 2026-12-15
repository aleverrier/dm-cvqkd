# Reproducing the Lean checks

## From a new checkout

Use [elan](https://github.com/leanprover/elan) and Python 3.9 or later. Run the following from the root of a clean checkout.

```sh
lake exe cache get
python3 scripts/verify.py --live
```

The first command downloads the external Mathlib cache. Lake selects Lean 4.33.1 from [lean-toolchain](lean-toolchain) and uses the revisions in [lake-manifest.json](lake-manifest.json). Keep that manifest in place. The direct dependencies are Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and Physlib at `6a09b2d1761a0d4430083045a247eb121d8da260`. An initial build can take substantial time and memory. Set `LEAN_NUM_THREADS=1` to limit parallelism.

The live check builds the library, prints the definitions and seven selected theorem types, checks the entire project axiom inventory and inspects the logical dependency closure. It then uses Lean's own `leanchecker` to replay the five modules containing the selected results. The [verification script](scripts/verify.py) uses the Python standard library. The source manifest is specific to this revision.

To inspect just the mathematical statements or to test a modified checkout, run these commands directly.

```sh
lake build CVQKD
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true scripts/Check.lean
```

For a broader kernel replay of every compiled project module in a clean checkout, run `lake env leanchecker --verbose CVQKD` after the build.

## Checking the recorded evidence offline

```sh
python3 scripts/verify.py
```

This checks [SHA-256 hashes](evidence/SHA256SUMS), import coverage, declaration counts, replay coverage and the axiom lists in the saved transcripts. The offline mode never executes Lean.

| Record | What it contains |
| --- | --- |
| [Build](evidence/build.log) | The successful Lake command, build output and exit status |
| [Statements](evidence/endpoints.log) | Three definitions and seven selected theorem types with their actual `#print axioms` output |
| [All declarations](evidence/all-axioms.log) | Loaded module names, safety check and one axiom report per project declaration |
| [Kernel replay](evidence/replay.log) | The five modules replayed in the standalone checkout |

## What was checked for this snapshot

**Fully checked result.** The proof was developed and kernel-checked in stages with pinned external library objects. This repository contains the exact 515 source modules imported by `CVQKD.Discrete.Ledger.Targets`. Their hashes were compared with the earlier checks. The new [root](formal/CVQKD.lean) only imports that module. It adds no theorem or assumption.

The recorded standalone build used the earlier project objects and cached pinned dependencies on arm64 macOS with Lean 4.33.1. Lake compiled the new root. We reran the safety and axiom inspections in that environment, then checked the selected modules with `leanchecker`. A full rebuild from an empty project cache and a rebuild of third-party libraries are outside this run. The repository contains no compiled libraries.

The checks enumerated 516 project modules including the root and 8,835 declarations. The safety check followed 8,834 safe declarations through their types and bodies. It classified one compiler-generated runtime helper separately. No unsafe or partial dependency appeared in that logical closure. Each selected result depends on exactly `propext`, `Classical.choice` and `Quot.sound`. All other reports use subsets of the same three axioms.

**Conditional formal deductions.** The numerical theorems retain their hypotheses on the optical tests, spectral estimates and protocol parameters. Checking an implication does not supply these data for a particular implementation. See [the theorem statements](formal/CVQKD/Discrete/Ledger/Targets.lean).

## Source provenance

Of the 515 imported modules, 202 are under [CVQKD.Discrete](formal/CVQKD/Discrete/). The other 313 are identical to the corresponding files at [revision 4bbf586 of the Gaussian project](https://github.com/aleverrier/cvqkd/tree/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal). The [upstream licence](LICENSES/cvqkd-Apache-2.0.txt) is included for these shared files.
