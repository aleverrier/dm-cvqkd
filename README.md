# Finite-key security of discrete-modulation CVQKD

A Lean 4 proof of composable security for continuous-variable quantum key distribution with a finite constellation of coherent states, heterodyne detection and reverse reconciliation, without active global symmetrisation.

**Start with [the security theorem](formal/CVQKD/Discrete/Refined/Security.lean#L65), [the output states](formal/CVQKD/Discrete/Abort/Complete.lean#L43) or [the verification guide](REPRODUCE.md).** The [Lean transcript](evidence/endpoints.log) gives the elaborated statements and axiom reports.

## Verified theorems on Prove2.me

| Prove2.me verification | Lean source |
| --- | --- |
| [Main security theorem using the covariance bound at interval endpoints](https://prove2.me/theorems/07c1e971-7e5f-5a4d-8892-756984d327d0) | [`Tests.refined_security`](formal/CVQKD/Discrete/Refined/Security.lean#L65) |
| [Security theorem using the exact covariance bound](https://prove2.me/theorems/e9553bf1-eda3-539c-a871-f3e0852a103d) | [`Tests.radial_covariance_security`](formal/CVQKD/Discrete/Refined/Security.lean#L48) |

Prove2.me checked both proofs in Lean 4.33.1. The adaptation preserves the theorem statements from [the original release](https://github.com/aleverrier/dm-cvqkd/tree/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f) and replaces the internal Physlib lemmas with proofs using Mathlib alone.

## What the proof establishes

**Fully checked result.** `CVQKD.Discrete.Tests.refined_security` quantifies over a joint channel on the whole optical block and an arbitrary separable complex Hilbert space for Eve. The protocol uses ideal coherent states, continuous heterodyne records, finite public messages and an authenticated classical channel. The block length is a multiple of four.

The real and ideal outputs include both keys, the transcript, Eve and all abort branches. On acceptance the ideal output replaces both keys with the same uniform string, independent of the public record and Eve. Both complete states are positive and have trace one. Under the theorem's explicit hypotheses the bound is

$$
\tfrac12\lVert\rho_{\mathrm{real}}-\rho_{\mathrm{ideal}}\rVert_1
\le 2^{-r}+\varepsilon_{\mathrm{red}}+\varepsilon_{\mathrm{PA}}/2 .
$$

Here $r$ is the verification tag length, $\varepsilon_{\mathrm{red}}$ is [`Tests.radialLoss`](formal/CVQKD/Discrete/Refined/Coupling.lean#L23), and $\varepsilon_{\mathrm{PA}}$ is the privacy amplification parameter. The theorem includes a key-length inequality. The accepted state retains its probability mass throughout the comparison.

## Reading the formalisation

All names below belong to `CVQKD.Discrete`.

| Question | Lean source |
| --- | --- |
| Which states does Alice send? | [`Constellation` and the virtual source](formal/CVQKD/Discrete/Protocol/Preparation.lean) |
| What can Alice's decoder check? | [`Code` and `Code.certify`](formal/CVQKD/Discrete/Matching/Code.lean) |
| How does the discrete test compare to a continuous measurement? | [`single_mode_score_iff`](formal/CVQKD/Discrete/OpticalScore.lean#L145) |
| Which estimates must the protocol supply? | [`Tests`](formal/CVQKD/Discrete/Protocol/Parameters.lean#L20), [`DiskBound`](formal/CVQKD/Discrete/Recovery/Profile.lean) and [`IntervalTest`](formal/CVQKD/Discrete/Correction/Box.lean#L43) |
| How are several expansions of the purification reconstructed? | [`canonical_duplicates`](formal/CVQKD/Discrete/Radial/Endpoint.lean#L38) |
| Where do the two refinements enter security? | [`Tests.radial_covariance_security` and `Tests.refined_security`](formal/CVQKD/Discrete/Refined/Security.lean#L48) |

## Limits of the numerical examples

**Conditional formal deductions.** The [three- and seven-radius results](formal/CVQKD/Discrete/Ledger/Targets.lean) give 20,548,441 and 20,768,290 key bits on acceptance, respectively, for $10^8$ signals and error at most $10^{-10}$. They are implications for 64-symbol protocols satisfying the displayed hypotheses.

A concrete design still needs a source, sampling matrix, optical bounds over the complete disks and a [uniform spectral estimate](formal/CVQKD/Discrete/Ledger/Allocate.lean#L23) on the retained region. Estimating throughput also requires a code and an acceptance analysis.

## Check the proof

With [elan](https://github.com/leanprover/elan) and Python 3 installed, run the following from the repository root.

```sh
lake exe cache get
python3 scripts/verify.py --live
```

The [verification guide](REPRODUCE.md) describes the pinned dependencies, cached inputs, kernel replay and the separate inspection of the saved reports.

## Contributions

Anthony Leverrier proposed the problem and directed the research. In particular, he suggested exploiting the rotational symmetry of parameter estimation despite the finite source alphabet. The shared optical and operator-theoretic results build on the [Gaussian-modulation formalisation](https://github.com/aleverrier/cvqkd).

OpenAI Codex developed the proof, wrote the Lean formalisation and drafted the manuscript. Neon revised the manuscript for clarity. Antigravity adapted the Lean proof for verification on Prove2.me.
