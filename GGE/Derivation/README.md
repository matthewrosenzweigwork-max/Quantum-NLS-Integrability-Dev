# Periodic NLS flow and the fixed-period classical limit

Nataša Pavlović, Matthew Rosenzweig, and Gigliola Staffilani

This project describes the periodic defocusing cubic nonlinear Schrödinger flow in Birkhoff coordinates. In these coordinates each complex mode rotates at a frequency determined by the actions.

## Manuscripts

- [Birkhoff Coordinates and the Flow of the Defocusing Cubic NLS on the Torus](Manuscript/birkhoff-coordinates.pdf) accompanies the classical flow results below.
- [The Classical Limit of the Lieb–Liniger Generalized Gibbs Ensemble at Fixed Period](Manuscript/fixed-period-quantum-gge-limit.pdf) treats a different question: the limit of quantum Gibbs states at fixed positive period. The fixed-period theorem is linked below.

Both PDFs are working drafts. See the [repository release notes](../../RELEASE_NOTES.md) for the distinction between Lean checks and prose review.

## Main results in Lean

- [Global conjugacy on periodic $L^2$](LiebLiniger/FixedPeriod/Atomic/ALLS/TransCFinalMain.lean), `allS_birkhoff_conjugacy`: the result gives scalar frequencies continuous on the cone of summable nonnegative actions and an exact rotation formula for each mode, for every time.
- [Sobolev persistence and continuity](LiebLiniger/FixedPeriod/Atomic/ALLS/TransCFinalAP.lean), `allS_flow_persistence`: for every $s\geq 0$, the flow preserves $H^s$ and is jointly continuous in time and initial data in the corresponding Fourier-coordinate topology.
- [Conservation of the actions](LiebLiniger/FixedPeriod/Atomic/ALLS/TransCFinalAP.lean), `allS_action_invariant`: each Birkhoff mode has constant modulus along the $L^2$ flow.

### Fixed-period quantum Gibbs-state limit

[The fixed-period limit theorem](LiebLiniger/FixedPeriod/Discharged/G016Discharged.lean#L25), `LLFPG016_discharged`, applies at every fixed period $L>0$ under `CoefficientBounds c`. As the positive scaling parameter tends to zero, it proves convergence of the relative partition function, weighted action laws, finite joint charge laws and all polynomial moments, expectations of individual Weyl operators and their finite products, and mixed polynomial charge–Weyl expectations. It also proves trace-norm convergence of the scaled factorial reduced density matrices of every fixed order $k\geq 1$. The theorem includes positivity, trace class, and normalization for the quantum density operator.

## Build

From this directory, with [elan](https://github.com/leanprover/elan) installed, run `lake exe cache get` and `lake build NlsGge Armstrong LiebLiniger`. The project uses Lean 4.34.1; `lake-manifest.json` pins Mathlib and its dependencies. This project is standalone and does not require a sibling checkout of the construction project.

## Scope and verification

The formalization covers a selection of manuscript results and does not formalize the whole paper. For the original retained selection, a frozen source tree passed a clean build and kernel replay, and Comparator checked 40 contracts for 24 retained results. Separately, the dependency closure of the three all-regularity results passed a clean build of 2,942 modules. Comparator checked exactly those three final statements against the approved statement text; kernel-replay and axiom-audit coverage was established by matching the resulting Lean objects to the audited objects. The [scope notes](docs/SCOPE.md) explain further limits.

The original periodic-flow release tree passed an isolated build of all 3,608 modules. The exported declarations in all 3,608 compiled modules were checked for transitive axiom dependencies; only `propext`, `Classical.choice`, and `Quot.sound` occurred.

For the fixed-period limit extension, an isolated build compiled all 906 added modules and rebuilt the project import, reusing the unchanged dependency artifacts. Lean checked the type of the exported theorem. Its transitive axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`. The historical Comparator and independent kernel-replay figures above describe the original snapshots; neither was rerun for this extension.

## Errata and deviations

See [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md) and the [scope notes](docs/SCOPE.md).

## License

The original Lean code is available under [Apache-2.0](LICENSE). See [third-party attributions](THIRD_PARTY_NOTICES.md) for adapted material and the accompanying notices. The license applies to the code, not to the manuscript PDFs. Private verification records are not included.
