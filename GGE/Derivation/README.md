# Birkhoff coordinates and the periodic NLS flow

Nataša Pavlović, Matthew Rosenzweig, and Gigliola Staffilani

This project describes the periodic defocusing cubic nonlinear Schrödinger flow in Birkhoff coordinates. In these coordinates each complex mode rotates at a frequency determined by the actions.

## Manuscripts

- [Birkhoff Coordinates and the Flow of the Defocusing Cubic NLS on the Torus](Manuscript/birkhoff-coordinates.pdf) accompanies the classical flow results below.
- [The Classical Limit of the Lieb–Liniger Generalized Gibbs Ensemble at Fixed Period](Manuscript/fixed-period-quantum-gge-limit.pdf) treats a different question: the limit of quantum Gibbs states at fixed positive period. The theorem comparing those states with the classical ensemble is **not included in this public Lean export**.

Both PDFs are working drafts. See the [repository release notes](../../RELEASE_NOTES.md) for the distinction between Lean checks and prose review.

## Main results in Lean

- [Global conjugacy on periodic $L^2$](LiebLiniger/FixedPeriod/Atomic/ALLS/TransCFinalMain.lean), `allS_birkhoff_conjugacy`: the result gives scalar frequencies continuous on the cone of summable nonnegative actions and an exact rotation formula for each mode, for every time.
- [Sobolev persistence and continuity](LiebLiniger/FixedPeriod/Atomic/ALLS/TransCFinalAP.lean), `allS_flow_persistence`: for every $s\geq 0$, the flow preserves $H^s$ and is jointly continuous in time and initial data in the corresponding Fourier-coordinate topology.
- [Conservation of the actions](LiebLiniger/FixedPeriod/Atomic/ALLS/TransCFinalAP.lean), `allS_action_invariant`: each Birkhoff mode has constant modulus along the $L^2$ flow.

## Build

From this directory, with [elan](https://github.com/leanprover/elan) installed, run `lake exe cache get` and `lake build NlsGge Armstrong LiebLiniger`. The project uses Lean 4.34.1; `lake-manifest.json` pins Mathlib and its dependencies. This project is standalone and does not require a sibling checkout of the construction project.

## Scope and verification

The formalization covers a selection of manuscript results and does not formalize the whole paper. For the original retained selection, a frozen source tree passed a clean build and kernel replay, and Comparator checked 40 contracts for 24 retained results. Separately, the dependency closure of the three all-regularity results passed a clean build of 2,942 modules. Comparator checked exactly those three final statements against the approved statement text; kernel-replay and axiom-audit coverage was established by matching the resulting Lean objects to the audited objects. The [scope notes](docs/SCOPE.md) explain further limits.

The release tree passed an isolated build of all 3,608 modules. The exported declarations in all 3,608 compiled modules were checked for transitive axiom dependencies; only `propext`, `Classical.choice`, and `Quot.sound` occurred.

This is a reorganized source tree. The historical verification figures describe the pinned input snapshots, not a replay of every check on this tree.

## Errata and deviations

See [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md) and the [scope notes](docs/SCOPE.md).

## License

The original Lean code is available under [Apache-2.0](LICENSE). See [third-party attributions](THIRD_PARTY_NOTICES.md) for adapted material and the accompanying notices. The license applies to the code, not to the manuscript PDFs. Private verification records are not included.
