# Lean formalizations of nonlinear Schrödinger integrability

This repository contains Lean 4 proofs from work by Nataša Pavlović, Matthew
Rosenzweig, and Gigliola Staffilani on the one-dimensional defocusing cubic
nonlinear Schrödinger equation (NLS). The projects study three sides of the
equation: its description in action and angle coordinates, the probability
laws associated with its conserved quantities, and its connection to the
quantum many-body model.

## Results and where to start

| Topic | What the code contains |
| --- | --- |
| [Construction of periodic generalized Gibbs ensembles](GGE/Construction/README.md) | At spatial period one: finite-gap constructions, trace formulas for the conserved quantities through the fourth charge, and results on Fourier approximation. |
| [Birkhoff coordinates and the periodic NLS flow](GGE/Derivation/README.md) | On periodic $L^2$ data the flow is conjugate to rotations in Birkhoff coordinates. The flow preserves the actions and is jointly continuous on every nonnegative Sobolev space in the release's scale. |
| [From periodic Gibbs ensembles to infinite-volume NLS](GGE/Infinite-volume%20limit/README.md) | For the admissible charge weights in the Lean statements: thermodynamic limits of periodic equilibrium laws, the canonical flow on the line and its invariant law, and limits of periodic path laws. |
| [Quantum origins of periodic NLS integrability](Quantum%20Integrability%20Origins/README.md) | A quantum-to-classical correspondence for positive period and coupling, including limits of charges, observables and physical marginals, and reconstruction in Birkhoff coordinates. |

A *generalized Gibbs ensemble* is an equilibrium probability law built from
conserved quantities. *Birkhoff coordinates* express the nonlinear flow using
rotating complex modes; the squared amplitudes give the actions in the
normalization used by the periodic flow theorem.

Each project page links to exact Lean declarations and gives build commands,
verification notes, and the scope of the release. The summaries are reading
guides; the Lean declarations specify the hypotheses, normalizations and limits.
Each project has its own license and third-party notices.
