# Nonlinear Schrödinger integrability and generalized Gibbs ensembles

Research by Nataša Pavlović, Matthew Rosenzweig, and Gigliola Staffilani on the one-dimensional defocusing cubic nonlinear Schrödinger equation (NLS) and the repulsive Lieb–Liniger gas.

A generalized Gibbs ensemble (GGE) is an equilibrium probability law built from conserved quantities. Birkhoff coordinates describe the NLS flow as rotations of complex modes, whose squared amplitudes give the actions in the normalization used here.

## Manuscripts and Lean code

The PDFs are **working drafts for review**. The code links explain the precise hypotheses, limits, and verification scope.

| Manuscript | Main results of the manuscript | What is in the public Lean tree |
| --- | --- | --- |
| [Construction of the classical GGE](GGE/Construction/Manuscript/classical-gge-construction.pdf) | On the unit torus, constructs a smooth invariant GGE for an entire even-charge weight. It treats finite-gap and ordinary Fourier approximations, including weak Sobolev convergence and convergence of normalized densities on a common Gaussian space. | [Construction](GGE/Construction/README.md) contains a retained selection, including finite-gap geometry, the first three even trace formulas, and Fourier approximation results. |
| [Birkhoff coordinates and the NLS flow](GGE/Derivation/Manuscript/birkhoff-coordinates.pdf) | Gives action-dependent rotations on periodic $L^2$, including at vanishing actions, conservation of the actions, and persistence and joint continuity on nonnegative Sobolev spaces. | [Periodic flow](GGE/Derivation/README.md) links the global conjugacy, action conservation, and persistence declarations. |
| [The classical limit of the Lieb–Liniger GGE at fixed period](GGE/Derivation/Manuscript/fixed-period-quantum-gge-limit.pdf) | At fixed positive period, takes the joint weak-coupling and semiclassical limit of quantum Gibbs states. It gives a relative partition-function limit, action and charge laws and moments, Weyl tests, and trace-norm convergence of fixed-order reduced densities. | The [fixed-period limit theorem](GGE/Derivation/LiebLiniger/FixedPeriod/Discharged/G016Discharged.lean#L25), `LLFPG016_discharged`, proves the Gibbs-state limit for the concrete quantum and classical ensembles under the stated coefficient bounds. See the [verification record](GGE/Derivation/README.md#scope-and-verification). |
| [The thermodynamic limit of the classical GGE](GGE/Infinite-volume%20limit/Manuscript/thermodynamic-limit.pdf) | As the period tends to infinity, proves weak convergence for admissible signed charge weights, local total-variation convergence including endpoint derivatives, and convergence of periodic path laws to a measurable invariant flow on the line. | [Infinite-volume limit](GGE/Infinite-volume%20limit/README.md) links the convergence and flow declarations and the verification record. |
| [On the quantum origins of NLS integrability](Quantum%20Integrability%20Origins/Manuscript/quantum-origins.pdf) | Recovers classical actions and phase data from the repulsive gas and compares charges, evolved observables, and physical marginals along the specified quantum states. This is a correspondence for prepared states, distinct from the fixed-period limit of quantum Gibbs ensembles. | [Quantum origins](Quantum%20Integrability%20Origins/README.md) links the six-part correspondence theorem and its checks. It does not independently establish nontriviality of the limiting generator. |

## What was checked

These working drafts use AI-assisted mathematical exposition. Lean checks the formal declarations; statement comparisons and reviews of the prose are separate and do not constitute machine verification of the manuscripts.

The [release notes](RELEASE_NOTES.md) link to the records for the four Lean projects. The code licenses are stated per project and do not license the manuscripts.
