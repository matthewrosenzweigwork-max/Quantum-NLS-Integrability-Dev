# Quantum origins of NLS integrability

Nataša Pavlović, Matthew Rosenzweig, and Gigliola Staffilani

A Lean 4 formalization of the principal quantum-to-classical correspondence results for periodic defocusing cubic nonlinear Schrödinger dynamics, including a global canonical construction and its six-part correspondence theorem. The scope is the principal dependency set, not the entire mathematical report, *Quantum origins of periodic cubic NLS integrability: A comprehensive technical report* (10 November 2026).

Start with [the main theorem](QuantumNLS/MainTheoremR03.lean), `QuantumNLS.MainTheoremR03.thm_main`. For positive spatial period and coupling, one choice of phase conventions for the quantum occupation states and one schedule of active modes work across the six clauses. Both are chosen before the profiles and test parameters. The dynamical clauses use a common evolved quantum state. The theorem identifies the limits of evolved quantum observables with their values along the classical NLS hierarchy flows. The limiting projector determines the evolved profile up to a common phase. See [verification and scope](docs/VERIFICATION-AND-ERRATA.md) for the precise coverage.

The [working-draft manuscript](Manuscript/quantum-origins.pdf) presents the quantum-to-classical correspondence in natural language. Its prepared-state limits are distinct from taking a semiclassical limit of the entire quantum Gibbs ensemble.

## Reading the correspondence theorem

The [headline Lean declaration](QuantumNLS/MainTheoremR03.lean) brings the following results together.

| Part | Result | Lean statement |
| --- | --- | --- |
| (i) | Limits of the quantum charges and convergence of weighted occupation observables to the classical actions. | [Charges and actions](QuantumNLS/MainTheoremR02.lean) |
| (ii) | Uniform limits of static symbols on the specified profile classes, including phase observables where both actions have a positive lower bound. | [Static correspondence](QuantumNLS/MainTheoremR02.lean) |
| (iii) | Limits of evolved observables, including ordered products and count functions, and a scaled-commutator limit on the specified class. | [Dynamical correspondence](QuantumNLS/MainTheoremR03Count.lean) |
| (iv) | Limits of physical reduced marginals and, under the energy preparation hypotheses, the all-order energy comparison. | [Physical marginals and energy](QuantumNLS/MainTheoremR01Physical.lean) |
| (v) | Projective reconstruction from the positive trace-one matrix of quantum expectations, with the stated common-phase characterization. | [Reconstruction](QuantumNLS/MainTheoremR02.lean) |
| (vi) | Convergence in probability of the charge differences for fixed positive-action donor and receiver modes, jointly for finite families. | [Charge differences](QuantumNLS/MainTheoremR01.lean) |

## Build

Install Elan and run from this directory:

```sh
lake exe cache get
lake build
```

The pinned project toolchain is Lean 4.34.1. Mathlib and its dependencies are pinned in [lake-manifest.json](lake-manifest.json).

## Verification and scope

The portable project builds all 2,927 project modules with Lean 4.34.1. The release checks confirm the headline theorem’s statement and that its proof uses only the three standard axioms. The earlier independent kernel replay and the Comparator check of 34 selected roots are described separately in [Verification and errata](docs/VERIFICATION-AND-ERRATA.md).

## License

The original Lean code is available under the [Apache License, Version 2.0](LICENSE). Mathlib and its dependencies are pinned separately and retain their respective licenses and attribution. The code license does not cover the manuscript PDF.
