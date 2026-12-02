# From periodic Gibbs ensembles to infinite-volume NLS

This Lean development studies what happens to periodic equilibrium laws for the defocusing cubic nonlinear Schrödinger equation as the spatial period tends to infinity. It includes results for admissible signed charge weights, uniform moment estimates, and the dynamics associated with the limiting law.

The [working-draft manuscript](Manuscript/thermodynamic-limit.pdf) gives the natural-language proofs and explains how the static limit, local total variation, and the path-law limit fit together. The [verification record](docs/VERIFICATION.md) applies to the Lean statements, not to the manuscript prose.

## Main results in Lean

- [Weighted weak convergence of equilibrium laws](NlsGge/Final/Thermo/ST03.lean), `canonical_weighted_weak_convergence`: under the convex reference and cutoff hypotheses, the periodic laws converge in the specified weighted local spaces.
- [Local convergence in total variation](NlsGge/Final/Thermo/ST04.lean), `canonical_local_tv_convergence`: on each bounded open interval the convergence also holds for the law augmented by the derivatives at both endpoints.
- [Flow and invariance on the line](NlsGge/Final/NS/NS04.lean), `flow_group_and_canonical_invariant_at_canonicalStaticLaw`: the measurable flow on the specified canonical domain has the group property and preserves the canonical static law.
- [Convergence of periodic path laws](NlsGge/Final/NS/M7Exports.lean), `periodicPathLaw_tendsto_at_canonicalStaticLaw`: for the periodic canonical laws in the statement, expectations of bounded continuous functions on path space converge to those for the canonical law evolved on the line.

The entry module is [`CP7.lean`](CP7.lean). The release covers the 152 results in the dependency closure of the infinite-volume specification. The separate aggregate theorem of the fixed-period manuscript is outside this scope. See the [verification record](docs/VERIFICATION.md) for the exact target list and checks.

## Build and audit

Install [elan](https://github.com/leanprover/elan), then run from this directory. The Lean pin is v4.34.1. Mathlib and its dependencies are pinned in [lake-manifest.json](lake-manifest.json).

    lake exe cache get
    lake build
    lake env lean Audit.lean

The audit lists the transitive axioms used by the 167 exported statements.

## Errata and deviations

No correction to the published literature is asserted. The [errata and deviations record](docs/ERRATA-AND-DEVIATIONS.md) describes scope, formulation, and proof-route differences.

## Citation and license

Research authors: Nataša Pavlović, Matthew Rosenzweig, and Gigliola Staffilani. See [CITATION.cff](CITATION.cff) for repository citation details.

Project code is released under the [Apache License, Version 2.0](LICENSE). Third-party material retains its own notices and terms, including [lean-CA](licenses/lean-CA/LICENSE) ([credits](licenses/lean-CA/CREDITS.md)) and [Mathlib](licenses/Mathlib/LICENSE).
