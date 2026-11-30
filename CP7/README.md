# Infinite-volume NLS formalization

This Lean development collects results from the infinite-volume NLS specification, including signed Gibbs constructions, moment estimates, flow and invariance, and periodic identification. The entry point is [CP7.lean](CP7.lean); its declarations retain the hypotheses of the certified statements.

The scope is the 152-node CP7 specification closure. It does not include certification of the separate aggregate theorem for the original fixed-period manuscript. See [verification](docs/VERIFICATION.md) and [errata and deviations](docs/ERRATA-AND-DEVIATIONS.md).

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
