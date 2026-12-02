# Release notes

## 2 December 2026: manuscript companions

Five working-draft PDFs are now linked from the [repository README](README.md). This update changes the reader documentation and adds PDFs; the [Lean source and pins](https://github.com/matthewrosenzweigwork-max/Quantum-NLS-Integrability-Dev/tree/5b46f6cec4185a6e751329764a92a5f2feaec53a) are unchanged. The fixed-period quantum Gibbs-state limit and the thermodynamic limit address different limits: the former sends the semiclassical parameter to zero at fixed period, while the latter takes the classical period to infinity.

These working drafts use AI-assisted mathematical exposition. Lean checks the formal declarations; statement comparisons and reviews of the prose are separate and do not constitute machine verification of the manuscripts.

| Public Lean project | Recorded scope and checks |
| --- | --- |
| [Classical construction](GGE/Construction/README.md#verification-and-licensing) | The portable tree built 3,828 modules. The targeted statement and transitive-axiom check covers the 268 distinct declarations cited by the release records. Historical Comparator checks had a separate scope; this is not verification of the entire construction manuscript. |
| [Periodic flow](GGE/Derivation/README.md#scope-and-verification) | The portable tree built 3,608 modules and its exported declarations were checked for transitive axioms. The historical Comparator and replay results have the scopes given on the project page. No new comparison or replay is claimed for this update, and the fixed-period quantum Gibbs-state theorem is outside the public code. |
| [Infinite-volume limit](GGE/Infinite-volume%20limit/docs/VERIFICATION.md) | The pinned formal candidate passed Comparator for 167 statement targets, distinct from the 152-result specification closure; the separate definition comparison had 2,252 entries. The portable tree was built and its selected targets were audited for axioms. |
| [Quantum origins](Quantum%20Integrability%20Origins/docs/VERIFICATION-AND-ERRATA.md) | The portable tree built 2,927 modules and the release checked the headline theorem's type and dependencies on axioms. The historical independent replay and 34-root Comparator run are recorded separately. |

For a correction, please identify the draft, page or theorem, and the issue; a precise statement or Lean declaration link helps. The companion PDFs are subject to revision. The open-source licenses in the project folders apply to the code, not to the PDFs.
