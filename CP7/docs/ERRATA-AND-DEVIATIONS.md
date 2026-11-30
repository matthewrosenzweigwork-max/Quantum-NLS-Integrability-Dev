# Errata and deviations

No correction to the external literature is asserted in this release. The separate source text is not included.

## Scope and formulation

- The finite-period aggregate theorem in the original manuscript is outside this release's certification.
- The result involving the radius RStar uses an admissible choice; it does not characterize a canonical radius.
- The periodic sign convention in the relevant comparison is inferred from the cited source; the Lean statement fixes the sign explicitly.

A change of proof route does not change an advertised theorem. Statement comparison and the checks on imported definitions are described in [Verification](VERIFICATION.md).

## Early-coordinate derivatives

The Hilbert–Schmidt statement is about the difference between the derivative at the given potential and the derivative at zero, for a potential in $H^1$. The $L^2$ result is compactness of the corresponding perturbation; its Lean proof uses the vacuum computation and approximation from $H^1$. See [the Hilbert–Schmidt result](../NlsGge/Atomic/G1/G1091.lean) and [the compactness result](../NlsGge/Atomic/G1/G1092.lean). These describe the scope and proof route of this formalization. They do not assert an error in a published statement.
