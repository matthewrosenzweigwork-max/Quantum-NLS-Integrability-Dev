# Verification

The original frozen candidate's final Lake Comparator run accepted all 167 target statements using the default Lean kernel and its three-axiom allowlist (propositional extensionality, choice, and quotient soundness). The 152-node specification closure and the 167 statement targets are different counts. See the [target map](COMPARATOR-TARGETS.tsv) for the declaration-by-declaration comparison; the separately accepted companions are not counted as extra Comparator targets. The final verdict log had SHA-256 fd228d5729762c2d9872ab7598ef4e41d2f93e439f775f80d33c816dcd3400e4. The build used Lean 4.34.1 and the Comparator used Lake 4.35.0.

The definition comparison was separate (2,252 entries); Comparator does not independently validate definitions imported on both sides. The [working-draft manuscript](../Manuscript/thermodynamic-limit.pdf) is a reader companion outside these formal checks. Its Lean source selection follows the checked solution's imports.

## Portable release checks

A fresh, isolated checkout of the portable source built successfully with the pinned dependencies. After comment cleanup, the exact updated Lean source was rebuilt in that checkout. On November 28, 2026, `lake build` succeeded, and `lake env lean Audit.lean` reported only propext, Classical.choice, and Quot.sound across all 167 audited targets. The final publication changes only the documentation, license, and citation metadata. These checks apply to the Lean declarations, not to mathematical prose or the separate aggregate fixed-period theorem.

Some source files set higher elaboration heartbeat or recursion limits. These limits affect elaboration resources and do not add axioms.
