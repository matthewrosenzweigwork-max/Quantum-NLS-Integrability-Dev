# Scope of the formalization

The statement about the nearby-weight lattice moment is conditional on the lattice hypotheses in the Lean declaration. Those hypotheses are not realized here. The result on the Birkhoff flow corresponding to E01 has only the scope specified in Lean. The determinant result corresponding to F01 uses a direct Hilbert–Schmidt, trace and regularized-determinant argument.

The excluded analytic and fixed-length results (including C-ANALYTIC, M4, U02 and U03) are not claimed. The all-regularity Comparator result applies to the three final statements listed in the README, not to every imported definition or auxiliary declaration. Its comparison statement is the approved Lean statement, not an independent formalization of the manuscript.

## Fixed-period quantum Gibbs-state limit

[The fixed-period limit theorem](../LiebLiniger/FixedPeriod/Discharged/G016Discharged.lean#L25) concerns the concrete Lieb–Liniger Gibbs state and classical defocusing NLS ensemble at a fixed positive period, for coefficients satisfying `CoefficientBounds c`. The joint weak-coupling and semiclassical scaling is the one in its definitions, with the positive parameter tending to zero. This theorem does not take a thermodynamic limit. The [project README](../README.md#scope-and-verification) records the checks for this addition separately from the historical periodic-flow checks.
