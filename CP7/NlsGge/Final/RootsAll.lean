import NlsGge.Final.Aggregate
import NlsGge.Final.CrosswalkAliases
import NlsGge.Final.HierarchyPins
import NlsGge.Final.NS.M7Exports
import NlsGge.Signed.LocalGalerkin
import NlsGge.InfiniteVolume.Fields.LogGaussianSupport
import NlsGge.Probability.ConditionalTV
import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceMO05
import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergence
import NlsGge.InfiniteVolume.PositiveEnergy.LocalizedRemainderTails
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianDivergence
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsAssembly
import NlsGge.Signed.Retained.MomentumTrace
import NlsGge.InfiniteVolume.Hierarchy.ActionZeroth
import NlsGge.Signed.Retained.GapLocalization
import NlsGge.Signed.Retained.SobolevSmoothing

/-! Import-only umbrella of every root home outside the `Final.Aggregate` closure, plus the M7 exports.
`NlsGge.InfiniteVolume.PositiveEnergy.ExpectedCellClasses` (MO-07 duplicate home) is deliberately NOT imported:
its closure re-declares 12 FQ names already declared by `NlsGge.Lane.*` modules in the Aggregate closure
(N-02 clash); it is a separate build target (see EXTRA_TARGETS.txt). -/
