import NlsGge.InfiniteVolume.Hierarchy.LocalizationHamiltonian
import NlsGge.InfiniteVolume.Hierarchy.UniquenessWiring

/-!
# HI-14 → HI-01 bridge (hard-chain, round 68)

`HI14Statement` (UniquenessWiring.lean, the approved statement with its probe-local helpers restated verbatim) holds:
it is `localized_hamiltonian_comparison` up to unfolding of the verbatim helper definitions.
-/

set_option autoImplicit false

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

theorem hi14Statement_holds : HI14Statement := by
  intro j hj
  exact NlsGge.InfiniteVolume.Hierarchy.localized_hamiltonian_comparison j hj

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
