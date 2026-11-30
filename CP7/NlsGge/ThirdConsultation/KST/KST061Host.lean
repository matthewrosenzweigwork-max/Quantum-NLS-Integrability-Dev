import Mathlib
import NlsGge.Atomic.KST.KST059
import NlsGge.ThirdConsultation.KST.KST034Host

/-


   namespace has its own FiniteFourierSupport from Pro round 12 -- different full name, never open both namespaces),
   pairFiniteGap (:196).  Neither is defined in the KST namespace in NlsGge (grep) nor in another worker's candidate.
   LEXICAL REPAIR (elaboration only): `actualGapSequence` in pairFiniteGap is the landed
   NlsGge.Atomic.KST059.actualGapSequence (body lamPlus - lamMinus, PeriodicPair = PotPair; same body as the design's
   actualGapSequence), selectively opened as in the landed KST052 precedent. -/
set_option autoImplicit false
noncomputable section
open NlsGge.GK38
open NlsGge.Atomic.KST059 (actualGapSequence)

namespace NlsGge.ThirdConsultation.KST

def FiniteFourierSupport (J : ℕ) (r : RawPair) : Prop :=
  ∀ channel m, J < m.natAbs → r channel m = 0

def pairFiniteGap (φ : PotPair) : Prop :=
  {n : ℤ | actualGapSequence φ n ≠ 0}.Finite

end NlsGge.ThirdConsultation.KST
end
