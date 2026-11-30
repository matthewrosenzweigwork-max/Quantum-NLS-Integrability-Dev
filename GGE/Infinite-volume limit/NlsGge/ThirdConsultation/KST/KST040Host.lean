import Mathlib
import NlsGge.Atomic.KST.KST002
import NlsGge.Atomic.KST.KST027
import NlsGge.ThirdConsultation.KST.KST034Host

/-


   11-12 entry touches them).  Neither is defined anywhere in NlsGge (grep) nor in another worker's candidate (grep).
   Already landed and imported, NOT redeclared: RawPair / weightedCoeffs / weightedLift (KST034Host), Weighted /
-/
set_option autoImplicit false
noncomputable section
open NlsGge.Atomic.KST002 NlsGge.Pilot

namespace NlsGge.ThirdConsultation.KST

def coefficientInvolution (ε : ℝ) (r : RawPair) : RawPair :=
  fun channel m => (ε : ℂ) * star (r (!channel) (-m))

def weightedInvolution (ω : ℤ → ℝ)
    [Fact (∀ m : ℤ, 0 < periodOneWeight ω m ^ 2)]
    (ε : ℝ) (x : Weighted ω) : Weighted ω :=
  weightedLift ω (coefficientInvolution ε (weightedCoeffs ω x))

end NlsGge.ThirdConsultation.KST
end
