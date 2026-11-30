import Mathlib
import NlsGge.Atomic.DM.DM004
import NlsGge.Atomic.KST.KST013

/-


   KST013.dirac minus z times the domain inclusion).  Not defined anywhere in NlsGge (grep) nor in another worker's
   candidate (grep).  `Potential` is the landed NlsGge.ThirdConsultation.KST.Potential (DM004); `dirac` is the landed
   NlsGge.Atomic.KST013.dirac (opened exactly as in the design header). -/
set_option autoImplicit false
noncomputable section
open NlsGge.Atomic.KST013

namespace NlsGge.ThirdConsultation.KST

def eigenspace (φ : Potential) (z : ℂ) : Submodule ℂ (dirac φ).domain :=
  LinearMap.ker ((dirac φ).toFun - z • (dirac φ).domain.subtype)

end NlsGge.ThirdConsultation.KST
end
