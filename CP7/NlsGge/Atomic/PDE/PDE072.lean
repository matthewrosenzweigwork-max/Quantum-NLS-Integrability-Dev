import Mathlib
import NlsGge.ThirdConsultation.PDE.ActualEnsemble
import NlsGge.ThirdConsultation.PDE.PDE072Sup
import NlsGge.Birkhoff.S04FiniteGapInvariance38

/-
   namespace NlsGge.ThirdConsultation.PDE. Head VERBATIM from Pro r14 '### PDE-072' (+ open ...Common, repair 22 addendum).
   Proof: landed NlsGge.Birkhoff.finiteGapField_rotation_of (S04FiniteGapInvariance38) at B = actualBirkhoffTop38,
   S = nlsFlowL2, Ω = actualOmega, hΩ = PDE072Aux.actual_rotation_Phi; finiteGapField Λ z := actualBirkhoffTop38.
   finiteGapField38 Λ z by definition (ActualEnsemble). Source prerequisite PDE-067 enters through the same rotation
   content (PDE-061 actualOmega, PDE-066); the record itself is not usable since it hides Ω existentially.
   MAIN-ONLY. -/
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff
open NlsGge.SpectralFoundations NlsGge.GK38 NlsGge.Atomic.Common
open NlsGge.GKDefinitionDesign NlsGge.NLS38
open NlsGge.ThirdConsultation.Common
namespace NlsGge.ThirdConsultation.PDE

theorem actual_finiteGapField_twist
    (Lambda : Finset ℤ) (z : Lambda → ℂ) (t : ℝ) :
  nlsFlowL2 t (finiteGapField Lambda z) =
    finiteGapField Lambda
      (NlsGge.NLS38.twist
        (NlsGge.Birkhoff.kappaΛ38 actualOmega Lambda t) z) :=
  NlsGge.Birkhoff.finiteGapField_rotation_of actualBirkhoffTop38 nlsFlowL2 actualOmega
    PDE072Aux.actual_rotation_Phi Lambda z t

end NlsGge.ThirdConsultation.PDE
