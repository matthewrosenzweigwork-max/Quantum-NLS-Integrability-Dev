import NlsGge.ThirdConsultation.PDE.BirkhoffInversePolyFinal

set_option autoImplicit false
open NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.Atomic.Common

namespace NlsGge.Signed.Periodic

theorem actual_inverse_sobolev_bound (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, 1 ≤ d ∧
      ∀ z : SobolevCarrier38 (m : ℝ),
        ‖inverseBirkhoffSobolev m z‖ ≤
          C * (1 + ‖z‖ + ‖carrierIncl38 (r := ((1 : ℕ) : ℝ)) (s := (m : ℝ))
              (by exact_mod_cast hm) z‖) ^ d := by
  obtain ⟨C, hC, hb⟩ := NlsGge.ThirdConsultation.PDE.actualBirkhoffTop38_inverse_polynomial m hm
  refine ⟨C, hC.le, 4 * m - 2, by omega, fun z => ?_⟩
  have hT : ‖NlsGge.ThirdConsultation.PDE.actualBirkhoffTop38.TinvC m z‖ =
      ‖inverseBirkhoffSobolev m z‖ := by
    rw [NlsGge.ThirdConsultation.PDE.actualBirkhoffTop38_TinvC]
    exact (physicalSobolevFourierEquiv38 (m : ℝ)).norm_map _
  have h1 : (1 + ‖z‖) ≤ 1 + ‖z‖ + ‖carrierIncl38 (r := ((1 : ℕ) : ℝ)) (s := (m : ℝ))
      (by exact_mod_cast hm) z‖ := by linarith [norm_nonneg (carrierIncl38 (r := ((1 : ℕ) : ℝ)) (s := (m : ℝ))
      (by exact_mod_cast hm) z)]
  calc ‖inverseBirkhoffSobolev m z‖ = _ := hT.symm
    _ ≤ C * (1 + ‖z‖) ^ (4 * m - 2) := hb z
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h1 _) hC.le

end NlsGge.Signed.Periodic
