import LiebLiniger.FixedPeriod.Conditional.Nls004G08Domination
import LiebLiniger.FixedPeriod.Conditional.Nls004G08Core
import LiebLiniger.FixedPeriod.Conditional.Nls004G05Convergence
import LiebLiniger.FixedPeriod.Conditional.Nls004G05Majorant

/-! G08 P7: specialize the Schur ball estimate to the full geometric energy.
Support only; independent source-aware review remains required. -/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot NlsGge.Schur

/-- For fixed positive scale and bounds, one positive constant controls all
bounded base sequences, radii at least one, and Fourier cutoffs. The integral
is over the open H¹ ball with ordinary complex plane volume. -/
theorem geom_schurBallIntegral_geomEnergy (b lo up : ℝ) (hb : 0 < b)
    (hlo : 0 < lo) (hlu : lo ≤ up) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : BoundedCoefficients lo up, ∀ R : ℝ, 1 ≤ R → ∀ N : ℕ,
      ∫⁻ z in {z | planeH1Norm38 N z < R},
        ENNReal.ofReal (Real.exp (-(geomEnergy b d.val N z))) ∂planeVolume N ≤
        (∏ i : Fin (2 * N + 1), ENNReal.ofReal (Real.pi / rate b d.val (modeIndex N i))) *
          ENNReal.ofReal (Real.exp (C * (1 + R) ^ 9)) := by
  obtain ⟨K2, hK2, hwin⟩ := geomEnergy_ge_gapSum_window_uniform
  obtain ⟨C, K, hC, hK, hKK2, hball⟩ :=
    geom_schurBallIntegral_conditional b lo up hb hlo hlu K2
  refine ⟨C, hC, fun d R hR N => ?_⟩
  exact hball d R hR N (geomEnergy b d.val N)
    (continuous_geomEnergy lo up b hb hlo hlu d N).measurable
    (geomEnergy_nonneg lo up b hb hlo hlu d N)
    (geomEnergy_dominates_planeGapActionV b lo up hb hlo hlu K K2 hK2 hKK2 hK
      (hwin b lo up hb hlo hlu) d R hR N)

end LiebLiniger.FixedPeriod.Conditional.Nls004
