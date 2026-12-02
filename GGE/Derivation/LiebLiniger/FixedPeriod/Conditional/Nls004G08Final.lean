import LiebLiniger.FixedPeriod.Conditional.Nls004G08Energy
import LiebLiniger.FixedPeriod.Conditional.Nls004G06aRaw
import LiebLiniger.FixedPeriod.Conditional.Nls004G26Defs
import LiebLiniger.FixedPeriod.Conditional.Nls004G07Repaired

/-! G08 P8: the literal open-ball integral divided by the free Gaussian normalizer.
The normalizer is the existing G26 definition. Support only; independent review
of the statement, sources and prerequisite chain remains required. -/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot NlsGge.Schur NlsGge.Measure MeasureTheory

/-- The raw geometric Boltzmann integral over the open plane H¹ ball. -/
def rawBallIntegral (b : ℝ) (c : ℕ → ℝ) (N : ℕ) (R : ℝ) : ℝ :=
  ∫ z in {z : FourierPlane N | planeH1Norm38 N z < R},
    Real.exp (-(geomEnergy b c N z)) ∂planeVolume N

/-- The free normalizer is positive for every bounded positive base sequence. -/
theorem freeZ_pos (b lo up : ℝ) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) : 0 < freeZ b d.val N := by
  unfold freeZ
  exact Finset.prod_pos fun i _ => div_pos Real.pi_pos
    (V_pos lo up b hlo hlu d (2 * Real.pi * (modeIndex N i : ℝ)))

/-- The coordinate product is exactly the product over all integer modes
from `-N` to `N`, including zero. -/
theorem freeZ_eq_modes (b : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    freeZ b c N = ∏ n ∈ modes N, Real.pi / rate b c n := by
  have himage : Finset.univ.image (modeIndex N) = modes N := by
    ext n
    constructor
    · intro hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr (modeIndex_bounds N i)
    · intro hn
      obtain ⟨i, hi⟩ := modeIndex_covers N n
        (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  rw [freeZ, ← himage, Finset.prod_image]
  exact fun i _ j _ hij => modeIndex_injective N hij

/-- The free product uses exactly the original full-weight rates of the
geometric coefficient sequence, without any extra volume normalization. -/
theorem freeZ_eq_original (b : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    freeZ b c N =
      ∏ i : Fin (2 * N + 1), Real.pi / fullWeightRate (geom b c) (modeIndex N i) := by
  simp only [freeZ, fullWeightRate, weight_geom_eq_dilated, rate, V]

/-- The geometric Schur ball bound, uniformly in the bounded base sequence,
radius at least one, and Fourier cutoff, after fixing the scale and bounds. -/
theorem geom_G08 (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : BoundedCoefficients lo up, ∀ R : ℝ, 1 ≤ R → ∀ N : ℕ,
      rawBallIntegral b d.val N R / freeZ b d.val N ≤ Real.exp (C * (1 + R) ^ 9) := by
  obtain ⟨C, hC, hball⟩ := geom_schurBallIntegral_geomEnergy b lo up hb hlo hlu
  refine ⟨C, hC, fun d R hR N => ?_⟩
  have hfree : 0 < freeZ b d.val N := freeZ_pos b lo up hlo hlu d N
  have hint := (integrable_exp_neg_geomEnergy lo up b hb hlo hlu d N).integrableOn
    (s := {z | planeH1Norm38 N z < R})
  have hreal : ENNReal.ofReal (rawBallIntegral b d.val N R) =
      ∫⁻ z in {z | planeH1Norm38 N z < R},
        ENNReal.ofReal (Real.exp (-(geomEnergy b d.val N z))) ∂planeVolume N :=
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)
  have hprod : ENNReal.ofReal (freeZ b d.val N) =
      ∏ i : Fin (2 * N + 1), ENNReal.ofReal (Real.pi / rate b d.val (modeIndex N i)) :=
    ENNReal.ofReal_prod_of_nonneg fun i _ => (div_pos Real.pi_pos
      (V_pos lo up b hlo hlu d (2 * Real.pi * (modeIndex N i : ℝ)))).le
  have hbound := hball d R hR N
  rw [← hreal, ← hprod, ← ENNReal.ofReal_mul hfree.le] at hbound
  apply (div_le_iff₀ hfree).mpr
  rw [mul_comm]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hfree.le (Real.exp_pos _).le)).mp hbound

end LiebLiniger.FixedPeriod.Conditional.Nls004
