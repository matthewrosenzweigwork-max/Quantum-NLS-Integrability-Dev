import LiebLiniger.FixedPeriod.Quantum.Q1017OneBetheCoordinate
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Physical norm of the explicit Q1-017 one-particle source wave. The
construction uses the existing mass-L interval measure and the same actual
unitaries/sector vector as the source coordinate-action result. This is
bounded source-only work; no eigenvalue or Bethe completeness is asserted. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- The explicit source one-particle Bethe wave has norm one in the SAME
actual physical circle symmetric sector, for every real momentum k. -/
theorem q1017OneBetheVector_norm (k : ℝ) : ‖q1017OneBetheVector L k‖ = 1 := by
  let μ := transferIntervalMeasure L
  let w := q1017OneBetheIntervalWave L k
  let c : ℂ := (Real.sqrt L : ℂ)⁻¹
  let u : Lp ℂ 2 μ := (q1017OneBetheIntervalWave_memLp L k).toLp w
  have hnorm : ∀ x : ℝ, ‖w x‖ = ‖c‖ := by
    intro x
    simp only [w, c, q1017OneBetheIntervalWave, norm_mul,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have heq : eLpNorm w 2 μ = eLpNorm (fun _ : ℝ => c) 2 μ :=
    eLpNorm_congr_norm_ae (q1017OneBetheIntervalWave_memLp L k).aestronglyMeasurable
      aestronglyMeasurable_const (Filter.Eventually.of_forall hnorm)
  have huconst : ‖u‖ = ‖Lp.const 2 μ c‖ := by
    calc
      _ = ENNReal.toReal (eLpNorm w 2 μ) := Lp.norm_toLp w _
      _ = ENNReal.toReal (eLpNorm (fun _ : ℝ => c) 2 μ) := congrArg ENNReal.toReal heq
      _ = ‖Lp.const 2 μ c‖ := by rw [← MemLp.toLp_const, Lp.norm_toLp]
  have hμ : μ.real Set.univ = L := by
    rw [measureReal_def, transferIntervalMeasure_univ, ENNReal.toReal_ofReal (Fact.out : 0 < L).le]
  have hc : ‖Lp.const 2 μ c‖ = 1 := by
    rw [Lp.norm_const' (2 : ℝ≥0∞) μ c (by norm_num) (by norm_num), hμ]
    have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 (Fact.out : 0 < L)
    norm_num only [ENNReal.toReal_ofNat]
    dsimp only [c]
    rw [← Real.sqrt_eq_rpow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs, inv_mul_cancel₀ hs.ne']
  have hu : ‖u‖ = 1 := huconst.trans hc
  change ‖pureTensorL2 (ι := Fin 1) (volume : Measure (AddCircle L))
    ((circleIntervalL2Equiv L).symm u)‖ = 1
  rw [← mixedTensorL2_diagonal, norm_mixedTensorL2, Fintype.prod_unique,
    (circleIntervalL2Equiv L).symm.norm_map, hu]

/-- Its norm proof supplies the nonzero fact rather than assuming it. -/
theorem q1017OneBetheVector_ne_zero (k : ℝ) : q1017OneBetheVector L k ≠ 0 := by
  intro h
  have hn := q1017OneBetheVector_norm L k
  rw [h, norm_zero] at hn
  norm_num at hn
end LiebLiniger.FixedPeriod.Quantum
end
