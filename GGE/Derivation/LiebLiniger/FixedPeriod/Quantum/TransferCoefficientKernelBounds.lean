import LiebLiniger.FixedPeriod.Quantum.OrderingSimplex
import LiebLiniger.FixedPeriod.Quantum.IntegralKernelOperator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
Sharp L² estimates for the literal interval transfer kernels. Their actual
ordering-region measures and phase bounds are proved upstream. This file adds
no operator, Hilbert-Schmidt, compactness or assumed target-norm infrastructure.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace LiebLiniger.FixedPeriod.Quantum

/-- A literal bounded indicator kernel is controlled by the square root of its
actual support measure. The hypotheses here are pointwise data, not a norm bound. -/
theorem norm_toLp_indicator_le_sqrt_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (f : α → ℂ) (hf : MemLp (s.indicator f) 2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ s, ‖f x‖ ≤ C) :
    ‖hf.toLp (s.indicator f)‖ ≤ C * Real.sqrt ((μ s).toReal) := by
  let g : Lp ℝ 2 μ := indicatorConstLp 2 hs hμs C
  have hle : ‖hf.toLp (s.indicator f)‖ ≤ ‖g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf.coeFn_toLp,
      (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := C))] with x hx hg
    change ‖hf.toLp (s.indicator f) x‖ ≤ ‖indicatorConstLp 2 hs hμs C x‖
    rw [hx, hg]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs,
        Real.norm_eq_abs, abs_of_nonneg hC]
      exact hbound x hxs
    · simp only [Set.indicator_of_notMem hxs, norm_zero, le_refl]
  calc
    _ ≤ ‖g‖ := hle
    _ = C * Real.sqrt ((μ s).toReal) := by
      rw [norm_indicatorConstLp (p := 2) (hs := hs) (hμs := hμs) (c := C)
        (by norm_num) (by simp)]
      simp only [Real.norm_eq_abs, abs_of_nonneg hC, ENNReal.toReal_ofNat, measureReal_def]
      rw [← Real.sqrt_eq_rpow]

/-- The actual A kernel as a square-integrable function, without symmetrization. -/
def transferKernelAL2 {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    Lp ℂ 2 (transferKernelMeasure L r) :=
  (memLp_transferKernelA hL ζ r).toLp (transferKernelA L ζ r)

/-- The actual D kernel as a square-integrable function, without symmetrization. -/
def transferKernelDL2 {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    Lp ℂ 2 (transferKernelMeasure L r) :=
  (memLp_transferKernelD hL ζ r).toLp (transferKernelD L ζ r)

private theorem sqrt_transfer_volume {L : ℝ} (hL : 0 ≤ L) (r : ℕ) :
    Real.sqrt (L ^ (2 * r) / ((2 * r).factorial : ℝ)) =
      L ^ r / Real.sqrt ((2 * r).factorial : ℝ) := by
  rw [Real.sqrt_div (pow_nonneg hL _) _, show 2 * r = r * 2 by omega, pow_mul,
    Real.sqrt_sq (pow_nonneg hL _)]

theorem norm_transferKernelAL2_le {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    ‖transferKernelAL2 hL ζ r‖ ≤
      Real.exp (L * |ζ.im| / 2) * L ^ r / Real.sqrt ((2 * r).factorial : ℝ) := by
  have h := norm_toLp_indicator_le_sqrt_measure (transferKernelMeasure L r)
    (transferOrderingA L r) (measurableSet_transferOrderingA L r) (measure_ne_top _ _)
    (fun z => transferPhaseA L ζ (transferDisplacement z))
    (memLp_transferKernelA hL ζ r) (Real.exp (L * |ζ.im| / 2)) (Real.exp_pos _).le
    (fun z hz => transferPhaseA_norm_le ζ (transferDisplacement_mem_Icc_A hL hz))
  change ‖transferKernelAL2 hL ζ r‖ ≤ _ at h
  rw [transferOrderingA_volume hL r,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hL _) (Nat.cast_nonneg _)),
    sqrt_transfer_volume hL r, ← mul_div_assoc] at h
  exact h

theorem norm_transferKernelDL2_le {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    ‖transferKernelDL2 hL ζ r‖ ≤
      Real.exp (L * |ζ.im| / 2) * L ^ r / Real.sqrt ((2 * r).factorial : ℝ) := by
  have h := norm_toLp_indicator_le_sqrt_measure (transferKernelMeasure L r)
    (transferOrderingD L r) (measurableSet_transferOrderingD L r) (measure_ne_top _ _)
    (fun z => transferPhaseD L ζ (transferDisplacement z))
    (memLp_transferKernelD hL ζ r) (Real.exp (L * |ζ.im| / 2)) (Real.exp_pos _).le
    (fun z hz => transferPhaseD_norm_le ζ (transferDisplacement_mem_Icc_D hL hz))
  change ‖transferKernelDL2 hL ζ r‖ ≤ _ at h
  rw [transferOrderingD_volume hL r,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hL _) (Nat.cast_nonneg _)),
    sqrt_transfer_volume hL r, ← mul_div_assoc] at h
  exact h

/-- Positive-degree raw coefficients are literally the sum of the two source kernels. -/
theorem transferCoefficientRawKernelL2_eq_add {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ)
    {r : ℕ} (hr : r ≠ 0) :
    transferCoefficientRawKernelL2 hL ζ r = transferKernelAL2 hL ζ r + transferKernelDL2 hL ζ r := by
  change (memLp_transferCoefficientRawKernel hL ζ r).toLp (transferCoefficientRawKernel L ζ r) =
    (memLp_transferKernelA hL ζ r).toLp (transferKernelA L ζ r) +
      (memLp_transferKernelD hL ζ r).toLp (transferKernelD L ζ r)
  rw [← MemLp.toLp_add]
  apply MemLp.toLp_congr
  exact Filter.Eventually.of_forall fun z => by
    simp only [transferCoefficientRawKernel, if_neg hr]

/-- The source free scalar has exactly its two free diagonal exponentials. -/
theorem transferVacuumScalar_eq_freePhases (L : ℝ) (ζ : ℂ) :
    transferVacuumScalar L ζ = transferPhaseA L ζ 0 + transferPhaseD L ζ 0 := by
  unfold transferVacuumScalar transferPhaseA transferPhaseD
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [Complex.two_cos]
  have hp : (ζ * (L : ℂ) / 2) * Complex.I = Complex.I * ζ * (L : ℂ) / 2 := by ring
  have hm : -(ζ * (L : ℂ) / 2) * Complex.I = -Complex.I * ζ * (L : ℂ) / 2 := by ring
  rw [hp, hm, add_comm]

theorem transferVacuumScalar_norm_le {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) :
    ‖transferVacuumScalar L ζ‖ ≤ 2 * Real.exp (L * |ζ.im| / 2) := by
  rw [transferVacuumScalar_eq_freePhases]
  calc
    _ ≤ ‖transferPhaseA L ζ 0‖ + ‖transferPhaseD L ζ 0‖ := norm_add_le _ _
    _ ≤ Real.exp (L * |ζ.im| / 2) + Real.exp (L * |ζ.im| / 2) :=
      add_le_add (transferPhaseA_norm_le ζ ⟨le_rfl, hL⟩)
        (transferPhaseD_norm_le ζ ⟨neg_nonpos.mpr hL, le_rfl⟩)
    _ = _ := by ring

/-- Degree zero remains the separately specified scalar on the empty product,
whose measure is one even though the one-particle physical measure has mass L. -/
theorem norm_transferCoefficientRawKernelL2_zero {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) :
    ‖transferCoefficientRawKernelL2 hL ζ 0‖ = ‖transferVacuumScalar L ζ‖ := by
  have hk : transferCoefficientRawKernelL2 hL ζ 0 =
      Lp.const 2 (transferKernelMeasure L 0) (transferVacuumScalar L ζ) := by
    change (memLp_transferCoefficientRawKernel hL ζ 0).toLp (transferCoefficientRawKernel L ζ 0) =
      (memLp_const (transferVacuumScalar L ζ) :
        MemLp (fun _ : TransferCoordinate 0 × TransferCoordinate 0 => transferVacuumScalar L ζ)
          2 (transferKernelMeasure L 0)).toLp (fun _ => transferVacuumScalar L ζ)
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun z => congrFun (transferCoefficientRawKernel_zero L ζ) z
  have hmass : transferKernelMeasure L 0 univ = 1 := by
    simp only [transferKernelMeasure]
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    simp [transferCoordinateMeasure, Measure.pi_univ]
  rw [hk, Lp.norm_const' (p := 2) (μ := transferKernelMeasure L 0)
    (c := transferVacuumScalar L ζ) (by norm_num) (by simp)]
  simp only [measureReal_def, hmass, ENNReal.toReal_one, Real.one_rpow, mul_one]

/-- The exact source factor 2 comes solely from the two actual kernel summands;
the vacuum is handled by its source free scalar, not an absent-coordinate formula. -/
theorem norm_transferCoefficientRawKernelL2_le_factorial {L : ℝ} (hL : 0 ≤ L)
    (ζ : ℂ) (r : ℕ) :
    ‖transferCoefficientRawKernelL2 hL ζ r‖ ≤
      2 * Real.exp (L * |ζ.im| / 2) * L ^ r / Real.sqrt ((2 * r).factorial : ℝ) := by
  by_cases hr : r = 0
  · subst r
    rw [norm_transferCoefficientRawKernelL2_zero]
    simpa only [Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, pow_zero,
      mul_one, div_one] using transferVacuumScalar_norm_le hL ζ
  · rw [transferCoefficientRawKernelL2_eq_add hL ζ hr]
    calc
      _ ≤ ‖transferKernelAL2 hL ζ r‖ + ‖transferKernelDL2 hL ζ r‖ := norm_add_le _ _
      _ ≤ (Real.exp (L * |ζ.im| / 2) * L ^ r / Real.sqrt ((2 * r).factorial : ℝ)) +
          (Real.exp (L * |ζ.im| / 2) * L ^ r / Real.sqrt ((2 * r).factorial : ℝ)) :=
        add_le_add (norm_transferKernelAL2_le hL ζ r) (norm_transferKernelDL2_le hL ζ r)
      _ = _ := by ring

/-- The literal separate symmetrization in BOTH input and output blocks is a
contraction, so the actual source coefficient kernel has the same sharp bound. -/
theorem norm_transferCoefficientKernelL2_le_factorial {L : ℝ} (hL : 0 ≤ L)
    (ζ : ℂ) (r : ℕ) :
    ‖transferCoefficientKernelL2 hL ζ r‖ ≤
      2 * Real.exp (L * |ζ.im| / 2) * L ^ r / Real.sqrt ((2 * r).factorial : ℝ) := by
  change ‖symmetrizeKernelL2 (ι := Fin r) (κ := Fin r) (transferIntervalMeasure L)
    (transferCoefficientRawKernelL2 hL ζ r)‖ ≤ _
  exact (norm_symmetrizeKernelL2_apply_le _ _).trans
    (norm_transferCoefficientRawKernelL2_le_factorial hL ζ r)

end LiebLiniger.FixedPeriod.Quantum
