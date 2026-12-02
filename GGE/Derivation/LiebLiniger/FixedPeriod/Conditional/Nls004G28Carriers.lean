import LiebLiniger.FixedPeriod.Conditional.Nls004G28aCoeff
import NlsGge.Sobolev.WeightedHilbert
import NlsGge.Sobolev.SourceEmbeddings

/-! Support-only G28c: genuine coefficient-weighted real Hilbert carriers.
The period and Sobolev order retain their literal meanings. No Gibbs or
geometric convergence claim is made by these carrier constructions.
S1–S4 hold for every real order. Fourier synthesis (S5) uses `hr : 0 ≤ r`,
as authorized by the coordinator for the plan’s nonnegative-order G28 target. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open LiebLiniger.FixedPeriod.Quantum NlsGge.Pilot AddCircle
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The square of the physical Sobolev multiplier, for every real order. -/
def physicalHrWeight (L r : ℝ) (n : ℤ) : ℝ :=
  LLFPQ3009SobolevWeight L r n ^ 2

theorem physicalHrWeight_pos (L r : ℝ) (n : ℤ) :
    0 < physicalHrWeight L r n := sq_pos_of_pos (sobolevWeight_pos L r n)

instance physicalHrWeightPositive (L r : ℝ) :
    Fact (∀ n : ℤ, 0 < physicalHrWeight L r n) := ⟨physicalHrWeight_pos L r⟩

/-- The genuine real Hilbert space of weighted square-summable coefficients. -/
abbrev PhysicalHr (L r : ℝ) : Type := WeightedRealHilbert (physicalHrWeight L r)

instance physicalHrCoeFun (L r : ℝ) : CoeFun (PhysicalHr L r) (fun _ => ℤ → ℂ) :=
  ⟨fun x => (show WeightedHilbert (physicalHrWeight L r) from x)⟩

private theorem physicalHrWeight_sqrt (L r : ℝ) (n : ℤ) :
    Real.sqrt (physicalHrWeight L r n) = LLFPQ3009SobolevWeight L r n := by
  exact Real.sqrt_sq (sobolevWeight_pos L r n).le

/-- Embed an actual Sobolev physical field by its orthonormal coefficients. -/
def physicalHrOfSobolev (L r : ℝ) [Fact (0 < L)]
    (u : LLFPPeriodPhysicalL2 L) (hu : LLFPIsInSobolev L r u) : PhysicalHr L r :=
  ⟨periodFourierCoefficient L u, by
    change Memℓp (weightedCoordinates (physicalHrWeight L r)
      (periodFourierCoefficient L u)) 2
    have h : weightedCoordinates (physicalHrWeight L r) (periodFourierCoefficient L u) =
        LLFPSobolevSeq L r u := by
      funext n
      exact congrArg (fun a : ℝ => (a : ℂ) * periodFourierCoefficient L u n)
        (physicalHrWeight_sqrt L r n)
    rw [h]
    exact hu⟩

theorem physicalHrOfSobolev_apply (L r : ℝ) [Fact (0 < L)]
    (u : LLFPPeriodPhysicalL2 L) (hu : LLFPIsInSobolev L r u) (n : ℤ) :
    (physicalHrOfSobolev L r u hu : ℤ → ℂ) n = periodFourierCoefficient L u n := rfl

theorem physicalHrOfSobolev_norm (L r : ℝ) [Fact (0 < L)]
    (u : LLFPPeriodPhysicalL2 L) (hu : LLFPIsInSobolev L r u) :
    ‖physicalHrOfSobolev L r u hu‖ = ‖LLFPSobolevCoords L r u‖ := by
  change ‖weightedLinearMap (physicalHrWeight L r) _‖ = _
  congr 1
  apply lp.ext
  funext n
  rw [LLFPSobolevCoords, dite_eq_left hu]
  exact congrArg (fun a : ℝ => (a : ℂ) * periodFourierCoefficient L u n)
    (physicalHrWeight_sqrt L r n)

private theorem physicalCoefficient_add (L : ℝ) [Fact (0 < L)]
    (u v : LLFPPeriodPhysicalL2 L) (n : ℤ) :
    periodFourierCoefficient L (u + v) n =
      periodFourierCoefficient L u n + periodFourierCoefficient L v n := by
  simp only [periodFourierCoefficient_eq_physicalInner, inner_add_right]

private theorem physicalCoefficient_smul (L : ℝ) [Fact (0 < L)]
    (a : ℝ) (u : LLFPPeriodPhysicalL2 L) (n : ℤ) :
    periodFourierCoefficient L (a • u) n = a • periodFourierCoefficient L u n := by
  change periodFourierCoefficient L ((a : ℂ) • u) n = _
  simp only [periodFourierCoefficient_eq_physicalInner, inner_smul_right,
    Complex.real_smul]

theorem physicalIsInSobolev_add (L r : ℝ) [Fact (0 < L)]
    (u v : LLFPPeriodPhysicalL2 L)
    (hu : LLFPIsInSobolev L r u) (hv : LLFPIsInSobolev L r v) :
    LLFPIsInSobolev L r (u + v) := by
  have h : LLFPSobolevSeq L r (u + v) = LLFPSobolevSeq L r u + LLFPSobolevSeq L r v := by
    funext n
    simp only [LLFPSobolevSeq, physicalCoefficient_add, Pi.add_apply, mul_add]
  change Memℓp (LLFPSobolevSeq L r (u + v)) 2
  rw [h]
  exact hu.add hv

theorem physicalIsInSobolev_smul (L r : ℝ) [Fact (0 < L)]
    (a : ℝ) (u : LLFPPeriodPhysicalL2 L) (hu : LLFPIsInSobolev L r u) :
    LLFPIsInSobolev L r (a • u) := by
  have h : LLFPSobolevSeq L r (a • u) = a • LLFPSobolevSeq L r u := by
    funext n
    simp only [LLFPSobolevSeq, physicalCoefficient_smul, Pi.smul_apply,
      Complex.real_smul]
    ring
  change Memℓp (LLFPSobolevSeq L r (a • u)) 2
  rw [h]
  exact hu.const_smul a

theorem physicalHrOfSobolev_add (L r : ℝ) [Fact (0 < L)]
    (u v : LLFPPeriodPhysicalL2 L)
    (hu : LLFPIsInSobolev L r u) (hv : LLFPIsInSobolev L r v) :
    physicalHrOfSobolev L r (u + v) (physicalIsInSobolev_add L r u v hu hv) =
      physicalHrOfSobolev L r u hu + physicalHrOfSobolev L r v hv := by
  apply Subtype.ext
  funext n
  exact physicalCoefficient_add L u v n

theorem physicalHrOfSobolev_smul (L r : ℝ) [Fact (0 < L)]
    (a : ℝ) (u : LLFPPeriodPhysicalL2 L) (hu : LLFPIsInSobolev L r u) :
    physicalHrOfSobolev L r (a • u) (physicalIsInSobolev_smul L r a u hu) =
      a • physicalHrOfSobolev L r u hu := by
  apply Subtype.ext
  funext n
  exact physicalCoefficient_smul L a u n

private def weightedScaleEquiv (w v : ℤ → ℝ)
    [Fact (∀ n, 0 < w n)] [Fact (∀ n, 0 < v n)]
    (a : ℝ) (ha : a ≠ 0) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hcv : ∀ n, v n ≤ C * w n) (hdw : ∀ n, w n ≤ D * v n) :
    WeightedRealHilbert w ≃L[ℝ] WeightedRealHilbert v where
  toFun x := a • weightedRealComparisonContinuous w v C hC hcv x
  invFun y := a⁻¹ • weightedRealComparisonContinuous v w D hD hdw y
  left_inv x := by
    apply Subtype.ext
    funext n
    change ((a⁻¹ : ℝ) : ℂ) * ((a : ℂ) * (show WeightedHilbert w from x) n) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha, Complex.ofReal_one, one_mul]
  right_inv y := by
    apply Subtype.ext
    funext n
    change (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * (show WeightedHilbert v from y) n) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha, Complex.ofReal_one, one_mul]
  map_add' x y := by rw [map_add, smul_add]
  map_smul' b x := by
    change a • (weightedRealComparisonContinuous w v C hC hcv (b • x)) =
      b • (a • weightedRealComparisonContinuous w v C hC hcv x)
    rw [map_smul]
    exact smul_comm a b _
  continuous_toFun := (weightedRealComparisonContinuous w v C hC hcv).continuous.const_smul a
  continuous_invFun := (weightedRealComparisonContinuous v w D hD hdw).continuous.const_smul a⁻¹

private theorem physicalHrWeight_comparisons (L r : ℝ) [Fact (0 < L)] :
    (∀ n, physicalHrWeight 1 r n ≤ (max 1 (L ^ r)) ^ 2 * physicalHrWeight L r n) ∧
    (∀ n, physicalHrWeight L r n ≤ ((min 1 (L ^ r))⁻¹) ^ 2 * physicalHrWeight 1 r n) := by
  have hm := (sobolevWeight_ratio_bounds L r).1
  constructor
  · intro n
    have h := ((div_le_iff₀ (sobolevWeight_pos L r n)).mp
      ((sobolevWeight_ratio_bounds L r).2.2 n).2)
    have hs := pow_le_pow_left₀ (sobolevWeight_pos 1 r n).le h 2
    simpa only [physicalHrWeight, mul_pow] using hs
  · intro n
    have h := ((le_div_iff₀ (sobolevWeight_pos L r n)).mp
      ((sobolevWeight_ratio_bounds L r).2.2 n).1)
    have hi : LLFPQ3009SobolevWeight L r n ≤
        (min 1 (L ^ r))⁻¹ * LLFPQ3009SobolevWeight 1 r n := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using h)
    have hs := pow_le_pow_left₀ (sobolevWeight_pos L r n).le hi 2
    simpa only [physicalHrWeight, mul_pow] using hs

/-- Literal period rescaling on all weighted sequences, including negative orders. -/
def physicalHrScale (L r : ℝ) [Fact (0 < L)] : PhysicalHr L r ≃L[ℝ] PhysicalHr 1 r :=
  weightedScaleEquiv (physicalHrWeight L r) (physicalHrWeight 1 r)
    (Real.sqrt L) (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne'
    ((max 1 (L ^ r)) ^ 2) (((min 1 (L ^ r))⁻¹) ^ 2)
    (sq_nonneg _) (sq_nonneg _)
    (physicalHrWeight_comparisons L r).1 (physicalHrWeight_comparisons L r).2

theorem physicalHrScale_apply (L r : ℝ) [Fact (0 < L)]
    (x : PhysicalHr L r) (n : ℤ) :
    (physicalHrScale L r x : ℤ → ℂ) n = (Real.sqrt L : ℂ) * (x : ℤ → ℂ) n := rfl

theorem physicalHrScale_symm_apply (L r : ℝ) [Fact (0 < L)]
    (y : PhysicalHr 1 r) (n : ℤ) :
    ((physicalHrScale L r).symm y : ℤ → ℂ) n =
      (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * (y : ℤ → ℂ) n := rfl

theorem physicalHrScale_norm_bounds (L r : ℝ) [Fact (0 < L)] (x : PhysicalHr L r) :
    Real.sqrt L * min 1 (L ^ r) * ‖x‖ ≤ ‖physicalHrScale L r x‖ ∧
    ‖physicalHrScale L r x‖ ≤ Real.sqrt L * max 1 (L ^ r) * ‖x‖ := by
  have hL := Real.sqrt_pos.mpr (Fact.out : 0 < L)
  have hm := (sobolevWeight_ratio_bounds L r).1
  have hM : 0 ≤ max 1 (L ^ r) := (hm.trans_le min_le_max).le
  have hu := weightedRealComparison_norm_le (physicalHrWeight L r) (physicalHrWeight 1 r)
    ((max 1 (L ^ r)) ^ 2) (sq_nonneg _) (physicalHrWeight_comparisons L r).1 x
  have hv := weightedRealComparison_norm_le (physicalHrWeight 1 r) (physicalHrWeight L r)
    (((min 1 (L ^ r))⁻¹) ^ 2) (sq_nonneg _) (physicalHrWeight_comparisons L r).2
      (physicalHrScale L r x)
  rw [Real.sqrt_sq hM] at hu
  rw [Real.sqrt_sq (inv_nonneg.mpr hm.le)] at hv
  have hnorm : ‖physicalHrScale L r x‖ = Real.sqrt L *
      ‖weightedRealComparisonLinear (physicalHrWeight L r) (physicalHrWeight 1 r)
        ((max 1 (L ^ r)) ^ 2) (sq_nonneg _) (physicalHrWeight_comparisons L r).1 x‖ := by
    change ‖(Real.sqrt L) • weightedRealComparisonContinuous
      (physicalHrWeight L r) (physicalHrWeight 1 r)
      ((max 1 (L ^ r)) ^ 2) (sq_nonneg _) (physicalHrWeight_comparisons L r).1 x‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    rfl
  have hinv : ‖x‖ = (Real.sqrt L)⁻¹ *
      ‖weightedRealComparisonLinear (physicalHrWeight 1 r) (physicalHrWeight L r)
        (((min 1 (L ^ r))⁻¹) ^ 2) (sq_nonneg _) (physicalHrWeight_comparisons L r).2
          (physicalHrScale L r x)‖ := by
    conv_lhs => rw [← (physicalHrScale L r).symm_apply_apply x]
    change ‖(Real.sqrt L)⁻¹ • weightedRealComparisonContinuous
      (physicalHrWeight 1 r) (physicalHrWeight L r)
      (((min 1 (L ^ r))⁻¹) ^ 2) (sq_nonneg _) (physicalHrWeight_comparisons L r).2
      (physicalHrScale L r x)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
    rfl
  constructor
  · have hb := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hL.le)
    rw [← hinv] at hb
    have hc := mul_le_mul_of_nonneg_left hb (mul_pos hL hm).le
    calc
      Real.sqrt L * min 1 (L ^ r) * ‖x‖ ≤
          Real.sqrt L * min 1 (L ^ r) *
            ((Real.sqrt L)⁻¹ * ((min 1 (L ^ r))⁻¹ * ‖physicalHrScale L r x‖)) := hc
      _ = ‖physicalHrScale L r x‖ := by
        field_simp [hL.ne', hm.ne']

  · rw [hnorm]
    exact (mul_le_mul_of_nonneg_left hu hL.le).trans_eq (mul_assoc _ _ _).symm

/-- Agreement with the literal rescaling, with the original measure-equality cast. -/
theorem physicalHrScale_ofSobolev (L r : ℝ) [Fact (0 < L)]
    (u : LLFPPeriodPhysicalL2 L) (hu : LLFPIsInSobolev L r u) :
    physicalHrScale L r (physicalHrOfSobolev L r u hu) =
      physicalHrOfSobolev 1 r
        (periodOne_volume_eq_haar.symm ▸ periodRescaledPhysicalPotential L u :
          Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ))))
        ((isInSobolev_rescaled_iff L r u).mp hu) := by
  apply Subtype.ext
  funext n
  exact (periodFourierCoefficient_rescaled L u n).symm


private theorem physicalHrWeight_two_pi (r : ℝ) (n : ℤ) :
    physicalHrWeight (2 * Real.pi) r n = sobolevModeWeight r n := by
  rw [physicalHrWeight, LLFPQ3009SobolevWeight_sq]
  have hfreq : 2 * Real.pi * (n : ℝ) / (2 * Real.pi) = (n : ℝ) := by
    field_simp [Real.pi_ne_zero]
  rw [hfreq]
  unfold sobolevModeWeight japaneseBracket
  rw [Real.sqrt_eq_rpow]
  have h := Real.rpow_mul (x := 1 + (n : ℝ) ^ 2) (by positivity) (1 / 2) (2 * r)
  have he : (1 / 2 : ℝ) * (2 * r) = r := by ring
  rw [he] at h
  exact h

private theorem physicalHrOne_comparisons (r : ℝ) :
    (∀ n, sobolevModeWeight r n ≤ ((min 1 ((2 * Real.pi) ^ r))⁻¹) ^ 2 *
      physicalHrWeight 1 r n) ∧
    (∀ n, physicalHrWeight 1 r n ≤ (max 1 ((2 * Real.pi) ^ r)) ^ 2 *
      sobolevModeWeight r n) := by
  have : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  constructor
  · intro n
    simpa only [physicalHrWeight_two_pi] using (physicalHrWeight_comparisons (2 * Real.pi) r).2 n
  · intro n
    simpa only [physicalHrWeight_two_pi] using (physicalHrWeight_comparisons (2 * Real.pi) r).1 n

/-- Identity on coefficients, with the physical 2π frequency convention retained. -/
def physicalHrOneToSobolevHilbert (r : ℝ) : PhysicalHr 1 r ≃L[ℝ] SobolevHilbert r :=
  weightedScaleEquiv (physicalHrWeight 1 r) (sobolevModeWeight r) 1 one_ne_zero
    (((min 1 ((2 * Real.pi) ^ r))⁻¹) ^ 2) ((max 1 ((2 * Real.pi) ^ r)) ^ 2)
    (sq_nonneg _) (sq_nonneg _) (physicalHrOne_comparisons r).1 (physicalHrOne_comparisons r).2

theorem physicalHrOneToSobolevHilbert_apply (r : ℝ) (x : PhysicalHr 1 r) (n : ℤ) :
    (show WeightedHilbert (sobolevModeWeight r) from physicalHrOneToSobolevHilbert r x) n =
      (x : ℤ → ℂ) n := by
  change (1 : ℂ) * (x : ℤ → ℂ) n = _
  exact one_mul _

theorem physicalHrOneToSobolevHilbert_symm_apply (r : ℝ)
    (y : SobolevHilbert r) (n : ℤ) :
    ((physicalHrOneToSobolevHilbert r).symm y : ℤ → ℂ) n =
      (show WeightedHilbert (sobolevModeWeight r) from y) n := by
  change (((1 : ℝ)⁻¹ : ℝ) : ℂ) * _ = _
  simp only [inv_one, Complex.ofReal_one, one_mul]
  rfl

theorem physicalHrOneToSobolevHilbert_norm_le (r : ℝ) (x : PhysicalHr 1 r) :
    ‖physicalHrOneToSobolevHilbert r x‖ ≤ (min 1 ((2 * Real.pi) ^ r))⁻¹ * ‖x‖ := by
  have : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  have hm := (sobolevWeight_ratio_bounds (2 * Real.pi) r).1
  have h := weightedRealComparison_norm_le (physicalHrWeight 1 r) (sobolevModeWeight r)
    (((min 1 ((2 * Real.pi) ^ r))⁻¹) ^ 2) (sq_nonneg _)
    (physicalHrOne_comparisons r).1 x
  rw [Real.sqrt_sq (inv_nonneg.mpr hm.le)] at h
  change ‖(1 : ℝ) • weightedRealComparisonContinuous
    (physicalHrWeight 1 r) (sobolevModeWeight r)
    (((min 1 ((2 * Real.pi) ^ r))⁻¹) ^ 2) (sq_nonneg _)
    (physicalHrOne_comparisons r).1 x‖ ≤ _
  rw [one_smul]
  exact h

theorem physicalHrOneToSobolevHilbert_symm_norm_le (r : ℝ) (y : SobolevHilbert r) :
    ‖(physicalHrOneToSobolevHilbert r).symm y‖ ≤ max 1 ((2 * Real.pi) ^ r) * ‖y‖ := by
  have : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  have hm := (sobolevWeight_ratio_bounds (2 * Real.pi) r).1
  have h := weightedRealComparison_norm_le (sobolevModeWeight r) (physicalHrWeight 1 r)
    ((max 1 ((2 * Real.pi) ^ r)) ^ 2) (sq_nonneg _)
    (physicalHrOne_comparisons r).2 y
  rw [Real.sqrt_sq (hm.trans_le min_le_max).le] at h
  change ‖((1 : ℝ)⁻¹) • weightedRealComparisonContinuous
    (sobolevModeWeight r) (physicalHrWeight 1 r)
    ((max 1 ((2 * Real.pi) ^ r)) ^ 2) (sq_nonneg _)
    (physicalHrOne_comparisons r).2 y‖ ≤ _
  rw [inv_one, one_smul]
  exact h

private def physicalFourierEquiv (L : ℝ) [Fact (0 < L)] :
    LLFPPeriodPhysicalL2 L ≃ₗᵢ[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
  (physicalHaarL2Equiv L).trans (fourierBasis (T := L)).repr

private theorem physicalFourierEquiv_apply (L : ℝ) [Fact (0 < L)]
    (u : LLFPPeriodPhysicalL2 L) (n : ℤ) :
    physicalFourierEquiv L u n = periodFourierCoefficient L u n := by
  change (fourierBasis (T := L)).repr (physicalHaarL2Equiv L u) n = _
  rw [fourierBasis_repr]
  rw [congrFun (fourierCoeff_congr_ae (physicalHaarL2Equiv_coeFn L u)) n,
    fourierCoeff.const_mul]
  rfl

private theorem physicalHr_mem_l2 (L r : ℝ) (hr : 0 ≤ r) (x : PhysicalHr L r) :
    Memℓp (fun n : ℤ => (x : ℤ → ℂ) n) 2 := by
  have hx : Memℓp (weightedCoordinates (physicalHrWeight L r) (x : ℤ → ℂ)) 2 :=
    (show WeightedHilbert (physicalHrWeight L r) from x).property
  apply hx.mono'
  intro n
  change ‖(x : ℤ → ℂ) n‖ ≤ ‖(Real.sqrt (physicalHrWeight L r n) : ℂ) * (x : ℤ → ℂ) n‖
  rw [physicalHrWeight_sqrt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sobolevWeight_pos L r n)]
  have hw : 1 ≤ LLFPQ3009SobolevWeight L r n :=
    Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _))
      (div_nonneg hr (by norm_num))
  exact le_mul_of_one_le_left (norm_nonneg _) hw

/-- Fourier synthesis for the plan's nonnegative Sobolev orders. -/
def physicalHrSynthesis (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r)
    (x : PhysicalHr L r) : LLFPPeriodPhysicalL2 L :=
  (physicalFourierEquiv L).symm ⟨fun n => (x : ℤ → ℂ) n, physicalHr_mem_l2 L r hr x⟩

theorem physicalHrSynthesis_coefficient (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r)
    (x : PhysicalHr L r) (n : ℤ) :
    periodFourierCoefficient L (physicalHrSynthesis L r hr x) n = (x : ℤ → ℂ) n := by
  rw [← physicalFourierEquiv_apply, physicalHrSynthesis, LinearIsometryEquiv.apply_symm_apply]

theorem physicalHrSynthesis_mem_sobolev (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r)
    (x : PhysicalHr L r) : LLFPIsInSobolev L r (physicalHrSynthesis L r hr x) := by
  have hx : Memℓp (weightedCoordinates (physicalHrWeight L r) (x : ℤ → ℂ)) 2 :=
    (show WeightedHilbert (physicalHrWeight L r) from x).property
  change Memℓp (LLFPSobolevSeq L r (physicalHrSynthesis L r hr x)) 2
  have heq : LLFPSobolevSeq L r (physicalHrSynthesis L r hr x) =
      weightedCoordinates (physicalHrWeight L r) (x : ℤ → ℂ) := by
    funext n
    simp only [LLFPSobolevSeq, physicalHrSynthesis_coefficient, weightedCoordinates,
      physicalHrWeight_sqrt]
  rw [heq]
  exact hx

theorem physicalHrOfSobolev_synthesis (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r)
    (x : PhysicalHr L r) :
    physicalHrOfSobolev L r (physicalHrSynthesis L r hr x)
      (physicalHrSynthesis_mem_sobolev L r hr x) = x := by
  apply Subtype.ext
  funext n
  exact physicalHrSynthesis_coefficient L r hr x n

theorem physicalHrOfSobolev_injective (L r : ℝ) [Fact (0 < L)]
    (u v : LLFPPeriodPhysicalL2 L)
    (hu : LLFPIsInSobolev L r u) (hv : LLFPIsInSobolev L r v)
    (h : physicalHrOfSobolev L r u hu = physicalHrOfSobolev L r v hv) : u = v := by
  apply (physicalFourierEquiv L).injective
  apply lp.ext
  funext n
  rw [physicalFourierEquiv_apply, physicalFourierEquiv_apply]
  exact congrArg (fun x : PhysicalHr L r => (x : ℤ → ℂ) n) h

/-- Every nonnegative-order weighted coefficient sequence has a unique L² realization. -/
theorem physicalHr_existsUnique_sobolev (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r)
    (x : PhysicalHr L r) :
    ∃! u : LLFPPeriodPhysicalL2 L, ∃ hu : LLFPIsInSobolev L r u,
      physicalHrOfSobolev L r u hu = x := by
  refine ⟨physicalHrSynthesis L r hr x,
    ⟨physicalHrSynthesis_mem_sobolev L r hr x, physicalHrOfSobolev_synthesis L r hr x⟩, ?_⟩
  rintro u ⟨hu, hx⟩
  exact physicalHrOfSobolev_injective L r u (physicalHrSynthesis L r hr x)
    hu (physicalHrSynthesis_mem_sobolev L r hr x)
    (hx.trans (physicalHrOfSobolev_synthesis L r hr x).symm)

end LiebLiniger.FixedPeriod.Conditional.Nls004
