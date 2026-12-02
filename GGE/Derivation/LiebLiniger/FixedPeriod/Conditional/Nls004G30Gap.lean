import LiebLiniger.FixedPeriod.Conditional.Nls004G30Inverse

/-! Packet C: literal physical gap integrals and the action-only remainder.
Support only; the a.e. action set is chosen before every phase. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

/-- The frozen action-dilation formula, on all raw real actions. -/
def g30Remainder (L : ℝ) (c : ℕ → ℝ) (E : LLFPNls004Actions) : ℝ :=
  Rcl (1 / L) (fun j => c j / L) (fun m => L * E m)

variable (L : ℝ) [Fact (0 < L)]
variable (D : LLFPNls004UnrealizedObjects L actualPhiEquiv)
variable (hD : D.inverseActionAngle = g30InverseActionAngle L ∧
  ∀ c, D.remainder c = g30Remainder L c)

include hD in
/-- Borel representative of the remainder, with the frozen data binding. -/
theorem g30_remainder_measurable {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    Measurable (D.remainder c) := by
  rw [hD.2 c]
  exact (measurable_Rcl_transport hc L Fact.out).comp (by fun_prop)

include hD in
/-- Nonnegativity holds even on the chosen zero-extension complement. -/
theorem g30_remainder_nonnegative {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    ∀ᵐ E ∂Spectral.fullWeightActionLaw hc L, 0 ≤ D.remainder c E := by
  rw [hD.2 c]
  exact Filter.Eventually.of_forall (fun E => Rcl_nonneg_transport hc L Fact.out _)

/-- Integrability on each compact physical gap precedes the integral identities. -/
theorem g30_gap_integrable {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    ∀ᵐ E ∂Spectral.fullWeightActionLaw hc L, ∀ θ m,
      IntegrableOn (nls004GapIntegrand D c (E, θ) m)
        (nls004ReflectedGap D (E, θ) m) := by
  apply Filter.Eventually.of_forall
  intro E θ m
  change IntegrableOn (nls004GapIntegrand D c (E, θ) m)
    (reflectedGap L (D.inverseActionAngle (E, θ)) m)
  rw [LLFPF0012_reflectedGap_eq_Icc]
  have hv := LLFPCond_aux_F12_height_continuous L (D.inverseActionAngle (E, θ))
  exact (((Spectral.fullWeight_contDiff hc).continuous.sub continuous_const).mul
    (continuous_const.mul (hv.comp (continuous_id.neg.div_const 2)))).continuousOn.integrableOn_Icc

/-- The literal volume integral equals the existing spectral-measure integral. -/
theorem g30_gapDifference_measure (c : ℕ → ℝ)
    (p : LLFPNls004Actions × LLFPNls004Angles) (m : ℤ) :
    nls004GapDifference D c p m =
      ∫ r in reflectedGap L (D.inverseActionAngle p) m,
        (Weights.weight c r - Weights.weight c (2 * Real.pi * (m : ℝ) / L))
        ∂reflectedGapMeasure L (D.inverseActionAngle p) := by
  have hv := LLFPCond_aux_F12_height_continuous L (D.inverseActionAngle p)
  have hd : Measurable (fun r : ℝ => ENNReal.ofReal
      ((L / Real.pi) * rescaledPeriodHeight L (D.inverseActionAngle p) (-r / 2))) := by
    fun_prop
  have hn (r : ℝ) : 0 ≤ (L / Real.pi) *
      rescaledPeriodHeight L (D.inverseActionAngle p) (-r / 2) :=
    mul_nonneg (div_nonneg (le_of_lt (Fact.out : 0 < L)) Real.pi_pos.le)
      (LLFPCond_aux_F12_height_nonneg L (D.inverseActionAngle p) _)
  rw [reflectedGapMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul hd
    (by simp) _ (measurableSet_reflectedGap L (D.inverseActionAngle p) m)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  unfold nls004GapDifference nls004GapIntegrand nls004ReflectedGap reflectedGap
  congr 1
  funext r
  exact mul_comm _ _

include hD in
/-- Physical gap differences use the identical source inverse and phase representatives. -/
theorem g30_gapDifference_classical {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (E : ℤ → ℝ) (hE : E ∈ Spectral.admissibleActionSet c L)
    (θ : ℤ → Circle) (m : ℤ) :
    nls004GapDifference D c (E, θ) m =
      classicalLabelRemainder Phi_actual (actionsOfAdmissible hc L Fact.out E hE)
        (circlePhases (fun n => θ (-n))) m := by
  rw [g30_gapDifference_measure, hD.1, g30_inverse_source]
  rfl

include hD in
/-- Label-by-label bridge at the forced geometric parameters. -/
theorem g30_gapDifference_unit {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (E : ℤ → ℝ) (hE : E ∈ Spectral.admissibleActionSet c L)
    (θ : ℤ → Circle) (m : ℤ) :
    nls004GapDifference D c (E, θ) m =
      reflectedGapDifference (V (1 / L) (fun j => c j / L))
        (inverseActionAngle (fun n => L * E n, fun n => θ (-n))) m := by
  have hadm : Admissible (1 / L) (fun j => c j / L) (fun n => L * E n) :=
    (admissible_iff_geom _ _ _).2 ((admissible_scale hc E).2 hE)
  have heq : (fun n => L * E n / L) = E :=
    funext (fun n => mul_div_cancel_left₀ _ (Fact.out : 0 < L).ne')
  have h := G23_label_transport hc L Fact.out _ hadm (fun n => θ (-n)) m
  simp only [heq] at h
  exact (g30_gapDifference_classical L D hD hc E hE θ m).trans h.symm

include hD in
/-- Absolute summability on one probability-one action set, for every phase. -/
theorem g30_gap_absolute_sum {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    ∀ᵐ E ∂Spectral.fullWeightActionLaw hc L, ∀ θ,
      Summable (fun m => |nls004GapDifference D c (E, θ) m|) := by
  filter_upwards [Spectral.admissibleActionSet_ae hc L] with E hE
  intro θ
  have hadm : Admissible (1 / L) (fun j => c j / L) (fun n => L * E n) :=
    (admissible_iff_geom _ _ _).2 ((admissible_scale hc E).2 hE)
  exact (summable_abs_gap_transport hc L Fact.out _ hadm (fun n => θ (-n))).congr
    (fun m => congrArg abs (g30_gapDifference_unit L D hD hc E hE θ m).symm)

include hD in
/-- Every phase gives the same remainder, preserving the contract quantifier order. -/
theorem g30_remainder_hasSum {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    ∀ᵐ E ∂Spectral.fullWeightActionLaw hc L, ∀ θ,
      HasSum (nls004GapDifference D c (E, θ)) (D.remainder c E) := by
  filter_upwards [Spectral.admissibleActionSet_ae hc L] with E hE
  intro θ
  have hadm : Admissible (1 / L) (fun j => c j / L) (fun n => L * E n) :=
    (admissible_iff_geom _ _ _).2 ((admissible_scale hc E).2 hE)
  rw [hD.2 c]
  exact (hasSum_gap_transport hc L Fact.out _ hadm (fun n => θ (-n))).congr_fun
    (fun m => g30_gapDifference_unit L D hD hc E hE θ m)

end LiebLiniger.FixedPeriod.Conditional.Nls004
