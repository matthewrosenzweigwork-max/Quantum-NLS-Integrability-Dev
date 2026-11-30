import NlsGge.Signed.PhysicalPeriodDefinitions
import NlsGge.Signed.SymbolEstimates
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Exact coefficient, reference-symbol and real-volume factors for positive
physical period. These are supporting clauses of IN-PHYSICAL-PERIOD; no
canonical-partition finiteness is asserted here. -/
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe

theorem scaledCoefficients_term (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ)
    (r : ℝ) (j : ℕ) :
    scaledCoefficients L c j * r ^ (2 * j) =
      L⁻¹ * (c j * (r / L) ^ (2 * j)) := by
  unfold scaledCoefficients
  rw [pow_succ, div_pow]
  field_simp

/-- Summability is established before evaluating either full symbol. -/
theorem evenSeries_scaledCoefficients (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ)
    (r : ℝ) (hs : Summable (fun j => c j * (r / L) ^ (2 * j))) :
    Summable (fun j => scaledCoefficients L c j * r ^ (2 * j)) ∧
    evenSeries (scaledCoefficients L c) r = L⁻¹ * evenSeries c (r / L) := by
  unfold evenSeries
  simp_rw [scaledCoefficients_term L hL]
  exact ⟨hs.mul_left _, hs.tsum_mul_left _⟩

theorem factorialWeight_div_period (L : ℝ) (_hL : 0 < L) (p b : ℝ) (j : ℕ) :
    factorialWeight p (b / L) j = factorialWeight p b j / L ^ (2 * j) := by
  unfold factorialWeight
  rw [div_pow]
  ring

theorem scaledCoefficients_bound (L : ℝ) (hL : 0 < L) (p b B : ℝ)
    (c : ℕ → ℝ) (hc : ∀ j, |c j| ≤ B * factorialWeight p b j) (j : ℕ) :
    |scaledCoefficients L c j| ≤ (B / L) * factorialWeight p (b / L) j := by
  rw [scaledCoefficients, abs_div, abs_of_pos (pow_pos hL _),
    factorialWeight_div_period L hL]
  calc
    |c j| / L ^ (2 * j + 1) ≤ (B * factorialWeight p b j) / L ^ (2 * j + 1) :=
      div_le_div_of_nonneg_right (hc j) (pow_nonneg hL.le _)
    _ = (B / L) * (factorialWeight p b j / L ^ (2 * j)) := by
      rw [pow_succ]
      ring

theorem factorialSymbol_div_period (L : ℝ) (hL : 0 < L) {p : ℝ}
    (_hp : 0 < p) (b r : ℝ) :
    factorialSymbol p (b / L) r = factorialSymbol p b (r / L) := by
  unfold factorialSymbol evenSeries
  apply tsum_congr
  intro j
  rw [factorialWeight_div_period L hL, div_pow]
  ring

/-- The derivative factor is L^(-3), from amplitude L^(-1) and two derivatives. -/
theorem iteratedDeriv_two_scaled_symbol (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ)
    (hc : ContDiff ℝ ∞ (evenSeries c))
    (hs : ∀ r : ℝ, Summable (fun j => c j * r ^ (2 * j))) (r : ℝ) :
    iteratedDeriv 2 (evenSeries (scaledCoefficients L c)) r =
      (L⁻¹ * L⁻¹ ^ 2) * iteratedDeriv 2 (evenSeries c) (r / L) := by
  have he : evenSeries (scaledCoefficients L c) =
      fun x => L⁻¹ * evenSeries c (L⁻¹ * x) := by
    funext x
    rw [(evenSeries_scaledCoefficients L hL c x (hs _)).2]
    rw [div_eq_inv_mul]
  rw [he, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (hc.of_le (by norm_num))]
  rw [← div_eq_inv_mul]
  ring

/-- All constants of the source convex-reference predicate are transported. -/
theorem convexReference_physical_period (L : ℝ) (hL : 0 < L)
    (p b : ℝ) (hp : 2 < p) (_hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η) :
    (∀ r : ℝ, evenSeries (scaledCoefficients L σ) r = L⁻¹ * evenSeries σ (r / L)) ∧
    IsConvexReferenceWith p (b / L) (scaledCoefficients L σ) (B / L) (η / L) ∧
    (∀ n : ℤ, L * evenSeries (scaledCoefficients L σ) (physicalFrequency 1 n) =
      evenSeries σ (physicalFrequency L n)) := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hs := evenSeries_summable_of_bound hp0 hσ.2.2.1
  have hσc : ContDiff ℝ ∞ (evenSeries σ) := by
    apply contDiff_evenSeries
    intro r
    exact evenSeries_summable_of_bound hp0
      (β := fun j => |σ j|) (by simpa only [abs_abs] using hσ.2.2.1) |r|
  have hFc : ContDiff ℝ ∞ (factorialSymbol p b) := by
    apply contDiff_evenSeries
    intro r
    simpa only [abs_of_nonneg (factorialWeight_nonneg p b _)] using
      factorialSymbol_summable hp0 b |r|
  have heF : factorialSymbol p (b / L) = fun r => factorialSymbol p b (L⁻¹ * r) := by
    funext r
    rw [factorialSymbol_div_period L hL hp0, div_eq_inv_mul]
  refine ⟨fun r => (evenSeries_scaledCoefficients L hL σ r (hs _)).2, ?_, ?_⟩
  · refine ⟨div_pos hσ.1 hL, div_pos hσ.2.1 hL,
      scaledCoefficients_bound L hL p b B σ hσ.2.2.1, ?_, ?_⟩
    · rw [(evenSeries_scaledCoefficients L hL σ 0 (hs _)).2, zero_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hσ.2.2.2.1 (inv_nonneg.mpr hL.le)
    · intro r
      rw [iteratedDeriv_two_scaled_symbol L hL σ hσc hs,
        heF, iteratedDeriv_comp_const_mul (hFc.of_le (by norm_num))]
      have hh := mul_le_mul_of_nonneg_left (hσ.2.2.2.2 (r / L))
        (show 0 ≤ L⁻¹ * L⁻¹ ^ 2 by positivity)
      dsimp only at hh ⊢
      rw [← div_eq_inv_mul] at *
      convert hh using 1 <;> ring_nf
  · intro n
    rw [(evenSeries_scaledCoefficients L hL σ _ (hs _)).2, mul_inv_cancel_left₀ hL.ne']
    congr 1
    unfold physicalFrequency
    rw [div_one]

/-- Ordinary real volume on the complex plane: two real dimensions per mode. -/
theorem physical_plane_volume (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (volume : Measure (Plane N)).map (fun z => (Real.sqrt L) • z) =
      (ENNReal.ofReal (L ^ (2 * N + 1)))⁻¹ • volume := by
  rw [Measure.map_addHaar_smul volume (Real.sqrt_pos.mpr hL).ne']
  have hd : Module.finrank ℝ (Plane N) = (2 * N + 1) * 2 := by
    simp [Plane, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  rw [hd, mul_comm (2 * N + 1) 2, pow_mul, Real.sq_sqrt hL.le,
    abs_of_pos (inv_pos.mpr (pow_pos hL _)), ENNReal.ofReal_inv_of_pos (pow_pos hL _)]

/-- Action variables are real, with one real dimension per mode. -/
theorem physical_action_volume (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (volume : Measure (Fin (2 * N + 1) → ℝ)).map (fun I => L • I) =
      (ENNReal.ofReal (L ^ (2 * N + 1)))⁻¹ • volume := by
  rw [Measure.map_addHaar_smul volume hL.ne']
  simp only [Module.finrank_pi, Fintype.card_fin]
  rw [abs_of_pos (inv_pos.mpr (pow_pos hL _)), ENNReal.ofReal_inv_of_pos (pow_pos hL _)]

end NlsGge.Signed.Periodic
