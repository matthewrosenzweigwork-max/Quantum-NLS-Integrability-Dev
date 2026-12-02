import LiebLiniger.FixedPeriod.Conditional.Nls004G01
import LiebLiniger.FixedPeriod.Spectral.GGEWeights

/-!
# R5: exact exponential action-law scaling

Support only for NLS-004 G27a. The exponential distribution is parametrized by
its rate. Multiplying actions by a positive period divides each rate by that
period. The period law is the existing `Spectral.fullWeightActionLaw`; no new
physical law or coefficient class is introduced here.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory ProbabilityTheory Set NlsGge NlsGge.Weights

/-- Positive scalar multiplication divides the exponential rate. -/
theorem expMeasure_map_mul (L q : ℝ) (hL : 0 < L) (hq : 0 < q) :
    (expMeasure q).map (fun x : ℝ => L * x) = expMeasure (q / L) := by
  let _ : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  let _ : IsProbabilityMeasure (expMeasure (q / L)) :=
    isProbabilityMeasure_expMeasure (div_pos hq hL)
  have hm : Measurable (fun x : ℝ => L * x) := by fun_prop
  apply Measure.eq_of_cdf
  ext x
  have hp : (fun y : ℝ => L * y) ⁻¹' Iic x = Iic (x / L) := by
    ext y
    change L * y ≤ x ↔ y ≤ x / L
    rw [le_div_iff₀ hL, mul_comm y L]
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic, hp,
    ← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq hq,
    cdf_expMeasure_eq (div_pos hq hL)]
  have hx : 0 ≤ x / L ↔ 0 ≤ x := by
    rw [le_div_iff₀ hL, zero_mul]
  simp only [hx, show q * (x / L) = q / L * x by ring]

/-- Coordinatewise positive scaling of the countable product of exponentials. -/
theorem infinitePi_expMeasure_map_mul (q : ℤ → ℝ)
    (hq : ∀ m : ℤ, 0 < q m) (L : ℝ) (hL : 0 < L) :
    (Measure.infinitePi (fun m : ℤ => expMeasure (q m))).map
        (fun E : ℤ → ℝ => fun m : ℤ => L * E m) =
      Measure.infinitePi (fun m : ℤ => expMeasure (q m / L)) := by
  let _ (m : ℤ) : IsProbabilityMeasure (expMeasure (q m)) :=
    isProbabilityMeasure_expMeasure (hq m)
  rw [Measure.infinitePi_map_pi _ (fun _ => by fun_prop)]
  congr 1
  funext m
  exact expMeasure_map_mul L (q m) hL (hq m)

/-- The existing period-scaled coefficients give exactly the geometric rates. -/
theorem periodScaledWeight_eq_rate (L : ℝ) (hL : 0 < L)
    (c : ℕ → ℝ) (m : ℤ) :
    weight (LiebLiniger.FixedPeriod.Classical.periodScaledCoefficients L c)
        (2 * Real.pi * (m : ℝ)) =
      rate (1 / L) (fun j : ℕ => c j / L) m := by
  change weight (LiebLiniger.FixedPeriod.Classical.periodScaledCoefficients L c)
      (2 * Real.pi * (m : ℝ)) =
    weight (fun j : ℕ => c j / L) ((1 / L) * (2 * Real.pi * (m : ℝ)))
  rw [← weight_geom_eq_dilated (1 / L) (fun j : ℕ => c j / L)
    (2 * Real.pi * (m : ℝ))]
  congr 1
  funext j
  simpa only [geom, one_div] using periodScaledCoefficients_eq L hL c j

/-- Dividing the literal period-L rate by L yields the geometric unit rate.
The coefficient bounds ensure convergence of the complete weight series. -/
theorem periodActionRate_scaling (L : ℝ) (hL : 0 < L)
    {c : ℕ → ℝ} (hc : CoefficientBounds c) (m : ℤ) :
    weight c (2 * Real.pi * (m : ℝ) / L) / L =
      rate (1 / L) (fun j : ℕ => c j / L) m := by
  rw [← LiebLiniger.FixedPeriod.Classical.periodScaledWeight_eq L hL.ne' hc]
  exact periodScaledWeight_eq_rate L hL c m

/-- The existing physical action law scales to the product with geometric rates. -/
theorem fullWeightActionLaw_map_mul (L : ℝ) (hL : 0 < L)
    {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    (LiebLiniger.FixedPeriod.Spectral.fullWeightActionLaw hc L).map
        (fun E : ℤ → ℝ => fun m : ℤ => L * E m) =
      Measure.infinitePi
        (fun m : ℤ => expMeasure (rate (1 / L) (fun j : ℕ => c j / L) m)) := by
  unfold LiebLiniger.FixedPeriod.Spectral.fullWeightActionLaw
  rw [infinitePi_expMeasure_map_mul _
    (fun m => weight_pos hc.lower hc.upper c hc.lower_pos hc.lower_le hc.le_upper
      (2 * Real.pi * (m : ℝ) / L)) L hL]
  congr 1
  funext m
  rw [periodActionRate_scaling L hL hc m]

end LiebLiniger.FixedPeriod.Conditional.Nls004
