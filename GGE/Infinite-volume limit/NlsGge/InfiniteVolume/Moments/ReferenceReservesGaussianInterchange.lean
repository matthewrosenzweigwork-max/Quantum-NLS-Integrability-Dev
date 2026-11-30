import NlsGge.InfiniteVolume.Moments.ReferenceReservesEntropy
import NlsGge.Signed.EnsembleTransportSpectral

/-! Generic integral steps needed before the signed Gaussian expectation in
proof:FP-12. These lemmas do not supply the physical word/sector bounds or
identify any cutoff-removed normalizer. In particular they are not FP-12. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Absolute expectation summability proves integrability of the full signed
series and pointwise absolute summability almost everywhere before interchange.
The carrier and measure are arbitrary; no physical input is assumed. -/
theorem integrable_series_of_summable_norm_integrals
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : ℕ → X → ℝ)
    (hi : ∀ j, Integrable (F j) μ)
    (hs : Summable (fun j => ∫ x, ‖F j x‖ ∂μ)) :
    (∫⁻ x, ∑' j, ‖F j x‖ₑ ∂μ) < ⊤ ∧
    (∀ᵐ x ∂μ, Summable (fun j => ‖F j x‖)) ∧
    Integrable (fun x => ∑' j, F j x) μ ∧
    HasSum (fun j => ∫ x, F j x ∂μ) (∫ x, ∑' j, F j x ∂μ) := by
  have hterm (j : ℕ) : ∫⁻ x, ‖F j x‖ₑ ∂μ = ENNReal.ofReal (∫ x, ‖F j x‖ ∂μ) := by
    exact (ofReal_integral_norm_eq_lintegral_enorm (hi j)).symm
  have hfin : (∫⁻ x, ∑' j, ‖F j x‖ₑ ∂μ) < ⊤ := by
    rw [lintegral_tsum (fun j => (hi j).1.enorm)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (fun x => norm_nonneg _)) hs]
    exact ENNReal.ofReal_lt_top
  have hpt : ∀ᵐ x ∂μ, Summable (fun j => ‖F j x‖) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum (fun j => (hi j).1.enorm)) hfin.ne] with x hx
    exact tsum_enorm_ne_top_iff_summable_norm.mp hx.ne
  have hm : AEStronglyMeasurable (fun x => ∑' j, F j x) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => ∑ j ∈ Finset.range n, F j x) (fun n => ?_) ?_
    · have h := Finset.aestronglyMeasurable_sum (Finset.range n) (fun j _ => (hi j).1)
      convert h using 1
      funext x
      simp only [Finset.sum_apply]
    · exact hpt.mono (fun x hx => hx.of_norm.hasSum.tendsto_sum_nat)
  have hint : Integrable (fun x => ∑' j, F j x) μ := by
    refine ⟨hm, ?_⟩
    apply lt_of_le_of_lt _ hfin
    exact lintegral_mono (fun x => enorm_tsum_le_tsum_enorm)
  exact ⟨hfin, hpt, hint, hasSum_integral_of_summable_integral_norm hi hs⟩

/-- Uniform bounds on finite absolute expectations produce a finite integral
of the nonnegative extended absolute series. The signed interchange follows
only after that finiteness and actual signed integrability are established. -/
theorem absolute_series_of_partial_integral_bounds
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : ℕ → X → ℝ)
    (hi : ∀ j, Integrable (F j) μ) (B : ℝ)
    (hb : ∀ M : ℕ, (∫ x, ∑ j ∈ Finset.range M, ‖F j x‖ ∂μ) ≤ B) :
    (∫⁻ x, ∑' j, ‖F j x‖ₑ ∂μ) ≤ ENNReal.ofReal B ∧
    (∫⁻ x, ∑' j, ‖F j x‖ₑ ∂μ) < ⊤ ∧
    (∀ᵐ x ∂μ, Summable (fun j => ‖F j x‖)) ∧
    Integrable (fun x => ∑' j, F j x) μ ∧
    HasSum (fun j => ∫ x, F j x ∂μ) (∫ x, ∑' j, F j x ∂μ) := by
  have hb' (M : ℕ) : (∑ j ∈ Finset.range M, ∫ x, ‖F j x‖ ∂μ) ≤ B := by
    rw [← integral_finsetSum _ (fun j _ => (hi j).norm)]
    exact hb M
  have hn (j : ℕ) : 0 ≤ ∫ x, ‖F j x‖ ∂μ := integral_nonneg (fun x => norm_nonneg _)
  have hs := summable_of_sum_range_le hn hb'
  refine ⟨?_, integrable_series_of_summable_norm_integrals μ F hi hs⟩
  rw [lintegral_tsum (fun j => (hi j).1.enorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
  exact ENNReal.ofReal_le_ofReal (Real.tsum_le_of_sum_range_le hn hb')

/-- The nonnegative full charge sum and quadratic sum are controlled before
forming the signed nonlinear remainder. This supplies the absolute remainder
integrability and justified signed interchange missing from the rejected FP-12
packet, as an analytic implication from genuine partial expectation bounds. -/
theorem remainder_interchange_of_absolute_charge_bounds
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (σ : ℕ → ℝ)
    (Q D : ℕ → X → ℝ) (hQ : ∀ j x, 0 ≤ Q j x) (hD : ∀ j x, 0 ≤ D j x)
    (hiQ : ∀ j, Integrable (Q j) μ) (hiD : ∀ j, Integrable (D j) μ)
    (BQ BD : ℝ)
    (hbQ : ∀ M : ℕ, (∫ x, ∑ j ∈ Finset.range M, |σ j| * Q j x ∂μ) ≤ BQ)
    (hbD : ∀ M : ℕ, (∫ x, ∑ j ∈ Finset.range M, |σ j| * D j x ∂μ) ≤ BD) :
    (∫⁻ x, ∑' j, ENNReal.ofReal (|σ j| * Q j x) ∂μ) < ⊤ ∧
    (∫⁻ x, ∑' j, ENNReal.ofReal (|σ j| * D j x) ∂μ) < ⊤ ∧
    Integrable (fun x => ∑' j, |σ j * (Q j x - D j x)|) μ ∧
    Integrable (fun x => ∑' j, σ j * (Q j x - D j x)) μ ∧
    HasSum (fun j => ∫ x, σ j * (Q j x - D j x) ∂μ)
      (∫ x, ∑' j, σ j * (Q j x - D j x) ∂μ) := by
  have hnormQ (j : ℕ) (x : X) : ‖σ j * Q j x‖ = |σ j| * Q j x := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hQ j x)]
  have hnormD (j : ℕ) (x : X) : ‖σ j * D j x‖ = |σ j| * D j x := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hD j x)]
  have hq := absolute_series_of_partial_integral_bounds μ (fun j x => σ j * Q j x)
    (fun j => (hiQ j).const_mul _) BQ (by simpa only [hnormQ] using hbQ)
  have hd := absolute_series_of_partial_integral_bounds μ (fun j x => σ j * D j x)
    (fun j => (hiD j).const_mul _) BD (by simpa only [hnormD] using hbD)
  let F : ℕ → X → ℝ := fun j x => σ j * (Q j x - D j x)
  have hi (j : ℕ) : Integrable (F j) μ := ((hiQ j).sub (hiD j)).const_mul _
  have hb (M : ℕ) : (∫ x, ∑ j ∈ Finset.range M, ‖F j x‖ ∂μ) ≤ BQ + BD := by
    calc (∫ x, ∑ j ∈ Finset.range M, ‖F j x‖ ∂μ) ≤
        ∫ x, ∑ j ∈ Finset.range M, (|σ j| * Q j x + |σ j| * D j x) ∂μ := by
          apply integral_mono (integrable_finsetSum _ (fun j _ => (hi j).norm))
            (integrable_finsetSum _ (fun j _ =>
              ((hiQ j).const_mul _).add ((hiD j).const_mul _)))
          intro x
          apply Finset.sum_le_sum
          intro j _
          dsimp only [F]
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left (abs_sub (Q j x) (D j x)) (abs_nonneg _)).trans_eq
            (by simp only [abs_of_nonneg (hQ j x), abs_of_nonneg (hD j x), mul_add, Pi.add_apply])
      _ = (∫ x, ∑ j ∈ Finset.range M, |σ j| * Q j x ∂μ) +
          (∫ x, ∑ j ∈ Finset.range M, |σ j| * D j x ∂μ) := by
            simp_rw [Finset.sum_add_distrib]
            exact integral_add (integrable_finsetSum _ (fun j _ => (hiQ j).const_mul _))
              (integrable_finsetSum _ (fun j _ => (hiD j).const_mul _))
      _ ≤ BQ + BD := add_le_add (hbQ M) (hbD M)
  have hf := absolute_series_of_partial_integral_bounds μ F hi (BQ + BD) hb
  have hfn := absolute_series_of_partial_integral_bounds μ (fun j x => ‖F j x‖)
    (fun j => (hi j).norm) (BQ + BD) (by simpa only [norm_norm] using hb)
  refine ⟨?_, ?_, ?_, hf.2.2.2.1, hf.2.2.2.2⟩
  · simpa only [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hQ _ _)] using hq.2.1
  · simpa only [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hD _ _)] using hd.2.1
  · simpa only [Real.norm_eq_abs] using hfn.2.2.2.1

/-- Jensen yields an extensive lower bound only after both the full remainder
and its exponential are integrable. C is fixed before the application to L.
This is an analytic implication, not a physical partition realization. -/
theorem extensive_lower_of_integrable_remainder
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (V : X → ℝ) (hV : Integrable V μ)
    (he : Integrable (fun x => Real.exp (-V x)) μ)
    (C L : ℝ) (hb : |∫ x, V x ∂μ| ≤ C * L) :
    Real.exp (-(C * L)) ≤ ∫ x, Real.exp (-V x) ∂μ := by
  have hj := integral_le_log_exp μ (fun x => -V x) hV.neg he
  rw [integral_neg] at hj
  have hneg : -(C * L) ≤ -(∫ x, V x ∂μ) := neg_le_neg (le_abs_self _ |>.trans hb)
  have h := Real.exp_le_exp.mpr (hneg.trans hj)
  rwa [Real.exp_log (integral_exp_pos he)] at h

/-- A common lower bound survives cutoff removal for the SAME normalizers.
The convergence premise must be supplied by a genuine identification theorem. -/
theorem extensive_lower_of_normalizer_limit {C L Z : ℝ} {ZN : ℕ → ℝ}
    (hN : ∀ N, Real.exp (-(C * L)) ≤ ZN N)
    (hlim : Tendsto ZN atTop (𝓝 Z)) : Real.exp (-(C * L)) ≤ Z :=
  ge_of_tendsto hlim (Eventually.of_forall hN)

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
