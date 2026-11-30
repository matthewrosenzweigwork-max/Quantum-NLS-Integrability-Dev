import Mathlib
/-! Parseval, covariance-trace limits and the bounded-convergence passage for
MO-17. The last lemma is an analytic implication from finite-projection bounds;
it is not the full Gaussian theorem and does not discharge those bounds. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- Parseval's identity, stated as a genuine summable real nonnegative series. -/
theorem hilbertBasis_hasSum_sq {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖e.repr x i‖ ^ 2) (‖x‖ ^ 2) := by
  have hs := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (e.repr x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, e.repr.norm_map] using hs

/-- Each finite projected energy is bounded by the full squared norm. -/
theorem hilbertBasis_partial_energy_le {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) (s : Finset ι) (x : H) :
    ∑ i ∈ s, ‖e.repr x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  exact (hilbertBasis_hasSum_sq e x).summable.sum_le_tsum s (fun i hi => sq_nonneg _)
    |>.trans_eq (hilbertBasis_hasSum_sq e x).tsum_eq

/-- Finite energies are integrable before their expectation is used. -/
theorem integrable_hilbertBasis_partial_energy {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    (e : HilbertBasis ι ℂ H) (s : Finset ι)
    (hμ : Integrable (fun x : H => ‖x‖ ^ 2) μ) :
    Integrable (fun x : H => ∑ i ∈ s, ‖e.repr x i‖ ^ 2) μ := by
  apply hμ.mono' (by simp_rw [e.repr_apply_apply]; fun_prop)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i hi => sq_nonneg _))]
    exact hilbertBasis_partial_energy_le e s x

/-- Parseval and dominated convergence identify the limiting covariance trace
with the actual expected squared norm. -/
theorem hilbertBasis_expected_partial_energy_tendsto {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    (e : HilbertBasis ι ℂ H)
    (hμ : Integrable (fun x : H => ‖x‖ ^ 2) μ) :
    Tendsto (fun s : Finset ι => ∫ x : H, ∑ i ∈ s, ‖e.repr x i‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ x : H, ‖x‖ ^ 2 ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x : H => ‖x‖ ^ 2)
  · exact Eventually.of_forall fun s =>
      (integrable_hilbertBasis_partial_energy μ e s hμ).aestronglyMeasurable
  · exact Eventually.of_forall fun s => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i hi => sq_nonneg _))]
      exact hilbertBasis_partial_energy_le e s x
  · exact hμ
  · exact Eventually.of_forall fun x => hilbertBasis_hasSum_sq e x

/-- The analytic infinite-dimensional passage from genuine finite-projection
bounds. Gaussianity and those finite bounds are separate proof obligations. -/
theorem hilbertBasis_laplace_le_of_partial_bounds {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsProbabilityMeasure μ]
    (e : HilbertBasis ι ℂ H)
    (hμ : Integrable (fun x : H => ‖x‖ ^ 2) μ)
    (t : ℝ) (ht : 0 ≤ t)
    (hfinite : ∀ s : Finset ι,
      (∫ x : H, Real.exp (-t * ∑ i ∈ s, ‖e.repr x i‖ ^ 2) ∂μ) ≤
        (1 + t * ∫ x : H, ∑ i ∈ s, ‖e.repr x i‖ ^ 2 ∂μ)⁻¹) :
    (∫ x : H, Real.exp (-t * ‖x‖ ^ 2) ∂μ) ≤
      (1 + t * ∫ x : H, ‖x‖ ^ 2 ∂μ)⁻¹ := by
  have hLap : Tendsto (fun s : Finset ι =>
      ∫ x : H, Real.exp (-t * ∑ i ∈ s, ‖e.repr x i‖ ^ 2) ∂μ)
      atTop (𝓝 (∫ x : H, Real.exp (-t * ‖x‖ ^ 2) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : H => (1 : ℝ))
    · exact Eventually.of_forall fun s => (by
        simp_rw [e.repr_apply_apply]
        fun_prop : Measurable
        (fun x : H => Real.exp (-t * ∑ i ∈ s, ‖e.repr x i‖ ^ 2))).aestronglyMeasurable
    · exact Eventually.of_forall fun s => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr ht) (Finset.sum_nonneg (fun i hi => sq_nonneg _)))
    · exact integrable_const _
    · exact Eventually.of_forall fun x => Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (hilbertBasis_hasSum_sq e x))
  have htrace := hilbertBasis_expected_partial_energy_tendsto μ e hμ
  have hpos : 0 < 1 + t * ∫ x : H, ‖x‖ ^ 2 ∂μ := by
    have hn : 0 ≤ ∫ x : H, ‖x‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    positivity
  exact le_of_tendsto_of_tendsto hLap
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul htrace)).inv₀ hpos.ne')
    (Eventually.of_forall hfinite)

end NlsGge.InfiniteVolume.PositiveEnergy
