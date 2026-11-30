import NlsGge.Probability.TotalVariationDefinitions

/-! The infimum construction of the common modulus in SP-08. -/
open MeasureTheory Filter Set
open scoped Topology
open NlsGge.Probability

noncomputable section
namespace NlsGge.Specification

/-- Optimizing the truncation bound gives a common mutual AC modulus. This is a
numerical integration helper; the Gaussian event estimates are proved separately. -/
theorem exists_uniformMutualAC_of_sqrt_bounds
    {ι : Type*} {B : ι → Type*} [∀ i, MeasurableSpace (B i)]
    (P Q : ∀ i, Measure (B i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)]
    (τ C : ℝ → ℝ) (hτ : ∀ M, 0 ≤ τ M) (hC : ∀ M, 0 ≤ C M)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ τ M < ε)
    (K : ℝ) (hK : 0 ≤ K)
    (hforward : ∀ M : ℝ, 0 ≤ M → ∀ i D, MeasurableSet D →
      (P i).real D ≤ τ M + C M * Real.sqrt ((Q i).real D))
    (hreverse : ∀ i D, MeasurableSet D →
      (Q i).real D ≤ K * Real.sqrt ((P i).real D)) :
    ∃ ω : ℝ → ℝ, UniformMutualAC P Q ω := by
  let A := {M : ℝ // 0 ≤ M}
  have : Nonempty A := ⟨⟨0, le_rfl⟩⟩
  let f : ℝ → ℝ := fun t => ⨅ M : A, τ M + C M * Real.sqrt t
  have hbd (t : ℝ) : BddBelow (Set.range (fun M : A => τ M + C M * Real.sqrt t)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact add_nonneg (hτ _) (mul_nonneg (hC _) (Real.sqrt_nonneg _))
  have hf0 (t : ℝ) : 0 ≤ f t :=
    le_ciInf fun M => add_nonneg (hτ _) (mul_nonneg (hC _) (Real.sqrt_nonneg _))
  have hfle (M : A) (t : ℝ) : f t ≤ τ M + C M * Real.sqrt t := ciInf_le (hbd t) M
  have hfmono : Monotone f := by
    intro t u htu
    apply le_ciInf
    intro M
    exact (hfle M t).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htu) (hC _)))
  have hfzero : f 0 = 0 := by
    apply le_antisymm _ (hf0 0)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨M, hM, hsmall⟩ := htight ε hε
    have hle : f 0 ≤ τ M := by simpa only [Real.sqrt_zero, mul_zero, add_zero] using hfle ⟨M, hM⟩ 0
    simpa only [zero_add] using hle.trans hsmall.le
  have hftendsto : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun t => ha.trans_le (hf0 t)
    · intro ε hε
      obtain ⟨M, hM, hsmall⟩ := htight ε hε
      have ht : Tendsto (fun t : ℝ => τ M + C M * Real.sqrt t)
          (𝓝[>] 0) (𝓝 (τ M)) := by
        simpa only [Real.sqrt_zero, mul_zero, add_zero] using
          ((tendsto_const_nhds.add (tendsto_const_nhds.mul
            Real.continuous_sqrt.continuousAt.tendsto)).mono_left inf_le_left :
              Tendsto (fun t : ℝ => τ M + C M * Real.sqrt t) (𝓝[>] 0)
                (𝓝 (τ M + C M * Real.sqrt 0)))
      filter_upwards [ht.eventually (gt_mem_nhds hsmall)] with t ht
      exact (hfle ⟨M, hM⟩ t).trans_lt ht
  let ω : ℝ → ℝ := fun t => min 1 (max (f t) (K * Real.sqrt t))
  refine ⟨ω, ⟨?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro t _ u _ htu
      exact min_le_min le_rfl (max_le_max (hfmono htu)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htu) hK))
    · intro t _
      exact ⟨le_min zero_le_one ((hf0 t).trans (le_max_left _ _)), min_le_left _ _⟩
    · simp only [ω, hfzero, Real.sqrt_zero, mul_zero, max_self, min_eq_right zero_le_one]
    · have hs : Tendsto (fun t : ℝ => K * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
        have hs0 : Tendsto (fun t : ℝ => K * Real.sqrt t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa only [Real.sqrt_zero, mul_zero] using
            ((tendsto_const_nhds (x := K)).mul (Real.continuous_sqrt.tendsto (0 : ℝ)))
        exact hs0.mono_left nhdsWithin_le_nhds
      simpa only [ω, max_self, min_eq_right zero_le_one] using
        (tendsto_const_nhds (x := (1 : ℝ))).min (hftendsto.max hs)
  · intro i D hD
    constructor
    · apply le_min measureReal_le_one
      apply le_trans _ (le_max_left _ _)
      exact le_ciInf fun M => hforward M M.property i D hD
    · exact le_min measureReal_le_one ((hreverse i D hD).trans (le_max_right _ _))

end NlsGge.Specification
