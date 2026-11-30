import NlsGge.InfiniteVolume.Fields.LogGaussianSupportCompact
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportWeights

/-! Compactness of the literal logarithmic coefficient inclusion, at physical frequencies. -/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace NlsGge.Thermodynamic
open NlsGge.InfiniteVolume NlsGge.Pilot LogWeightComparison

/-- The logarithmic inclusion fixes every coefficient and is compact. This
holds for any positive precision and even without the probabilistic restriction
`1 < q₀`. All integer modes, including zero, belong to the same carrier. -/
theorem logWeightedCircle_compact_inclusion (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
    {T : ℝ} (hT : 0 < T) {q₀ q : ℝ} (hq : q₀ < q) :
    ∃ A : LogWeightedCircle S hS q₀ T →L[ℂ] LogWeightedCircle S hS q T,
      (∀ (c : LogWeightedCircle S hS q₀ T) (n : ℤ),
        (A c : ℤ → ℂ) n = (c : ℤ → ℂ) n) ∧ IsCompactOperator A := by
  let w : ℤ → ℝ := fun n => (logSobolevWeight S hS q₀).toFun (freq T n)
  let v : ℤ → ℝ := fun n => (logSobolevWeight S hS q).toFun (freq T n)
  have hcmp (n : ℤ) : v n ≤ 1 * w n := by
    simpa only [one_mul] using weight_le S hS hq.le (freq T n)
  let s : ℕ → Finset ℤ := fun N => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let R : ℕ → ℝ := fun N => (2 * Real.pi / T) * (N : ℝ)
  let δ : ℕ → ℝ := fun N => Real.sqrt (logWeightL (R N) ^ (-(q - q₀)))
  have ha : 0 < 2 * Real.pi / T := div_pos (mul_pos (by norm_num) Real.pi_pos) hT
  have hR (N : ℕ) : 0 ≤ R N := mul_nonneg ha.le (Nat.cast_nonneg N)
  have hlimR : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have hlimδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp ((tailFactor_tendsto_zero hq).comp hlimR)
  have htail (N : ℕ) (n : ℤ) (hn : n ∉ s N) : v n ≤ δ N ^ 2 * w n := by
    have hnabs : (N : ℤ) < |n| := by
      apply lt_of_not_ge
      intro h
      exact hn (Finset.mem_Icc.mpr (abs_le.mp h))
    have hnreal : (N : ℝ) ≤ |(n : ℝ)| := by
      exact_mod_cast hnabs.le
    have hfreq : |freq T n| = (2 * Real.pi / T) * |(n : ℝ)| := by
      have he : freq T n = (2 * Real.pi / T) * (n : ℝ) := by
        dsimp only [freq]
        ring
      rw [he, abs_mul, abs_of_pos ha]
    have hr : R N ≤ |freq T n| := by
      rw [hfreq]
      exact mul_le_mul_of_nonneg_left hnreal ha.le
    dsimp only [δ]
    rw [Real.sq_sqrt (Real.rpow_nonneg (logWeightL_pos _).le _)]
    exact weight_tail_le S hS hq.le (hR N) hr
  refine ⟨weightedComparisonContinuous w v 1 (by norm_num) hcmp, ?_, ?_⟩
  · intro c n
    rfl
  · exact WeightedCompact.comparison_isCompact w v 1 (by norm_num) hcmp s δ
      (fun _ => Real.sqrt_nonneg _) hlimδ htail

end NlsGge.Thermodynamic
