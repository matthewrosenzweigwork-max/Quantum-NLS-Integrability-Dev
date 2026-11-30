import NlsGge.Sobolev.WeightedProjection
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Generic compactness of weighted coefficient inclusions

Finite Fourier projections approximate the coefficient identity in operator norm
whenever the target/source weight ratio vanishes uniformly outside finite sets.
This helper does not assert any Gaussian support or logarithmic-space theorem.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace NlsGge.Thermodynamic.WeightedCompact
open NlsGge.Pilot

variable (w v : ℤ → ℝ) [hw : Fact (∀ n, 0 < w n)] [hv : Fact (∀ n, 0 < v n)]

/-- Finite Fourier truncation has finite-dimensional range on the actual
weighted coefficient carrier. -/
theorem finiteDimensional_projection_range (s : Finset ℤ) :
    FiniteDimensional ℂ (LinearMap.range (weightedProjectionContinuous v s).toLinearMap) := by
  classical
  let g : WeightedHilbert v →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun x n => (x : ℤ → ℂ) n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Module.Finite.of_injective
    (g.domRestrict (LinearMap.range (weightedProjectionContinuous v s).toLinearMap))
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  funext n
  by_cases hn : n ∈ s
  · exact congrFun hxy ⟨n, hn⟩
  · obtain ⟨x', hx'⟩ := x.property
    obtain ⟨y', hy'⟩ := y.property
    have hx0 : (x.val : ℤ → ℂ) n = 0 := by
      rw [← hx']
      exact (weightedProjection_apply v s x' n).trans (ite_eq_right hn)
    have hy0 : (y.val : ℤ → ℂ) n = 0 := by
      rw [← hy']
      exact (weightedProjection_apply v s y' n).trans (ite_eq_right hn)
    exact hx0.trans hy0.symm

/-- Finite Fourier truncation is a compact operator. -/
theorem projection_isCompact (s : Finset ℤ) :
    IsCompactOperator (weightedProjectionContinuous v s) := by
  let P := weightedProjectionContinuous v s
  let : FiniteDimensional ℂ (LinearMap.range P.toLinearMap) :=
    finiteDimensional_projection_range v s
  have h : IsCompactOperator (LinearMap.range P.toLinearMap).subtypeL :=
    isCompactOperator_of_locallyCompactSpace_rng _
  exact h.comp_clm P.rangeRestrict

/-- A pointwise squared weight-tail bound yields the corresponding operator-norm
tail bound, using convergent weighted norm sums on both carriers. -/
theorem comparison_tail_norm_le (C : ℝ) (hC : 0 ≤ C)
    (hcmp : ∀ n, v n ≤ C * w n) (s : Finset ℤ) (δ : ℝ) (hδ : 0 ≤ δ)
    (htail : ∀ n, n ∉ s → v n ≤ δ ^ 2 * w n) :
    ‖weightedComparisonContinuous w v C hC hcmp -
      (weightedProjectionContinuous v s).comp (weightedComparisonContinuous w v C hC hcmp)‖
      ≤ δ := by
  let A := weightedComparisonContinuous w v C hC hcmp
  let P := weightedProjectionContinuous v s
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro x
  let y := (A - P.comp A) x
  have hy (n : ℤ) : (y : ℤ → ℂ) n =
      (x : ℤ → ℂ) n - if n ∈ s then (x : ℤ → ℂ) n else 0 := by
    change (x : ℤ → ℂ) n - (weightedProjection v s (A x) : ℤ → ℂ) n = _
    rw [weightedProjection_apply]
    rfl
  have hsum : ‖y‖ ^ 2 ≤ δ ^ 2 * ‖x‖ ^ 2 := by
    rw [weightedHilbert_norm_sq v, weightedHilbert_norm_sq w,
      ← (weightedHilbert_hasSum w x).summable.tsum_mul_left]
    apply Summable.tsum_le_tsum _ (weightedHilbert_hasSum v y).summable
      ((weightedHilbert_hasSum w x).summable.mul_left (δ ^ 2))
    intro n
    rw [hy]
    by_cases hn : n ∈ s
    · simp only [ite_eq_left hn, sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (hw.out n).le (sq_nonneg _))
    · rw [ite_eq_right hn, sub_zero]
      calc
        v n * ‖(x : ℤ → ℂ) n‖ ^ 2 ≤
            (δ ^ 2 * w n) * ‖(x : ℤ → ℂ) n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (htail n hn) (sq_nonneg _)
        _ = δ ^ 2 * (w n * ‖(x : ℤ → ℂ) n‖ ^ 2) := by ring
  have hsq : ‖y‖ ^ 2 ≤ (δ * ‖x‖) ^ 2 := by
    rw [mul_pow]
    exact hsum
  exact (sq_le_sq₀ (norm_nonneg y) (mul_nonneg hδ (norm_nonneg x))).mp hsq

/-- Uniformly vanishing weight tails make the actual coefficient identity
compact, by finite-rank approximation in operator norm. -/
theorem comparison_isCompact (C : ℝ) (hC : 0 ≤ C)
    (hcmp : ∀ n, v n ≤ C * w n) (s : ℕ → Finset ℤ) (δ : ℕ → ℝ)
    (hδ : ∀ N, 0 ≤ δ N) (hlim : Tendsto δ atTop (𝓝 0))
    (htail : ∀ N n, n ∉ s N → v n ≤ δ N ^ 2 * w n) :
    IsCompactOperator (weightedComparisonContinuous w v C hC hcmp) := by
  let A := weightedComparisonContinuous w v C hC hcmp
  have hconv : Tendsto (fun N => (weightedProjectionContinuous v (s N)).comp A)
      atTop (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
    intro N
    simpa only [norm_sub_rev] using
      comparison_tail_norm_le w v C hC hcmp (s N) (δ N) (hδ N) (htail N)
  exact isCompactOperator_of_tendsto hconv
    (Eventually.of_forall fun N => (projection_isCompact v (s N)).comp_clm A)

end NlsGge.Thermodynamic.WeightedCompact
