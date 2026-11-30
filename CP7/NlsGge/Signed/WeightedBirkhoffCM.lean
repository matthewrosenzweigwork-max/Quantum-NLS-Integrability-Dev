import NlsGge.Sobolev.RectangularBasisChange
import NlsGge.Sobolev.CMBasisSeries

/-!
# IN-WEIGHTED-BIRKHOFF: basis-independent Hilbert–Schmidt summability for a diagonal comparison

For positive weights `w`, `v` with `v n ≤ C w n`, the identity comparison
`J : WeightedRealHilbert w →L[ℝ] WeightedRealHilbert v` satisfies
`‖J (b₀ (n,j))‖² = v n / w n` on the standard real basis, and, if `∑ v n / w n < ∞`, the squares
`‖J (b i)‖²` are summable for EVERY real Hilbert basis `b` of the domain (any index type).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace NlsGge.Pilot

theorem comparison_basis_norm_sq (w v : ℤ → ℝ) [Fact (∀ n : ℤ, 0 < w n)]
    [Fact (∀ n : ℤ, 0 < v n)] (C : ℝ) (hC : 0 ≤ C) (hcmp : ∀ n : ℤ, v n ≤ C * w n)
    (p : ℤ × Fin 2) :
    ‖weightedRealComparisonContinuous w v C hC hcmp (weightedRealHilbertBasis w p)‖ ^ 2 =
      v p.1 / w p.1 := by
  have hnorm := weightedHilbert_norm_sq v
    (show WeightedHilbert v from
      weightedRealComparisonContinuous w v C hC hcmp (weightedRealHilbertBasis w p))
  change ‖(show WeightedHilbert v from
      weightedRealComparisonContinuous w v C hC hcmp (weightedRealHilbertBasis w p))‖ ^ 2 = _
  rw [hnorm]
  have hcoord : ∀ n : ℤ,
      (show WeightedHilbert v from
        weightedRealComparisonContinuous w v C hC hcmp (weightedRealHilbertBasis w p)) n =
      (if n = p.1 then Complex.orthonormalBasisOneI p.2 else 0) / (Real.sqrt (w n) : ℂ) := by
    intro n
    rw [weightedRealComparison_apply, weightedRealHilbertBasis_apply, weightedRealBasisVector_apply]
  rw [tsum_eq_single p.1]
  · rw [hcoord]
    simp only [ite_true]
    have he : ‖(Complex.orthonormalBasisOneI p.2 : ℂ)‖ = 1 :=
      Complex.orthonormalBasisOneI.orthonormal.norm_eq_one p.2
    have hw : 0 < w p.1 := Fact.out (p := ∀ n : ℤ, 0 < w n) p.1
    have hsqrt : 0 < Real.sqrt (w p.1) := Real.sqrt_pos.2 hw
    have hn : ‖(Complex.orthonormalBasisOneI p.2 : ℂ) / (Real.sqrt (w p.1) : ℂ)‖ ^ 2 = 1 / w p.1 := by
      rw [norm_div, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt, div_pow, one_pow,
        Real.sq_sqrt hw.le]
    rw [hn]; ring
  · intro n hn
    rw [hcoord]; simp [hn]

theorem comparison_hilbertSchmidt_summable (w v : ℤ → ℝ) [Fact (∀ n : ℤ, 0 < w n)]
    [Fact (∀ n : ℤ, 0 < v n)] (C : ℝ) (hC : 0 ≤ C) (hcmp : ∀ n : ℤ, v n ≤ C * w n)
    (hsum : Summable fun n : ℤ => v n / w n) {ι : Type*}
    (b : HilbertBasis ι ℝ (WeightedRealHilbert w)) :
    Summable fun i : ι =>
      ‖weightedRealComparisonContinuous w v C hC hcmp (b i)‖ ^ 2 := by
  set T := weightedRealComparisonContinuous w v C hC hcmp with hT
  let f : ℤ × Fin 2 → ℝ := fun p => ‖T (weightedRealHilbertBasis w p)‖ ^ 2
  have hf : ∀ p, f p = v p.1 / w p.1 := fun p => comparison_basis_norm_sq w v C hC hcmp p
  have hfs : Summable f := by
    have hnonneg : 0 ≤ f := fun p => sq_nonneg _
    refine (summable_prod_of_nonneg hnonneg).2 ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    have : (fun n : ℤ => ∑' j : Fin 2, f (n, j)) = fun n => 2 * (v n / w n) := by
      funext n
      rw [tsum_fintype, Fin.sum_univ_two, hf, hf]; ring
    rw [this]
    exact hsum.mul_left 2
  exact (hasSum_norm_sq_apply_of_real_hilbertBasis (T := T) (weightedRealHilbertBasis w) b hfs).summable

end NlsGge.Pilot
