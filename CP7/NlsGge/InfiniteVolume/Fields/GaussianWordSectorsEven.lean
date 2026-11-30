import NlsGge.InfiniteVolume.Fields.GaussianWordSectorsDegree

/-!
# DEF-GAUSSIAN-WORD-SECTORS, step (b): negation invariance and evenness

The countable proper-complex Gaussian law is invariant under `z ↦ -z`: this is the
`infinitePi` push-forward of the coordinatewise map `ζ ↦ -ζ` (`Measure.infinitePi_map_pi`)
combined with the one-coordinate symmetry `complexGaussian a = (gaussianReal 0 v ⊗ gaussianReal 0 v)`
pushed forward by `(x,y) ↦ x + iy` (`gaussianReal_map_neg`).  Since the Fourier field is
odd in the coordinates, `ε ↦ 𝔼 Q_{2n,L}(ε U_{L,N})` is even.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace NlsGge.Measure

theorem countableComplexGaussian_map_neg (q : ℤ → ℝ) :
    (countableComplexGaussian q).map (fun z : ℤ → ℂ => fun n => -z n) =
      countableComplexGaussian q := by
  unfold countableComplexGaussian
  have h := Measure.infinitePi_map_pi (μ := fun n : ℤ => complexGaussian (q n))
    (f := fun _ => fun z : ℂ => -z) (fun _ => measurable_neg)
  rw [h]
  congr 1
  funext n
  exact complexGaussian_map_neg (q n)

/-- The countable Gaussian law is invariant under negation, so every integral is symmetric. -/
theorem integral_countableComplexGaussian_neg (q : ℤ → ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (ℤ → ℂ) → E) :
    ∫ z, f (fun n => -z n) ∂(countableComplexGaussian q) = ∫ z, f z ∂(countableComplexGaussian q) := by
  have hmp : MeasurePreserving (fun z : ℤ → ℂ => fun n => -z n) (countableComplexGaussian q)
      (countableComplexGaussian q) :=
    ⟨by fun_prop, countableComplexGaussian_map_neg q⟩
  exact hmp.integral_comp' (f := MeasurableEquiv.neg (ℤ → ℂ)) f

end NlsGge.Measure

namespace NlsGge.Signed.Periodic

open NlsGge.Hierarchy.Positive

theorem fourierPartial_neg_coords (L : ℝ) (N : ℕ) (z : ℤ → ℂ) :
    fourierPartial L N (fun n => -z n) = fun x => -(fourierPartial L N z x) := by
  funext x
  unfold fourierPartial
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- Evenness of the expected charge, at the integrand level: `ε ↦ ∫ Q_{2n,L}(ε U_{L,N})` is
invariant under `ε ↦ -ε` for the countable Gaussian law. -/
theorem integral_periodCharge_neg (q : ℤ → ℝ) (n : ℕ) (L : ℝ) (N : ℕ) (ε : ℝ) :
    ∫ z : ℤ → ℂ, periodCharge n L (fun x => ((-ε : ℝ) : ℂ) * fourierPartial L N z x)
        ∂(NlsGge.Measure.countableComplexGaussian q) =
      ∫ z : ℤ → ℂ, periodCharge n L (fun x => (ε : ℂ) * fourierPartial L N z x)
        ∂(NlsGge.Measure.countableComplexGaussian q) := by
  rw [← NlsGge.Measure.integral_countableComplexGaussian_neg q
    (fun z : ℤ → ℂ => periodCharge n L (fun x => (ε : ℂ) * fourierPartial L N z x))]
  congr 1
  funext z
  simp only [fourierPartial_neg_coords]
  congr 1
  funext x
  push_cast
  ring

/-- A real polynomial that is even as a function has vanishing odd coefficients. -/
theorem coeff_odd_eq_zero_of_eval_neg (P : Polynomial ℝ)
    (heven : ∀ ε : ℝ, P.eval (-ε) = P.eval ε) (k : ℕ) :
    P.coeff (2 * k + 1) = 0 := by
  set N := P.natDegree + 1 with hN
  have hPN : P.natDegree < N := by omega
  set R : Polynomial ℝ := ∑ j ∈ Finset.range N,
    Polynomial.C (P.coeff j - (-1) ^ j * P.coeff j) * Polynomial.X ^ j with hRdef
  have hR : ∀ x : ℝ, R.eval x = 0 := by
    intro x
    have h1 := Polynomial.eval_eq_sum_range' hPN x
    have h2 := Polynomial.eval_eq_sum_range' hPN (-x)
    have h3 := heven x
    rw [hRdef, Polynomial.eval_finsetSum]
    have hsplit : ∑ j ∈ Finset.range N,
        (Polynomial.C (P.coeff j - (-1) ^ j * P.coeff j) * Polynomial.X ^ j).eval x
        = ∑ j ∈ Finset.range N, P.coeff j * x ^ j - ∑ j ∈ Finset.range N, P.coeff j * (-x) ^ j := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [neg_pow]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [hsplit, ← h1, ← h2, h3, sub_self]
  have hRz : R = 0 := Polynomial.funext fun x => by rw [hR x, Polynomial.eval_zero]
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff (2 * k + 1)) hRz
  simp only [hRdef, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  by_cases hk : 2 * k + 1 < N
  · rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hk)] at hc
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hodd] at hc
    linarith
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end NlsGge.Signed.Periodic
