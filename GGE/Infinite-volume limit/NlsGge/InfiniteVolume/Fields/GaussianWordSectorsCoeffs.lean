import NlsGge.InfiniteVolume.Fields.GaussianWordSectorsEven

/-!
# DEF-GAUSSIAN-WORD-SECTORS, step (c) bridge: coefficient functions and their integrability

The monomial representation `ρ_{2n}(εV) = ∑_d R_d ε^{|d|} M_d` (IN-POSITIVE-DENSITIES (1)) and the
polynomial representation of step (a) are two polynomials in `ε` that agree for every real `ε`;
hence their coefficients agree.  This gives integrable coefficient functions `coeffFun` and the
finite expansion `L⁻¹𝔼Q_{2n,L}(εU_{L,N}) = ∑_{j<2n+3} A_j ε^j`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff ComplexConjugate ENNReal

noncomputable section

namespace NlsGge.Signed.Periodic

open NlsGge.Hierarchy.Positive

/-- Monomial form of `ρ_{2n}(εV)(x)` for real `ε` and `V = fourierPartial L N z`. -/
theorem density_fourierPartial_monomials {n : ℕ} (L : ℝ) (N : ℕ)
    (R : MvPolynomial (Fin (n + 1) × Bool) ℝ)
    (hR : ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
      density n u x = MvPolynomial.eval
        (fun v : Fin (n + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re) R)
    (z : ℤ → ℂ) (ε : ℝ) (x : ℝ) :
    density n (fun y => (ε : ℂ) * fourierPartial L N z y) x
      = ∑ d ∈ R.support, (R.coeff d * ε ^ (∑ v ∈ d.support, d v)) * wordMonomial L N d z x := by
  have hsmooth : ContDiff ℝ ∞ (fun y => (ε : ℂ) * fourierPartial L N z y) :=
    contDiff_const.mul (contDiff_fourierPartial L N z)
  rw [hR _ hsmooth x, MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro d _
  have hI : ∀ v : Fin (n + 1) × Bool,
      (if v.2 then (iteratedDeriv v.1 (fun y => (ε : ℂ) * fourierPartial L N z y) x).im
        else (iteratedDeriv v.1 (fun y => (ε : ℂ) * fourierPartial L N z y) x).re) =
        ε * wordComponent L N v z x := by
    intro v
    have hd : iteratedDeriv v.1 (fun y => (ε : ℂ) * fourierPartial L N z y) x =
        (ε : ℂ) * wordJet L N (v.1 : ℕ) z x := by
      rw [iteratedDeriv_const_mul _ ((contDiff_fourierPartial L N z).of_le
          (by exact_mod_cast le_top)).contDiffAt,
        iteratedDeriv_fourierPartial_eq_jet]
    rw [hd]
    unfold wordComponent wordJetPart
    cases v.2 <;> simp
  simp only [hI]
  have hprod : ∏ v ∈ d.support, (ε * wordComponent L N v z x) ^ d v =
      ε ^ (∑ v ∈ d.support, d v) * wordMonomial L N d z x := by
    unfold wordMonomial
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  ring

/-- The `ε^j`-coefficient function of `ρ_{2n}(εV)(x)`, `V = fourierPartial L N z`, read from the
monomial representation. -/
def coeffFun {n : ℕ} (L : ℝ) (N : ℕ) (R : MvPolynomial (Fin (n + 1) × Bool) ℝ) (j : ℕ)
    (z : ℤ → ℂ) (x : ℝ) : ℝ :=
  ∑ d ∈ R.support, if j = ∑ v ∈ d.support, d v then R.coeff d * wordMonomial L N d z x else 0

theorem continuous_coeffFun_x {n : ℕ} (L : ℝ) (N : ℕ) (R : MvPolynomial (Fin (n + 1) × Bool) ℝ)
    (j : ℕ) (z : ℤ → ℂ) : Continuous (fun x => coeffFun L N R j z x) := by
  unfold coeffFun
  apply continuous_finset_sum
  intro d _
  split_ifs
  · exact (continuous_wordMonomial_x L N d z).const_mul _
  · exact continuous_const

/-- The polynomial of step (a) and the monomial form agree coefficientwise. -/
theorem densityPoly_coeff_eq_coeffFun {n : ℕ} (L : ℝ) (N : ℕ)
    (R : MvPolynomial (Fin (n + 1) × Bool) ℝ)
    (hR : ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
      density n u x = MvPolynomial.eval
        (fun v : Fin (n + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re) R)
    (z : ℤ → ℂ) (x : ℝ) (j : ℕ) :
    (densityPoly (fourierPartial L N z) n x).coeff j = coeffFun L N R j z x := by
  set Θ : Polynomial ℝ := ∑ d ∈ R.support,
    Polynomial.C (R.coeff d * wordMonomial L N d z x) * Polynomial.X ^ (∑ v ∈ d.support, d v)
    with hΘ
  have hpoly : Θ = densityPoly (fourierPartial L N z) n x := by
    apply Polynomial.funext
    intro ε
    rw [densityPoly_eval _ (contDiff_fourierPartial L N z) n ε x, density_fourierPartial_monomials
      L N R hR z ε x, hΘ, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  rw [← hpoly, hΘ, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, coeffFun]

theorem integrable_integral_coeffFun (q : ℤ → ℝ) (L : ℝ) (N : ℕ) {n : ℕ}
    (R : MvPolynomial (Fin (n + 1) × Bool) ℝ) (j : ℕ) :
    Integrable (fun z : ℤ → ℂ => ∫ x in (0 : ℝ)..L, coeffFun L N R j z x)
      (NlsGge.Measure.countableComplexGaussian q) := by
  have hfun : (fun z : ℤ → ℂ => ∫ x in (0 : ℝ)..L, coeffFun L N R j z x) =
      fun z => ∑ d ∈ R.support,
        if j = ∑ v ∈ d.support, d v then R.coeff d * ∫ x in (0 : ℝ)..L, wordMonomial L N d z x
        else 0 := by
    funext z
    unfold coeffFun
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro d _
      split_ifs
      · exact intervalIntegral.integral_const_mul _ _
      · simp
    · intro d _
      split_ifs
      · exact ((continuous_wordMonomial_x L N d z).const_mul _).intervalIntegrable _ _
      · exact intervalIntegrable_const
  rw [hfun]
  refine integrable_finsetSum _ fun d _ => ?_
  split_ifs
  · exact (integrable_wordMonomial_integral q L N d).const_mul _
  · exact integrable_zero _ _ _

/-- For real `ε`, the expected-charge integrand is a finite sum over the coefficient functions. -/
theorem periodCharge_fourierPartial_eq_sum {n : ℕ} (L : ℝ) (N : ℕ)
    (R : MvPolynomial (Fin (n + 1) × Bool) ℝ)
    (hR : ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
      density n u x = MvPolynomial.eval
        (fun v : Fin (n + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re) R)
    (z : ℤ → ℂ) (ε : ℝ) :
    periodCharge n L (fun x => (ε : ℂ) * fourierPartial L N z x) =
      ∑ j ∈ Finset.range (2 * n + 3), ε ^ j * ∫ x in (0 : ℝ)..L, coeffFun L N R j z x := by
  have hx : ∀ x : ℝ, density n (fun y => (ε : ℂ) * fourierPartial L N z y) x =
      ∑ j ∈ Finset.range (2 * n + 3), ε ^ j * coeffFun L N R j z x := by
    intro x
    rw [← densityPoly_eval _ (contDiff_fourierPartial L N z) n ε x,
      Polynomial.eval_eq_sum_range' (n := 2 * n + 3)
        (lt_of_le_of_lt (densityPoly_natDegree_le _ n x) (by omega))]
    apply Finset.sum_congr rfl
    intro j _
    rw [densityPoly_coeff_eq_coeffFun L N R hR z x j]
    ring
  unfold periodCharge
  rw [show (fun x => density n (fun y => (ε : ℂ) * fourierPartial L N z y) x) =
      fun x => ∑ j ∈ Finset.range (2 * n + 3), ε ^ j * coeffFun L N R j z x from funext hx]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    exact intervalIntegral.integral_const_mul _ _
  · intro j _
    exact ((continuous_coeffFun_x L N R j z).const_mul _).intervalIntegrable _ _

end NlsGge.Signed.Periodic
