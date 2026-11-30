import NlsGge.InfiniteVolume.Fields.GaussianWordSectorsSecondMoment

/-!
# DEF-GAUSSIAN-WORD-SECTORS, steps (c)-(d): the characterization of the word-sector coefficients

For the countable Gaussian law `μ = countableComplexGaussian q` (with `q_n > 0`), the function
`g(ε) = L⁻¹ 𝔼 Q_{2n,L}(ε U_{L,N})` equals the real polynomial `chargePoly` with
* degree `≤ 2n+2`, vanishing `ε^0` and `ε^1` coefficients (step (a));
* vanishing odd coefficients, from `ε ↦ -ε` invariance of `μ` (step (b));
* `ε^2` coefficient `L⁻¹ ∑_m ξ_m^{2n}/q_m` (step (c));
* `∑_{k ≤ n} coeff_{2k+2} = g(1)` (step (d)).
-/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff ComplexConjugate ENNReal

noncomputable section

namespace NlsGge.Signed.Periodic

open NlsGge.Hierarchy.Positive

/-- The finite polynomial `ε ↦ ∑_{j<2n+3} L⁻¹ 𝔼 ∫₀ᴸ coeff_j(ε) ε^j` representing `g`. -/
def chargePoly (q : ℤ → ℝ) (L : ℝ) (N : ℕ) {n : ℕ} (R : MvPolynomial (Fin (n + 1) × Bool) ℝ) :
    Polynomial ℝ :=
  ∑ j ∈ Finset.range (2 * n + 3), Polynomial.C (L⁻¹ *
      ∫ z : ℤ → ℂ, (∫ x in (0 : ℝ)..L, coeffFun L N R j z x)
        ∂(NlsGge.Measure.countableComplexGaussian q)) * Polynomial.X ^ j

theorem chargePoly_natDegree_le (q : ℤ → ℝ) (L : ℝ) (N : ℕ) {n : ℕ}
    (R : MvPolynomial (Fin (n + 1) × Bool) ℝ) : (chargePoly q L N R).natDegree ≤ 2 * n + 2 := by
  unfold chargePoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  simp only [Finset.mem_range] at hj
  omega

theorem chargePoly_coeff (q : ℤ → ℝ) (L : ℝ) (N : ℕ) {n : ℕ}
    (R : MvPolynomial (Fin (n + 1) × Bool) ℝ) (j : ℕ) (hj : j < 2 * n + 3) :
    (chargePoly q L N R).coeff j = L⁻¹ *
      ∫ z : ℤ → ℂ, (∫ x in (0 : ℝ)..L, coeffFun L N R j z x)
        ∂(NlsGge.Measure.countableComplexGaussian q) := by
  unfold chargePoly
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

/-- Step (a)+(d) identity: the expected charge is the polynomial, for every real `ε`. -/
theorem expected_eq_chargePoly_eval (q : ℤ → ℝ) (L : ℝ) (N : ℕ) {n : ℕ}
    (R : MvPolynomial (Fin (n + 1) × Bool) ℝ)
    (hR : ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
      density n u x = MvPolynomial.eval
        (fun v : Fin (n + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re) R)
    (ε : ℝ) :
    L⁻¹ * ∫ z : ℤ → ℂ, periodCharge n L (fun x => (ε : ℂ) * fourierPartial L N z x)
        ∂(NlsGge.Measure.countableComplexGaussian q)
      = (chargePoly q L N R).eval ε := by
  have hfun : (fun z : ℤ → ℂ => periodCharge n L (fun x => (ε : ℂ) * fourierPartial L N z x)) =
      fun z => ∑ j ∈ Finset.range (2 * n + 3), ε ^ j * ∫ x in (0 : ℝ)..L, coeffFun L N R j z x :=
    funext fun z => periodCharge_fourierPartial_eq_sum L N R hR z ε
  rw [hfun, integral_finsetSum]
  · unfold chargePoly
    rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      integral_const_mul]
    ring
  · intro j _
    exact (integrable_integral_coeffFun q L N R j).const_mul _

/-- Step (b): evenness of the expected charge, through the polynomial. -/
theorem chargePoly_odd_coeff (q : ℤ → ℝ) (L : ℝ) (N : ℕ) {n : ℕ}
    (R : MvPolynomial (Fin (n + 1) × Bool) ℝ)
    (hR : ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
      density n u x = MvPolynomial.eval
        (fun v : Fin (n + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re) R)
    (k : ℕ) : (chargePoly q L N R).coeff (2 * k + 1) = 0 := by
  apply coeff_odd_eq_zero_of_eval_neg
  intro ε
  have h1 := expected_eq_chargePoly_eval q L N R hR (-ε)
  have h2 := expected_eq_chargePoly_eval q L N R hR ε
  rw [← h1, ← h2, integral_periodCharge_neg q n L N ε]

/-- Step (a), low orders: `ε^0` and `ε^1` coefficients vanish. -/
theorem chargePoly_coeff_zero_one (q : ℤ → ℝ) (L : ℝ) (N : ℕ) {n : ℕ}
    (R : MvPolynomial (Fin (n + 1) × Bool) ℝ)
    (hR : ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
      density n u x = MvPolynomial.eval
        (fun v : Fin (n + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re) R)
    (j : ℕ) (hj : j < 2) : (chargePoly q L N R).coeff j = 0 := by
  have hz : ∀ z : ℤ → ℂ, ∀ x : ℝ, coeffFun L N R j z x = 0 := by
    intro z x
    rw [← densityPoly_coeff_eq_coeffFun L N R hR z x j,
      densityPoly_coeff_of_lt_two _ n x j hj]
  rw [chargePoly_coeff q L N R j (by omega)]
  simp only [hz, intervalIntegral.integral_zero, integral_zero, mul_zero]

/-- Step (c): the `ε²` coefficient is the coordinate variance sum `L⁻¹ ∑_m ξ_m^{2n}/q_m`. -/
theorem chargePoly_coeff_two (q : ℤ → ℝ) (hq : ∀ n : ℤ, 0 < q n) (L : ℝ) (hL : 0 < L)
    (N : ℕ) {n : ℕ} (R : MvPolynomial (Fin (n + 1) × Bool) ℝ)
    (hR : ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
      density n u x = MvPolynomial.eval
        (fun v : Fin (n + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re) R) :
    (chargePoly q L N R).coeff 2 = L⁻¹ * ∑ m ∈ NlsGge.Pilot.symmetricModes N,
      NlsGge.InfiniteVolume.freq L m ^ (2 * n) / q m := by
  have hpt : ∀ z : ℤ → ℂ, ∀ x : ℝ, coeffFun L N R 2 z x = ‖wordJet L N n z x‖ ^ 2 := by
    intro z x
    rw [← densityPoly_coeff_eq_coeffFun L N R hR z x 2, densityPoly_coeff_two,
      norm_iteratedDeriv_conj_eq]
  rw [chargePoly_coeff q L N R 2 (by omega), ← integral_integral_wordJet_sq q hq L hL N n]
  simp only [hpt]

/-- Sum over the even indices of a finite polynomial with vanishing low and odd coefficients. -/
theorem sum_even_range_eq (c : ℕ → ℝ) (h0 : c 0 = 0) (h1 : c 1 = 0)
    (hodd : ∀ k, c (2 * k + 1) = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 3), c i = ∑ k ∈ Finset.range (n + 1), c (2 * k + 2) := by
  induction n with
  | zero => simp [Finset.sum_range_succ, h0, h1]
  | succ n ih =>
    have e : 2 * (n + 1) + 3 = (2 * n + 3) + 1 + 1 := by ring
    have o : c (2 * n + 3) = 0 := by
      have := hodd (n + 1)
      rwa [show 2 * (n + 1) + 1 = 2 * n + 3 by ring] at this
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun k => c (2 * k + 2)) (n + 1), o, add_zero]
    congr 1

/-- Step (d): `∑_{k ≤ n} T_{n,k} = L⁻¹ 𝔼 Q_{2n,L}(U_{L,N})`, through the polynomial. -/
theorem chargePoly_sum_identity (q : ℤ → ℝ) (L : ℝ) (N : ℕ) {n : ℕ}
    (R : MvPolynomial (Fin (n + 1) × Bool) ℝ)
    (hR : ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
      density n u x = MvPolynomial.eval
        (fun v : Fin (n + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re) R) :
    ∑ k ∈ Finset.range (n + 1), (chargePoly q L N R).coeff (2 * k + 2)
      = (chargePoly q L N R).eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (n := 2 * n + 3)
    (lt_of_le_of_lt (chargePoly_natDegree_le q L N R) (by omega))]
  simp only [one_pow, mul_one]
  rw [sum_even_range_eq (fun i => (chargePoly q L N R).coeff i)
    (chargePoly_coeff_zero_one q L N R hR 0 (by norm_num))
    (chargePoly_coeff_zero_one q L N R hR 1 (by norm_num))
    (fun k => chargePoly_odd_coeff q L N R hR k) n]

end NlsGge.Signed.Periodic
