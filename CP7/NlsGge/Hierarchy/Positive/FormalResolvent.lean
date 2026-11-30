import Mathlib
import NlsGge.Hierarchy.Positive.Definitions

set_option autoImplicit false

/-!
# IN-FORMAL-RESOLVENT: finite formal Riccati linearization




Proof route (source):
1. conjugate the reused exact recursion for `p_j` and multiply by `-i^{j-1}`: `r_1 = u`,
   `r_{j+1} = i r_j' + ū ∑_{a=1}^{j-1} r_{j-a} r_a` (`resolventCoefficient_succ_succ`);
2. this is the coefficient recursion of `z r = u + i r_x + ū r²` (`riccatiSeries_eq`), which
   determines every coefficient from earlier ones (`riccati_fixedPoint_unique`);
3. multiply by `r^k` and use `∂ₓ(r^{k+1}) = (k+1) r^k ∂ₓ r` (`spatialSeriesDeriv_pow`) to get
   `(z - 𝒜_u) f = v_u` coefficientwise for `f_k = r^{k+1}`;
4. coefficient comparison gives `c_0 = v_u`, `c_{m+1} = 𝒜_u c_m`; the zeroth component of `f` is `r`.
All identities are coefficientwise; no convergence is asserted.
-/

namespace NlsGge.Hierarchy.Positive

open scoped ComplexConjugate ContDiff
open PowerSeries
open NlsGge.HierarchyRiccati.Core

noncomputable section

/-! ### Smoothness of evaluated jet polynomials -/

private theorem contDiff_conj_comp' {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => conj (f x)) := by
  have hstar : ContDiff ℝ ∞ (fun z : ℂ => star z) :=
    ((starL ℝ : ℂ ≃L⋆[ℝ] ℂ).toContinuousLinearMap).contDiff
  exact hstar.comp hf

private theorem contDiff_riccatiJetFunction {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (v : Jet) :
    ContDiff ℝ ∞ (riccatiJetFunction u v) := by
  unfold riccatiJetFunction
  split
  · rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv v.2 (contDiff_conj_comp' hu)
  · rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv v.2 hu

theorem contDiff_riccatiJetEvaluation {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (P : Poly) :
    ContDiff ℝ ∞ (fun x => riccatiJetEvaluation u x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [riccatiJetEvaluation] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (a : ℂ))
  | add P Q hP hQ =>
      simpa [riccatiJetEvaluation] using hP.add hQ
  | mul_X P v hP =>
      have hX := contDiff_riccatiJetFunction hu v
      simpa [riccatiJetEvaluation] using hP.mul hX

theorem contDiff_riccatiCoefficient {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (k : ℕ) :
    ContDiff ℝ ∞ (riccatiCoefficient u k) :=
  contDiff_riccatiJetEvaluation hu (p k)

theorem contDiff_resolventCoefficient {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    ContDiff ℝ ∞ (resolventCoefficient u j) :=
  contDiff_const.mul (contDiff_conj_comp' (contDiff_riccatiCoefficient hu j))

/-! ### The Riccati coefficients -/

theorem riccatiCoefficient_zero (u : ℝ → ℂ) (x : ℝ) : riccatiCoefficient u 0 x = 0 := by
  simp [riccatiCoefficient, p, riccatiJetEvaluation]

theorem riccatiCoefficient_one (u : ℝ → ℂ) (x : ℝ) : riccatiCoefficient u 1 x = -conj (u x) := by
  simp [riccatiCoefficient, p, riccatiJetEvaluation, riccatiJetFunction]

/-- Evaluated recursion `p_{k+2} = p_{k+1}' + u ∑_{l=1}^{k} p_{k+1-l} p_l` (smooth `u`). -/
theorem riccatiCoefficient_succ_succ {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (k : ℕ) (x : ℝ) :
    riccatiCoefficient u (k + 2) x =
      deriv (riccatiCoefficient u (k + 1)) x +
        u x * ∑ l ∈ Finset.Icc 1 k,
          riccatiCoefficient u (k + 1 - l) x * riccatiCoefficient u l x := by
  have hd : deriv (riccatiCoefficient u (k + 1)) x =
      riccatiJetEvaluation u x (spatialD (p (k + 1))) :=
    (riccatiJetEvaluation_hasDerivAt u hu (p (k + 1)) x).deriv
  rw [hd]
  simp only [riccatiCoefficient]
  rw [p_recurrence]
  simp only [riccatiJetEvaluation, map_add, map_mul, map_sum, polynomialEvaluation_X]
  rw [Finset.sum_attach (Finset.Icc 1 k)
    (fun l => polynomialEvaluation (fun v => riccatiJetFunction u v x) (p (k + 1 - l)) *
      polynomialEvaluation (fun v => riccatiJetFunction u v x) (p l))]
  simp [riccatiJetFunction]

theorem resolventCoefficient_one (u : ℝ → ℂ) : resolventCoefficient u 1 = u := by
  funext x
  simp [resolventCoefficient, riccatiCoefficient_one]

theorem deriv_resolventCoefficient (u : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    deriv (resolventCoefficient u j) x =
      -(Complex.I ^ (j - 1)) * conj (deriv (riccatiCoefficient u j) x) := by
  have hstar : deriv (fun y => conj (riccatiCoefficient u j y)) x =
      conj (deriv (riccatiCoefficient u j) x) :=
    deriv.star (f := riccatiCoefficient u j) (x := x)
  unfold resolventCoefficient
  rw [deriv_const_mul_field']
  exact congrArg (fun z => -(Complex.I ^ (j - 1)) * z) hstar

/-- `r_{k+2} = i r_{k+1}' + ū ∑_{l=1}^{k} r_{k+1-l} r_l`. -/
theorem resolventCoefficient_succ_succ {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (k : ℕ) (x : ℝ) :
    resolventCoefficient u (k + 2) x =
      Complex.I * deriv (resolventCoefficient u (k + 1)) x +
        conj (u x) * ∑ l ∈ Finset.Icc 1 k,
          resolventCoefficient u (k + 1 - l) x * resolventCoefficient u l x := by
  have hterm : ∀ l ∈ Finset.Icc 1 k,
      resolventCoefficient u (k + 1 - l) x * resolventCoefficient u l x =
        Complex.I ^ (k - 1) *
          (conj (riccatiCoefficient u (k + 1 - l) x) * conj (riccatiCoefficient u l x)) := by
    intro l hl
    have hl' := Finset.mem_Icc.mp hl
    have hpow : Complex.I ^ (k + 1 - l - 1) * Complex.I ^ (l - 1) = Complex.I ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    simp only [resolventCoefficient]
    linear_combination (conj (riccatiCoefficient u (k + 1 - l) x) *
      conj (riccatiCoefficient u l x)) * hpow
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, deriv_resolventCoefficient]
  simp only [resolventCoefficient, Nat.add_sub_cancel]
  rw [riccatiCoefficient_succ_succ hu k x]
  simp only [map_add, map_mul, map_sum]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hI : Complex.I ^ (j + 1 + 1) = -Complex.I ^ j := by
      rw [pow_succ, pow_succ, mul_assoc, Complex.I_mul_I]
      ring
    rw [show j + 1 + 2 - 1 = j + 1 + 1 by omega, hI]
    linear_combination (Complex.I ^ j * conj (deriv (riccatiCoefficient u (j + 1 + 1)) x)) *
      Complex.I_sq

/-! ### Convolution bookkeeping -/

theorem sum_antidiagonal_succ_of_zero (f : ℕ → ℂ) (h0 : f 0 = 0) (k : ℕ) :
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (k + 1), f q.1 * f q.2 =
      ∑ l ∈ Finset.Icc 1 k, f (k + 1 - l) * f l := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * f j) (k + 1),
    Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [h0, Nat.sub_self, mul_zero, zero_mul, add_zero]
  refine Finset.sum_nbij' (fun i => i + 1) (fun l => l - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro l hl
    simp only [Finset.mem_Icc] at hl
    simp only [Finset.mem_range]
    omega
  · intro i _
    show i + 1 - 1 = i
    omega
  · intro l hl
    simp only [Finset.mem_Icc] at hl
    show l - 1 + 1 = l
    omega
  · intro i _
    rw [mul_comm]

/-! ### Coefficientwise spatial derivative -/

theorem coeff_spatialSeriesDeriv (s : PowerSeries (ℝ → ℂ)) (n : ℕ) :
    coeff n (spatialSeriesDeriv s) = deriv (coeff n s) := by
  simp [spatialSeriesDeriv, coeff_mk]

/-- All coefficients are smooth. -/
def CoeffSmooth (s : PowerSeries (ℝ → ℂ)) : Prop := ∀ n, ContDiff ℝ ∞ (coeff n s)

theorem CoeffSmooth.mul {s t : PowerSeries (ℝ → ℂ)} (hs : CoeffSmooth s) (ht : CoeffSmooth t) :
    CoeffSmooth (s * t) := by
  intro n
  rw [coeff_mul]
  have : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, coeff q.1 s * coeff q.2 t) =
      fun x => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, coeff q.1 s x * coeff q.2 t x := by
    funext x
    simp [Finset.sum_apply]
  rw [this]
  exact ContDiff.sum fun q _ => (hs q.1).mul (ht q.2)

theorem CoeffSmooth.one : CoeffSmooth (1 : PowerSeries (ℝ → ℂ)) := by
  intro n
  rw [coeff_one]
  split
  · exact contDiff_const
  · exact contDiff_const

theorem CoeffSmooth.pow {s : PowerSeries (ℝ → ℂ)} (hs : CoeffSmooth s) (k : ℕ) :
    CoeffSmooth (s ^ k) := by
  induction k with
  | zero => simpa using CoeffSmooth.one
  | succ k ih => rw [pow_succ]; exact ih.mul hs

/-- Leibniz rule for the coefficientwise spatial derivative. -/
theorem spatialSeriesDeriv_mul {s t : PowerSeries (ℝ → ℂ)} (hs : CoeffSmooth s)
    (ht : CoeffSmooth t) :
    spatialSeriesDeriv (s * t) = spatialSeriesDeriv s * t + s * spatialSeriesDeriv t := by
  ext n : 1
  rw [coeff_spatialSeriesDeriv, map_add, coeff_mul, coeff_mul, coeff_mul,
    ← Finset.sum_add_distrib]
  funext x
  rw [deriv_sum fun q _ =>
    (((hs q.1).mul (ht q.2)).differentiable (by simp)).differentiableAt]
  simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply, coeff_spatialSeriesDeriv]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact deriv_mul (((hs q.1).differentiable (by simp)) x) (((ht q.2).differentiable (by simp)) x)

/-- Power rule `∂ₓ(s^{k+1}) = (k+1) s^k ∂ₓ s`. -/
theorem spatialSeriesDeriv_pow {s : PowerSeries (ℝ → ℂ)} (hs : CoeffSmooth s) (k : ℕ) :
    spatialSeriesDeriv (s ^ (k + 1)) = ((k + 1 : ℕ) : PowerSeries (ℝ → ℂ)) * s ^ k *
      spatialSeriesDeriv s := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ s (k + 1), spatialSeriesDeriv_mul (hs.pow (k + 1)) hs, ih]
      push_cast
      ring

/-! ### The Riccati equation and uniqueness -/

/-- The right side `u + i ∂ₓ s + ū s²` of the Riccati equation. -/
def riccatiRhs (u : ℝ → ℂ) (s : PowerSeries (ℝ → ℂ)) : PowerSeries (ℝ → ℂ) :=
  C u + Complex.I • spatialSeriesDeriv s + C (fun x => conj (u x)) * s ^ 2

theorem coeff_riccatiRhs (u : ℝ → ℂ) (s : PowerSeries (ℝ → ℂ)) (n : ℕ) :
    coeff n (riccatiRhs u s) =
      (if n = 0 then u else 0) + Complex.I • deriv (coeff n s) +
        (fun x => conj (u x)) * ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, coeff q.1 s * coeff q.2 s := by
  rw [riccatiRhs, map_add, map_add, coeff_C, coeff_smul, coeff_spatialSeriesDeriv, coeff_C_mul,
    pow_two, coeff_mul]

theorem riccati_fixedPoint_unique (u : ℝ → ℂ) {s t : PowerSeries (ℝ → ℂ)}
    (hs0 : constantCoeff s = 0) (hs : s = X * riccatiRhs u s)
    (ht0 : constantCoeff t = 0) (ht : t = X * riccatiRhs u t) : s = t := by
  have key : ∀ n, ∀ m ≤ n, coeff m s = coeff m t := by
    intro n
    induction n with
    | zero =>
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0
        rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hs0, ht0]
    | succ n ih =>
        intro m hm
        rcases Nat.lt_or_ge m (n + 1) with hlt | hge
        · exact ih m (by omega)
        · have hm : m = n + 1 := by omega
          subst hm
          rw [hs, ht, coeff_succ_X_mul, coeff_succ_X_mul, coeff_riccatiRhs, coeff_riccatiRhs,
            ih n le_rfl]
          congr 2
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
          rw [ih q.1 (by omega), ih q.2 (by omega)]
  exact PowerSeries.ext fun n => key n n le_rfl

theorem constantCoeff_riccatiSeries (u : ℝ → ℂ) : constantCoeff (riccatiSeries u) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, riccatiSeries, coeff_mk, resolventCoefficient_zero]

theorem coeff_riccatiSeries (u : ℝ → ℂ) (n : ℕ) :
    coeff n (riccatiSeries u) = resolventCoefficient u n := by
  rw [riccatiSeries, coeff_mk]

theorem riccatiSeries_eq {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) :
    riccatiSeries u = X * riccatiRhs u (riccatiSeries u) := by
  ext n : 1
  cases n with
  | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_riccatiSeries, map_mul, constantCoeff_X, zero_mul]
  | succ n =>
      rw [coeff_succ_X_mul, coeff_riccatiRhs]
      simp only [coeff_riccatiSeries]
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Finset.sum_apply]
      cases n with
      | zero =>
          simp [resolventCoefficient_one, resolventCoefficient_zero]
      | succ k =>
          rw [sum_antidiagonal_succ_of_zero (fun j => resolventCoefficient u j x)
            (by simp [resolventCoefficient_zero]) k, resolventCoefficient_succ_succ hu k x]
          simp

theorem coeffSmooth_riccatiSeries {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) :
    CoeffSmooth (riccatiSeries u) := fun n => by
  rw [coeff_riccatiSeries]
  exact contDiff_resolventCoefficient hu n

/-! ### The linear identity `(z - 𝒜_u) f = v_u` for `f_k = r^{k+1}` -/

theorem coeff_succ_riccatiSeries_pow {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (n k : ℕ) :
    coeff (n + 1) (riccatiSeries u ^ (k + 1)) =
      zeroBasedOperator u (fun k' => coeff n (riccatiSeries u ^ (k' + 1))) k
        + (if n = 0 then zeroBasedSeed u k else 0) := by
  have hsm := coeffSmooth_riccatiSeries hu
  -- r^{k+1} = X (u r^k + r^k (i ∂ r) + ū r^{k+2})
  have hexp : riccatiSeries u ^ (k + 1) = X * (C u * riccatiSeries u ^ k
      + riccatiSeries u ^ k * (Complex.I • spatialSeriesDeriv (riccatiSeries u))
      + C (fun x => conj (u x)) * riccatiSeries u ^ (k + 1 + 1)) := by
    have h1 : riccatiSeries u ^ (k + 1) =
        riccatiSeries u ^ k * (X * riccatiRhs u (riccatiSeries u)) := by
      rw [pow_succ]
      exact congrArg (fun t => riccatiSeries u ^ k * t) (riccatiSeries_eq hu)
    rw [h1, riccatiRhs]
    ring
  -- (k+1) coeff_n (r^k ∂r) = ∂ coeff_n r^{k+1}
  have hpow := congrArg (coeff n) (spatialSeriesDeriv_pow hsm k)
  rw [coeff_spatialSeriesDeriv, mul_assoc, map_natCast (C : (ℝ → ℂ) →+* _) (k + 1) |>.symm,
    coeff_C_mul] at hpow
  rw [hexp, coeff_succ_X_mul, map_add, map_add, coeff_C_mul, coeff_C_mul, mul_smul_comm,
    coeff_smul]
  funext x
  have hx := congrFun hpow x
  simp only [Pi.mul_apply, Pi.natCast_apply] at hx
  simp only [zeroBasedOperator, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by
    have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  have hderiv : Complex.I * coeff n (riccatiSeries u ^ k * spatialSeriesDeriv (riccatiSeries u)) x =
      Complex.I / ((k : ℂ) + 1) * deriv (coeff n (riccatiSeries u ^ (k + 1))) x := by
    rw [hx]
    push_cast
    field_simp
  have hlow : u x * coeff n (riccatiSeries u ^ k) x =
      u x * lowerGrade (fun k' => coeff n (riccatiSeries u ^ (k' + 1))) k x +
        (if n = 0 then zeroBasedSeed u k else 0) x := by
    cases k with
    | zero =>
        by_cases hn : n = 0
        · simp [hn, coeff_one, lowerGrade, zeroBasedSeed]
        · simp [hn, coeff_one, lowerGrade]
    | succ j =>
        by_cases hn : n = 0 <;> simp [hn, lowerGrade, zeroBasedSeed]
  rw [hderiv, hlow]
  ring

/-- The coefficients of `f_k = r^{k+1}` are the iterates `𝒜_u^m v_u`. -/
theorem coeff_succ_riccatiSeries_pow_eq_iterate {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (m k : ℕ) :
    coeff (m + 1) (riccatiSeries u ^ (k + 1)) = (zeroBasedOperator u)^[m] (zeroBasedSeed u) k := by
  induction m generalizing k with
  | zero =>
      rw [coeff_succ_riccatiSeries_pow hu 0 k]
      have h0 : (fun k' => coeff 0 (riccatiSeries u ^ (k' + 1))) = fun _ => 0 := by
        funext k'
        rw [coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_riccatiSeries,
          zero_pow (Nat.succ_ne_zero k')]
      rw [h0]
      funext x
      cases k <;> simp [zeroBasedOperator, lowerGrade]
  | succ m ih =>
      rw [coeff_succ_riccatiSeries_pow hu (m + 1) k, Function.iterate_succ_apply']
      have h1 : (fun k' => coeff (m + 1) (riccatiSeries u ^ (k' + 1))) =
          (zeroBasedOperator u)^[m] (zeroBasedSeed u) := by
        funext k'
        exact ih k'
      rw [h1]
      simp

private theorem iterate_zeroBasedSeed_support' (u : ℝ → ℂ) (m : ℕ) :
    ∀ k, m < k → (zeroBasedOperator u)^[m] (zeroBasedSeed u) k = 0 := by
  induction m with
  | zero =>
      intro k hk
      funext x
      simp [zeroBasedSeed, Nat.pos_iff_ne_zero.mp hk]
  | succ m ih =>
      intro k hk
      rw [Function.iterate_succ_apply']
      funext x
      have h1 := ih k (by omega)
      have h2 := ih (k + 1) (by omega)
      have h3 : lowerGrade ((zeroBasedOperator u)^[m] (zeroBasedSeed u)) k = 0 := by
        cases k with
        | zero => omega
        | succ k => exact ih k (by omega)
      simp [zeroBasedOperator, h1, h2, h3]

/-- Formal statement. -/
theorem formal_resolvent_identity (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) :
    -- r has no nonnegative powers of z and solves z r = u + i r_x + ū r²
    (PowerSeries.constantCoeff (riccatiSeries u) = 0 ∧
      riccatiSeries u = PowerSeries.X * (PowerSeries.C u
        + Complex.I • spatialSeriesDeriv (riccatiSeries u)
        + PowerSeries.C (fun x => conj (u x)) * riccatiSeries u ^ 2)) ∧
    -- it is the unique such formal series
    (∀ s : PowerSeries (ℝ → ℂ), PowerSeries.constantCoeff s = 0 →
      s = PowerSeries.X * (PowerSeries.C u + Complex.I • spatialSeriesDeriv s
        + PowerSeries.C (fun x => conj (u x)) * s ^ 2) →
      s = riccatiSeries u) ∧
    -- f_k = r^{k+1} has no nonnegative powers and (z - 𝒜_u) f = v_u coefficientwise
    (∀ k : ℕ, PowerSeries.constantCoeff (riccatiSeries u ^ (k + 1)) = 0) ∧
    (∀ n k : ℕ, PowerSeries.coeff (n + 1) (riccatiSeries u ^ (k + 1)) =
      zeroBasedOperator u (fun k' => PowerSeries.coeff n (riccatiSeries u ^ (k' + 1))) k
        + (if n = 0 then zeroBasedSeed u k else 0)) ∧
    -- f = ∑_{m ≥ 0} 𝒜_u^m v_u z^{-m-1}
    (∀ m k : ℕ, PowerSeries.coeff (m + 1) (riccatiSeries u ^ (k + 1)) =
      (zeroBasedOperator u)^[m] (zeroBasedSeed u) k) ∧
    -- each coefficient vector has finitely many nonzero grades
    (∀ m : ℕ, HasFiniteGrades ((zeroBasedOperator u)^[m] (zeroBasedSeed u))) ∧
    -- (𝒜_u^m v_u)_0 = r_{m+1}
    (∀ m : ℕ, (zeroBasedOperator u)^[m] (zeroBasedSeed u) 0 =
      resolventCoefficient u (m + 1)) := by
  refine ⟨⟨constantCoeff_riccatiSeries u, riccatiSeries_eq hu⟩, ?_, ?_,
    coeff_succ_riccatiSeries_pow hu, coeff_succ_riccatiSeries_pow_eq_iterate hu, ?_, ?_⟩
  · intro s hs0 hs
    exact riccati_fixedPoint_unique u hs0 hs (constantCoeff_riccatiSeries u) (riccatiSeries_eq hu)
  · intro k
    rw [map_pow, constantCoeff_riccatiSeries, zero_pow (Nat.succ_ne_zero k)]
  · intro m
    exact ⟨m + 1, fun k hk => iterate_zeroBasedSeed_support' u m k (by omega)⟩
  · intro m
    rw [← coeff_succ_riccatiSeries_pow_eq_iterate hu m 0, pow_one, coeff_riccatiSeries]

end

end NlsGge.Hierarchy.Positive
