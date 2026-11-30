import Mathlib
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Hierarchy.Positive.FormalResolvent

set_option autoImplicit false

/-!
# IN-POSITIVE-INVERSE, stages A–C: the coefficientwise inverse majorant


"A coefficientwise inverse estimate".  With `x_k = p_{k+1}` the Riccati recursion reads
`x_k' = x_{k+1} + x̄_0 ∑_{r+s=k-1} x_r x_s`; on the free polynomial algebra in `x_k, x̄_k` this is a
derivation `D` with nonnegative integer coefficients, intertwined with `T = S + N` on the `y_k`.
The source's exponential-generating-function comparison `N H_{h,n} ⪯ n h H_{h-1,n+2}` is proved here
by the same inequality via nonnegative derivation comparisons (recorded in the packet log).
-/

namespace NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse

open scoped ComplexConjugate ContDiff
open MvPolynomial NlsGge.Hierarchy.Positive

noncomputable section

/-! ### Stage A: the recursion for `x_k = p_{k+1}` -/

/-- `x_k = p_{k+1}`. -/
def xs (v : ℝ → ℂ) (k : ℕ) : ℝ → ℂ := riccatiCoefficient v (k + 1)

theorem contDiff_xs {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (k : ℕ) : ContDiff ℝ ∞ (xs v k) :=
  contDiff_riccatiCoefficient hv (k + 1)

theorem conj_xs_zero (v : ℝ → ℂ) (t : ℝ) : conj (xs v 0 t) = -v t := by
  simp [xs, riccatiCoefficient_one]

theorem deriv_xs {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (k : ℕ) (t : ℝ) :
    deriv (xs v k) t = xs v (k + 1) t +
      conj (xs v 0 t) * ∑ l ∈ Finset.Icc 1 k, xs v (k - l) t * xs v (l - 1) t := by
  have h := riccatiCoefficient_succ_succ hv k t
  have hs : ∑ l ∈ Finset.Icc 1 k, xs v (k - l) t * xs v (l - 1) t =
      ∑ l ∈ Finset.Icc 1 k, riccatiCoefficient v (k + 1 - l) t * riccatiCoefficient v l t := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_Icc.mp hl
    simp only [xs]
    rw [show k - l + 1 = k + 1 - l by omega, show l - 1 + 1 = l by omega]
  rw [conj_xs_zero, hs]
  have hx : xs v (k + 1) t = riccatiCoefficient v (k + 2) t := rfl
  have hd : deriv (xs v k) t = deriv (riccatiCoefficient v (k + 1)) t := rfl
  rw [hx, hd, h]
  ring

theorem hasDerivAt_xs {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (k : ℕ) (t : ℝ) :
    HasDerivAt (xs v k) (xs v (k + 1) t +
      conj (xs v 0 t) * ∑ l ∈ Finset.Icc 1 k, xs v (k - l) t * xs v (l - 1) t) t := by
  have hd : DifferentiableAt ℝ (xs v k) t := ((contDiff_xs hv k).differentiable (by simp)) t
  rw [← deriv_xs hv k t]
  exact hd.hasDerivAt

/-! ### Stage B: the free algebra and its evaluation -/

/-- Symbols `(false, k) = x_k`, `(true, k) = x̄_k`. -/
abbrev Sym : Type := Bool × ℕ

abbrev CPoly : Type := MvPolynomial Sym ℤ

/-- `D x_k = x_{k+1} + x̄_0 ∑_{l=1}^{k} x_{k-l} x_{l-1}` and its conjugate. -/
def genD (s : Sym) : CPoly :=
  X (s.1, s.2 + 1) + X (!s.1, 0) * ∑ l ∈ Finset.Icc 1 s.2, X (s.1, s.2 - l) * X (s.1, l - 1)

def D : Derivation ℤ CPoly CPoly := MvPolynomial.mkDerivation ℤ genD

theorem D_X (s : Sym) : D (X s) = genD s := by
  unfold D
  exact MvPolynomial.mkDerivation_X ℤ genD s

def symVal (v : ℝ → ℂ) (t : ℝ) (s : Sym) : ℂ := if s.1 then conj (xs v s.2 t) else xs v s.2 t

def ev (v : ℝ → ℂ) (t : ℝ) : CPoly →+* ℂ := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (symVal v t)

theorem ev_X (v : ℝ → ℂ) (t : ℝ) (s : Sym) : ev v t (X s) = symVal v t s := by
  simp [ev]

theorem ev_genD (v : ℝ → ℂ) (t : ℝ) (s : Sym) :
    ev v t (genD s) = symVal v t (s.1, s.2 + 1) + symVal v t (!s.1, 0) *
      ∑ l ∈ Finset.Icc 1 s.2, symVal v t (s.1, s.2 - l) * symVal v t (s.1, l - 1) := by
  simp only [genD, map_add, map_mul, map_sum, ev_X]

theorem hasDerivAt_symVal {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (s : Sym) (t : ℝ) :
    HasDerivAt (fun t => symVal v t s) (ev v t (genD s)) t := by
  rcases s with ⟨b, k⟩
  have h := hasDerivAt_xs hv k t
  cases b with
  | false =>
      convert h using 1
      · funext y
        simp [symVal]
      · rw [ev_genD]
        simp [symVal]
  | true =>
      have h' := h.star
      convert h' using 1
      · funext y
        simp [symVal]
      · rw [ev_genD]
        simp [symVal, map_sum, map_add, map_mul, Complex.star_def]

theorem hasDerivAt_ev {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (Q : CPoly) (t : ℝ) :
    HasDerivAt (fun t => ev v t Q) (ev v t (D Q)) t := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
      have h0 : D (C a) = 0 := D.map_algebraMap a
      simpa [ev, h0] using hasDerivAt_const t ((a : ℤ) : ℂ)
  | add P Q hP hQ =>
      convert hP.add hQ using 1
      · funext y
        simp [map_add]
      · simp [map_add]
  | mul_X P s hP =>
      have hX : HasDerivAt (fun t => ev v t (X s)) (ev v t (D (X s))) t := by
        simp only [ev_X, D_X]
        exact hasDerivAt_symVal hv s t
      have h := NlsGge.HierarchyRiccati.hasDerivAt_mul_complex_core hP hX
      have hval : ev v t (D (P * X s)) =
          ev v t (D P) * ev v t (X s) + ev v t P * ev v t (D (X s)) := by
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
        ring
      rw [hval]
      convert h using 1
      funext y
      simp [map_mul]

theorem iteratedDeriv_ev {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (Q : CPoly) (j : ℕ) :
    iteratedDeriv j (fun t => ev v t Q) = fun t => ev v t (D^[j] Q) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      rw [Function.iterate_succ_apply']
      exact (hasDerivAt_ev hv _ t).deriv

theorem v_eq_ev (v : ℝ → ℂ) : v = fun t => ev v t (-X (true, 0)) := by
  funext t
  rw [map_neg, ev_X]
  simp only [symVal, ite_true]
  rw [conj_xs_zero, neg_neg]

theorem iteratedDeriv_v {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (j : ℕ) (t : ℝ) :
    iteratedDeriv j v t = -ev v t (D^[j] (X (true, 0))) := by
  conv_lhs => rw [v_eq_ev v]
  rw [iteratedDeriv_ev hv]
  have hlin : ∀ n : ℕ, D^[n] (-X (true, 0) : CPoly) = -D^[n] (X (true, 0)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_neg]
  rw [hlin]
  show ev v t (-(D^[j] (X (true, 0)))) = _
  rw [map_neg]


/-! ### Nonnegative-coefficient polynomials -/

section Nonneg

variable {σ : Type*}

/-- All coefficients are nonnegative integers. -/
def Nonneg (P : MvPolynomial σ ℤ) : Prop := ∀ d, 0 ≤ P.coeff d

theorem Nonneg.zero : Nonneg (0 : MvPolynomial σ ℤ) := fun d => by simp

theorem Nonneg.add {P Q : MvPolynomial σ ℤ} (hP : Nonneg P) (hQ : Nonneg Q) : Nonneg (P + Q) :=
  fun d => by simpa using add_nonneg (hP d) (hQ d)

theorem Nonneg.mul {P Q : MvPolynomial σ ℤ} (hP : Nonneg P) (hQ : Nonneg Q) : Nonneg (P * Q) := by
  classical
  exact fun d => by rw [coeff_mul]; exact Finset.sum_nonneg fun x _ => mul_nonneg (hP _) (hQ _)

theorem Nonneg.monomial (d : σ →₀ ℕ) {c : ℤ} (hc : 0 ≤ c) : Nonneg (MvPolynomial.monomial d c) := by
  classical
  exact fun e => by rw [coeff_monomial]; split_ifs <;> simp [hc]

theorem Nonneg.X (i : σ) : Nonneg (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  rw [MvPolynomial.X]
  exact Nonneg.monomial _ zero_le_one

theorem Nonneg.one : Nonneg (1 : MvPolynomial σ ℤ) := by
  rw [MvPolynomial.one_def]
  exact Nonneg.monomial _ zero_le_one

theorem Nonneg.smul {c : ℤ} (hc : 0 ≤ c) {P : MvPolynomial σ ℤ} (hP : Nonneg P) : Nonneg (c • P) :=
  fun d => by rw [coeff_smul, smul_eq_mul]; exact mul_nonneg hc (hP d)

theorem Nonneg.nsmul (n : ℕ) {P : MvPolynomial σ ℤ} (hP : Nonneg P) : Nonneg (n • P) := by
  rw [← Nat.cast_smul_eq_nsmul ℤ n P]
  exact Nonneg.smul (by positivity) hP

theorem Nonneg.pow {P : MvPolynomial σ ℤ} (hP : Nonneg P) (n : ℕ) : Nonneg (P ^ n) := by
  induction n with
  | zero => simpa using Nonneg.one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

theorem Nonneg.sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Nonneg (f i)) :
    Nonneg (∑ i ∈ s, f i) :=
  fun d => by rw [MvPolynomial.coeff_sum]; exact Finset.sum_nonneg fun i hi => h i hi d

/-- A derivation with nonnegative generator values maps nonnegative polynomials to nonnegative ones. -/
theorem Nonneg.derivation (E : Derivation ℤ (MvPolynomial σ ℤ) (MvPolynomial σ ℤ))
    (hE : ∀ i, Nonneg (E (MvPolynomial.X i))) {P : MvPolynomial σ ℤ} (hP : Nonneg P) :
    Nonneg (E P) := by
  have hmono : ∀ d : σ →₀ ℕ, Nonneg (E (MvPolynomial.monomial d 1)) := by
    intro d
    induction d using Finsupp.induction with
    | zero =>
        rw [← MvPolynomial.one_def, Derivation.map_one_eq_zero]
        exact Nonneg.zero
    | single_add i n f _ _ ih =>
        have hX : Nonneg (MvPolynomial.X i ^ n : MvPolynomial σ ℤ) := (Nonneg.X i).pow n
        have hEX : Nonneg (E (MvPolynomial.X i ^ n)) := by
          have h1 : E (MvPolynomial.X i ^ n) =
              n • (MvPolynomial.X i ^ (n - 1) * E (MvPolynomial.X i)) := Derivation.leibniz_pow E (MvPolynomial.X i) n
          rw [h1]
          exact Nonneg.nsmul _ (((Nonneg.X i).pow _).mul (hE i))
        have h := (hX.mul ih).add ((Nonneg.monomial f (zero_le_one' ℤ)).mul hEX)
        have h2 : E (MvPolynomial.monomial (Finsupp.single i n + f) (1 : ℤ)) =
            MvPolynomial.X i ^ n * E (MvPolynomial.monomial f 1) +
              MvPolynomial.monomial f 1 * E (MvPolynomial.X i ^ n) := by
          rw [monomial_single_add]
          exact Derivation.leibniz E _ _
        rw [h2]
        exact h
  rw [MvPolynomial.as_sum P, map_sum]
  refine Nonneg.sum _ _ fun d _ => ?_
  have hm : MvPolynomial.monomial d (P.coeff d) = (P.coeff d) • MvPolynomial.monomial d (1 : ℤ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, Derivation.map_smul]
  exact Nonneg.smul (hP d) (hmono d)

end Nonneg

/-! ### The majorant algebra in the variables `y_k` -/

abbrev YPoly : Type := MvPolynomial ℕ ℤ

/-- `T y_k = y_{k+1} + y_0 ∑_{l=1}^{k} y_{k-l} y_{l-1}` (`T = S + N`). -/
def genT (k : ℕ) : YPoly :=
  X (k + 1) + X 0 * ∑ l ∈ Finset.Icc 1 k, X (k - l) * X (l - 1)

def T : Derivation ℤ YPoly YPoly := MvPolynomial.mkDerivation ℤ genT

theorem T_X (k : ℕ) : T (X k) = genT k := by
  unfold T
  exact MvPolynomial.mkDerivation_X ℤ genT k

/-- Identify `x_k` and `x̄_k` with `y_k`. -/
def φ : CPoly →ₐ[ℤ] YPoly := MvPolynomial.rename Prod.snd

theorem φ_genD (s : Sym) : φ (genD s) = genT s.2 := by
  simp [φ, genD, genT, map_sum]

theorem φ_D (Q : CPoly) : φ (D Q) = T (φ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
      have h1 : D (C a) = 0 := D.map_algebraMap a
      have h2 : φ (C a) = C a := by simp [φ]
      have h3 : T (C a) = 0 := T.map_algebraMap a
      rw [h1, h2, h3, map_zero]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P s hP =>
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, D_X, φ_genD, hP,
        map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hX : φ (X s) = X s.2 := by simp [φ]
      rw [hX, T_X]

theorem φ_iterate_D (j : ℕ) (Q : CPoly) : φ (D^[j] Q) = T^[j] (φ Q) := by
  induction j generalizing Q with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← φ_D, ih]

theorem nonneg_genD (s : Sym) : Nonneg (genD s) := by
  unfold genD
  exact (Nonneg.X _).add ((Nonneg.X _).mul
    (Nonneg.sum _ _ fun l _ => (Nonneg.X _).mul (Nonneg.X _)))

theorem nonneg_genT (k : ℕ) : Nonneg (genT k) := by
  unfold genT
  exact (Nonneg.X _).add ((Nonneg.X _).mul
    (Nonneg.sum _ _ fun l _ => (Nonneg.X _).mul (Nonneg.X _)))

theorem nonneg_iterate_D (j : ℕ) (s : Sym) : Nonneg (D^[j] (X s)) := by
  induction j with
  | zero => exact Nonneg.X s
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact Nonneg.derivation D (fun i => by rw [D_X]; exact nonneg_genD i) ih

/-- `|ev_t Q| ≤ (φ Q)(|x_0(t)|, |x_1(t)|, …)` for nonnegative-coefficient `Q`. -/
theorem norm_ev_le (v : ℝ → ℂ) (t : ℝ) {Q : CPoly} (hQ : Nonneg Q) :
    ‖ev v t Q‖ ≤ MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun k => ‖xs v k t‖) (φ Q) := by
  rw [φ, MvPolynomial.eval₂_rename]
  simp only [ev, MvPolynomial.coe_eval₂Hom]
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_))
  rw [norm_mul, norm_prod]
  congr 1
  · simp only [eq_intCast, Complex.norm_intCast, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hQ d :
      (0 : ℝ) ≤ (Q.coeff d : ℝ))]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_pow]
    congr 1
    simp only [symVal, Function.comp]
    split <;> simp


/-! ### Stage C: the coefficientwise majorant -/

/-- Shift `S y_k = y_{k+1}`. -/
def S : Derivation ℤ YPoly YPoly := MvPolynomial.mkDerivation ℤ (fun k : ℕ => (X (k + 1) : YPoly))

/-- Nonlinear part `N y_k = y_0 ∑_{l=1}^{k} y_{k-l} y_{l-1}`. -/
def N : Derivation ℤ YPoly YPoly :=
  MvPolynomial.mkDerivation ℤ (fun k : ℕ => (X 0 * ∑ l ∈ Finset.Icc 1 k, X (k - l) * X (l - 1) : YPoly))

/-- Auxiliary derivation `M y_0 = y_0^3`, `M y_k = 0` (`k ≥ 1`). -/
def M : Derivation ℤ YPoly YPoly :=
  MvPolynomial.mkDerivation ℤ (fun k : ℕ => if k = 0 then (X 0 ^ 3 : YPoly) else 0)

theorem S_X (k : ℕ) : S (X k) = X (k + 1) := by
  unfold S; exact MvPolynomial.mkDerivation_X ℤ _ k

theorem N_X (k : ℕ) : N (X k) = X 0 * ∑ l ∈ Finset.Icc 1 k, X (k - l) * X (l - 1) := by
  unfold N; exact MvPolynomial.mkDerivation_X ℤ _ k

theorem M_X (k : ℕ) : M (X k) = if k = 0 then (X 0 ^ 3 : YPoly) else 0 := by
  unfold M; exact MvPolynomial.mkDerivation_X ℤ _ k

theorem T_eq : T = S + N := by
  apply MvPolynomial.derivation_ext
  intro k
  rw [Derivation.add_apply, T_X, S_X, N_X, genT]

theorem S_nonneg_gen (k : ℕ) : Nonneg (S (X k)) := by rw [S_X]; exact Nonneg.X _

theorem N_nonneg_gen (k : ℕ) : Nonneg (N (X k)) := by
  rw [N_X]
  exact (Nonneg.X _).mul (Nonneg.sum _ _ fun l _ => (Nonneg.X _).mul (Nonneg.X _))

theorem M_nonneg_gen (k : ℕ) : Nonneg (M (X k)) := by
  rw [M_X]
  split
  · exact (Nonneg.X _).pow _
  · exact Nonneg.zero

theorem T_nonneg_gen (k : ℕ) : Nonneg (T (X k)) := by rw [T_X]; exact nonneg_genT k

/-- `P ⪯ Q`: coefficientwise. -/
def Le (P Q : YPoly) : Prop := Nonneg (Q - P)

theorem Le.refl (P : YPoly) : Le P P := by unfold Le; rw [sub_self]; exact Nonneg.zero

theorem Le.trans {P Q R : YPoly} (h1 : Le P Q) (h2 : Le Q R) : Le P R := by
  unfold Le at *
  have : R - P = (R - Q) + (Q - P) := by ring
  rw [this]; exact h2.add h1

theorem Le.add {P Q P' Q' : YPoly} (h1 : Le P Q) (h2 : Le P' Q') : Le (P + P') (Q + Q') := by
  unfold Le at *
  have : Q + Q' - (P + P') = (Q - P) + (Q' - P') := by ring
  rw [this]; exact h1.add h2

theorem Le.nsmul (n : ℕ) {P Q : YPoly} (h : Le P Q) : Le (n • P) (n • Q) := by
  unfold Le at *
  rw [← smul_sub]; exact Nonneg.nsmul n h

theorem Le.of_nonneg {P : YPoly} (h : Nonneg P) : Le 0 P := by unfold Le; rw [sub_zero]; exact h

theorem Le.map (E : Derivation ℤ YPoly YPoly) (hE : ∀ i, Nonneg (E (X i))) {P Q : YPoly}
    (h : Le P Q) : Le (E P) (E Q) := by
  unfold Le at *
  rw [← map_sub]
  exact Nonneg.derivation E hE h

theorem Le.sum {ι : Type*} (s : Finset ι) (f g : ι → YPoly) (h : ∀ i ∈ s, Le (f i) (g i)) :
    Le (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  unfold Le at *
  rw [← Finset.sum_sub_distrib]
  exact Nonneg.sum _ _ h

/-! #### The two commutator comparisons -/

theorem sum_Icc_succ_top' (k : ℕ) (f : ℕ → YPoly) :
    ∑ l ∈ Finset.Icc 1 (k + 1), f l = ∑ l ∈ Finset.Icc 1 k, f l + f (k + 1) :=
  Finset.sum_Icc_succ_top (by omega) f

/-- Generator values of `S N − N S + M`. -/
theorem gen_SN (k : ℕ) :
    S (N (X k)) - N (S (X k)) + M (X k) =
      X 1 * ∑ l ∈ Finset.Icc 1 k, X (k - l) * X (l - 1) +
        X 0 * ∑ l ∈ Finset.Icc 1 (k - 1), X (k - l) * X l := by
  rw [N_X, S_X, N_X, M_X, Derivation.leibniz, S_X, smul_eq_mul, smul_eq_mul, map_sum]
  have hS : ∀ l ∈ Finset.Icc 1 k, S (X (k - l) * X (l - 1)) =
      X (k - l) * X (l - 1 + 1) + X (l - 1) * X (k - l + 1) := by
    intro l _
    rw [Derivation.leibniz, S_X, S_X, smul_eq_mul, smul_eq_mul]
  rw [Finset.sum_congr rfl hS]
  cases k with
  | zero => simp; ring
  | succ k =>
      simp only [Nat.add_one_ne_zero, ite_false, add_zero, Nat.add_sub_cancel]
      rw [sum_Icc_succ_top' (k + 1)]
      have h1 : ∑ l ∈ Finset.Icc 1 (k + 1), (X (k + 1 - l) * X (l - 1 + 1) : YPoly) =
          ∑ l ∈ Finset.Icc 1 k, (X (k + 1 - l) * X l : YPoly) + X 0 * X (k + 1) := by
        rw [sum_Icc_succ_top' k]
        congr 1
        · refine Finset.sum_congr rfl fun l hl => ?_
          have := Finset.mem_Icc.mp hl
          rw [show l - 1 + 1 = l by omega]
        · simp
      have h2 : ∑ l ∈ Finset.Icc 1 (k + 1), (X (l - 1) * X (k + 1 - l + 1) : YPoly) =
          ∑ l ∈ Finset.Icc 1 (k + 1), (X (k + 1 + 1 - l) * X (l - 1) : YPoly) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have := Finset.mem_Icc.mp hl
        rw [show k + 1 - l + 1 = k + 1 + 1 - l by omega, mul_comm]
      have h3 : X (k + 1 + 1 - (k + 1 + 1)) * X (k + 1 + 1 - 1) = (X 0 * X (k + 1) : YPoly) := by
        simp
      rw [Finset.sum_add_distrib, h1, h2, h3, zero_add]
      ring

theorem gen_SN_nonneg (k : ℕ) : Nonneg (S (N (X k)) - N (S (X k)) + M (X k)) := by
  rw [gen_SN]
  exact ((Nonneg.X _).mul (Nonneg.sum _ _ fun l _ => (Nonneg.X _).mul (Nonneg.X _))).add
    ((Nonneg.X _).mul (Nonneg.sum _ _ fun l _ => (Nonneg.X _).mul (Nonneg.X _)))

/-- `N (S P) ⪯ S (N P) + M P` for nonnegative `P`. -/
theorem N_S_le {P : YPoly} (hP : Nonneg P) : Le (N (S P)) (S (N P) + M P) := by
  unfold Le
  let E : Derivation ℤ YPoly YPoly := ⁅S, N⁆ + M
  have hE : ∀ Q : YPoly, E Q = S (N Q) - N (S Q) + M Q := by
    intro Q
    simp only [E, Derivation.add_apply, Derivation.commutator_apply]
  have hgen : ∀ i, Nonneg (E (X i)) := fun i => by rw [hE]; exact gen_SN_nonneg i
  have := Nonneg.derivation E hgen hP
  rw [hE] at this
  have heq : S (N P) + M P - N (S P) = S (N P) - N (S P) + M P := by ring
  rw [heq]; exact this

/-- `M (S P) ⪯ S (M P)` for nonnegative `P`. -/
theorem M_S_le {P : YPoly} (hP : Nonneg P) : Le (M (S P)) (S (M P)) := by
  unfold Le
  let E : Derivation ℤ YPoly YPoly := ⁅S, M⁆
  have hE : ∀ Q : YPoly, E Q = S (M Q) - M (S Q) := by
    intro Q
    simp only [E, Derivation.commutator_apply]
  have hgen : ∀ i, Nonneg (E (X i)) := by
    intro i
    rw [hE, S_X, M_X, M_X]
    simp only [Nat.add_one_ne_zero, ite_false, sub_zero]
    split
    · rw [Derivation.leibniz_pow, S_X]
      exact Nonneg.nsmul _ (((Nonneg.X _).pow _).mul (Nonneg.X _))
    · rw [map_zero]; exact Nonneg.zero
  have := Nonneg.derivation E hgen hP
  rw [hE] at this
  exact this


/-! #### The family `H h m = S^h (y_0^m)` and its comparison -/

/-- `H h m = S^h (y_0^m)`. -/
def H (h m : ℕ) : YPoly := S^[h] (X 0 ^ m)

theorem H_succ (h m : ℕ) : H (h + 1) m = S (H h m) := Function.iterate_succ_apply' _ _ _

theorem nonneg_S_iterate (h : ℕ) {P : YPoly} (hP : Nonneg P) : Nonneg (S^[h] P) := by
  induction h with
  | zero => exact hP
  | succ h ih => rw [Function.iterate_succ_apply']; exact Nonneg.derivation S S_nonneg_gen ih

theorem nonneg_H (h m : ℕ) : Nonneg (H h m) := nonneg_S_iterate h ((Nonneg.X 0).pow m)

theorem Le.S_iterate (h : ℕ) {P Q : YPoly} (hPQ : Le P Q) : Le (S^[h] P) (S^[h] Q) := by
  induction h with
  | zero => exact hPQ
  | succ h ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Le.map S S_nonneg_gen ih

theorem S_iterate_nsmul (h n : ℕ) (P : YPoly) : S^[h] (n • P) = n • S^[h] P := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_nsmul]

theorem M_S_iterate_le (h : ℕ) {P : YPoly} (hP : Nonneg P) : Le (M (S^[h] P)) (S^[h] (M P)) := by
  induction h with
  | zero => exact Le.refl _
  | succ h ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (M_S_le (nonneg_S_iterate h hP)).trans (Le.map S S_nonneg_gen ih)

theorem N_X_zero : N (X 0) = 0 := by rw [N_X]; simp

theorem N_pow_X_zero (m : ℕ) : N (X 0 ^ m) = 0 := by
  rw [Derivation.leibniz_pow, N_X_zero, smul_zero, smul_zero]

theorem M_pow_X_zero (m : ℕ) : M (X 0 ^ m) = m • (X 0 ^ (m + 2) : YPoly) := by
  rw [Derivation.leibniz_pow, M_X, if_pos rfl, smul_eq_mul]
  cases m with
  | zero => simp
  | succ m =>
      rw [Nat.add_sub_cancel, ← pow_add]

/-- `N H_{h,m} ⪯ m h H_{h-1,m+2}`. -/
theorem N_H_le (h m : ℕ) : Le (N (H h m)) ((m * h) • H (h - 1) (m + 2)) := by
  induction h with
  | zero =>
      simp only [H, Function.iterate_zero, id, N_pow_X_zero, mul_zero, zero_smul]
      exact Le.refl 0
  | succ h ih =>
      rw [H_succ]
      have h1 := N_S_le (nonneg_H h m)
      have h2 : Le (S (N (H h m))) ((m * h) • H h (m + 2)) := by
        have := Le.map S S_nonneg_gen ih
        rw [map_nsmul] at this
        cases h with
        | zero => simpa using this
        | succ h => rwa [Nat.add_sub_cancel, ← H_succ] at this
      have h3 : Le (M (H h m)) (m • H h (m + 2)) := by
        have := M_S_iterate_le h ((Nonneg.X 0).pow m)
        rwa [M_pow_X_zero, S_iterate_nsmul] at this
      have h4 := h1.trans (h2.add h3)
      have h5 : (m * h) • H h (m + 2) + m • H h (m + 2) = (m * (h + 1)) • H (h + 1 - 1) (m + 2) := by
        rw [Nat.add_sub_cancel, ← add_smul]
        ring_nf
      rwa [h5] at h4

/-- `K_j = ∑_{n ≤ j} j!/(j-n)! · H_{j-n,n+1}`. -/
def K (j : ℕ) : YPoly := ∑ n ∈ Finset.range (j + 1), (j.descFactorial n) • H (j - n) (n + 1)

theorem descFactorial_ineq (j n : ℕ) :
    j.descFactorial (n + 2) + j.descFactorial n * ((n + 1) * (j - n)) ≤
      (j + 1).descFactorial (n + 2) := by
  rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
  rcases Nat.lt_or_ge j (n + 1) with hlt | hge
  · have h1 : j - n = 0 := by omega
    simp [h1]
  · obtain ⟨r, rfl⟩ : ∃ r, j = n + 1 + r := ⟨j - (n + 1), by omega⟩
    have e1 : n + 1 + r - (n + 1) = r := by omega
    have e2 : n + 1 + r - n = r + 1 := by omega
    rw [e1, e2]
    nlinarith [Nat.zero_le ((n + 1 + r).descFactorial n)]


theorem Le.nsmul_le {a b : ℕ} (hab : a ≤ b) {P : YPoly} (hP : Nonneg P) : Le (a • P) (b • P) := by
  unfold Le
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [add_smul, add_sub_cancel_left]
  exact Nonneg.nsmul c hP

/-- The coefficient function of the quadratic contribution, indexed by the output degree. -/
def dCoef (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => j.descFactorial n * ((n + 1) * (j - n))

theorem coef_le (j n : ℕ) :
    j.descFactorial n + dCoef j n ≤ (j + 1).descFactorial n := by
  match n with
  | 0 => simp [dCoef]
  | 1 => simp [dCoef]
  | n + 2 => exact descFactorial_ineq j n

theorem T_K_le (j : ℕ) : Le (T (K j)) (K (j + 1)) := by
  set B : ℕ → YPoly := fun n => H (j + 1 - n) (n + 1) with hB
  -- step 1: apply T termwise
  have h1 : Le (T (K j)) (∑ n ∈ Finset.range (j + 1),
      ((j.descFactorial n) • H (j - n + 1) (n + 1) +
        (j.descFactorial n * ((n + 1) * (j - n))) • H (j - n - 1) (n + 3))) := by
    unfold K
    rw [map_sum]
    refine Le.sum _ _ _ fun n _ => ?_
    rw [map_nsmul, T_eq, Derivation.add_apply, smul_add, mul_smul]
    refine Le.add ?_ (Le.nsmul _ ?_)
    · rw [← H_succ]; exact Le.refl _
    · have := N_H_le (j - n) (n + 1)
      rwa [show n + 1 + 2 = n + 3 by ring] at this
  -- step 2: rewrite the bound as ∑_{n < j+2} (c_n + d_n) • B n
  have h2 : (∑ n ∈ Finset.range (j + 1),
      ((j.descFactorial n) • H (j - n + 1) (n + 1) +
        (j.descFactorial n * ((n + 1) * (j - n))) • H (j - n - 1) (n + 3))) =
      ∑ n ∈ Finset.range (j + 2), (j.descFactorial n + dCoef j n) • B n := by
    rw [Finset.sum_add_distrib]
    simp only [add_smul]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ _ (j + 1), Nat.descFactorial_of_lt (Nat.lt_succ_self j), zero_smul,
        add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      have := Finset.mem_range.mp hn
      simp only [hB]
      rw [show j - n + 1 = j + 1 - n by omega]
    · rw [Finset.sum_range_succ _ j, Nat.sub_self, mul_zero, mul_zero, zero_smul, add_zero,
        Finset.sum_range_succ' _ (j + 1), Finset.sum_range_succ' _ j]
      simp only [dCoef, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      have := Finset.mem_range.mp hn
      simp only [hB]
      rw [show j + 1 - (n + 1 + 1) = j - n - 1 by omega, show n + 1 + 1 + 1 = n + 3 by ring]
  rw [h2] at h1
  refine h1.trans ?_
  unfold K
  refine Le.sum _ _ _ fun n hn => ?_
  have hn' := Finset.mem_range.mp hn
  simp only [hB]
  exact Le.nsmul_le (coef_le j n) (nonneg_H _ _)

theorem T_iterate_le_K (j : ℕ) : Le (T^[j] (X 0)) (K j) := by
  induction j with
  | zero =>
      simp only [Function.iterate_zero, id, K, zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.descFactorial_zero, one_smul, Nat.sub_zero, H, pow_one]
      exact Le.refl _
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (Le.map T T_nonneg_gen ih).trans (T_K_le j)


/-! #### Evaluation of `H` through exponential generating functions -/

/-- `y_k ↦ W^{(k)}(t) = ∑_n y_{n+k} t^n / n!`. -/
def Ψ (y : ℕ → ℝ) : YPoly →ₐ[ℤ] PowerSeries ℝ :=
  MvPolynomial.aeval fun k : ℕ => PowerSeries.mk fun n : ℕ => y (n + k) / (n.factorial : ℝ)

theorem Ψ_X (y : ℕ → ℝ) (k : ℕ) :
    Ψ y (X k) = PowerSeries.mk fun n : ℕ => y (n + k) / (n.factorial : ℝ) := by
  simp [Ψ]

theorem Ψ_C (y : ℕ → ℝ) (a : ℤ) : Ψ y (C a) = PowerSeries.C (a : ℝ) := by
  simp [Ψ, MvPolynomial.aeval_C]

theorem derivative_Ψ_X (y : ℕ → ℝ) (k : ℕ) :
    PowerSeries.derivative (Ψ y (X k)) = Ψ y (X (k + 1)) := by
  rw [Ψ_X, Ψ_X]
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.factorial_succ]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [show n + 1 + k = n + (k + 1) by ring]
  push_cast
  field_simp

theorem Ψ_S (y : ℕ → ℝ) (P : YPoly) : Ψ y (S P) = PowerSeries.derivative (Ψ y P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have h0 : S (C a) = 0 := S.map_algebraMap a
      rw [h0, map_zero, Ψ_C, PowerSeries.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P k hP =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, S_X, hP,
        map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_Ψ_X]

theorem Ψ_S_iterate (y : ℕ → ℝ) (h : ℕ) (P : YPoly) :
    Ψ y (S^[h] P) = (PowerSeries.derivative)^[h] (Ψ y P) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Ψ_S, ih]

theorem constantCoeff_Ψ (y : ℕ → ℝ) (P : YPoly) :
    PowerSeries.constantCoeff (Ψ y P) = MvPolynomial.eval₂ (Int.castRingHom ℝ) y P := by
  have : (PowerSeries.constantCoeff).comp (Ψ y).toRingHom =
      MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Ψ_C]
    · intro k
      simp [Ψ_X]
  exact congrArg (fun f => f P) this

theorem eval_H (y : ℕ → ℝ) (h m : ℕ) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) y (H h m) =
      (h.factorial : ℝ) * ∑ l ∈ Finset.finsuppAntidiag (Finset.range m) h,
        ∏ i ∈ Finset.range m, y (l i) / ((l i).factorial : ℝ) := by
  rw [← constantCoeff_Ψ, H, Ψ_S_iterate, PowerSeries.constantCoeff_iterate_derivative, map_pow, Ψ_X,
    PowerSeries.coeff_pow]
  simp [PowerSeries.coeff_mk]

theorem eval_nonneg_of_nonneg {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) {P : YPoly} (hP : Nonneg P) :
    0 ≤ MvPolynomial.eval₂ (Int.castRingHom ℝ) y P := by
  rw [MvPolynomial.eval₂_eq]
  refine Finset.sum_nonneg fun d _ => mul_nonneg ?_ ?_
  · have h0 : (0 : ℝ) ≤ (P.coeff d : ℝ) := by exact_mod_cast hP d
    simpa using h0
  · exact Finset.prod_nonneg fun i _ => pow_nonneg (hy i) _

theorem eval_le_of_Le {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) {P Q : YPoly} (h : Le P Q) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) y P ≤ MvPolynomial.eval₂ (Int.castRingHom ℝ) y Q := by
  have := eval_nonneg_of_nonneg hy h
  rw [MvPolynomial.eval₂_sub] at this
  linarith

theorem eval_K (y : ℕ → ℝ) (j : ℕ) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) y (K j) =
      (j.factorial : ℝ) * ∑ n ∈ Finset.range (j + 1),
        ∑ l ∈ Finset.finsuppAntidiag (Finset.range (n + 1)) (j - n),
          ∏ i ∈ Finset.range (n + 1), y (l i) / ((l i).factorial : ℝ) := by
  rw [K, MvPolynomial.eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnj : n ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hev : MvPolynomial.eval₂ (Int.castRingHom ℝ) y ((j.descFactorial n) • H (j - n) (n + 1)) =
      (j.descFactorial n : ℝ) * MvPolynomial.eval₂ (Int.castRingHom ℝ) y (H (j - n) (n + 1)) := by
    rw [← MvPolynomial.coe_eval₂Hom, map_nsmul, nsmul_eq_mul]
  rw [hev, eval_H, ← mul_assoc]
  congr 1
  have hf := Nat.factorial_mul_descFactorial hnj
  rw [mul_comm]
  exact_mod_cast hf


/-! ### The pointwise coefficientwise inverse estimate -/

/-- `|v^{(j)}(t)| ≤ j! ∑_{n ≤ j} ∑_{l} ∏_{i ≤ n} |p_{l_i+1}(t)| / l_i!`, where `l` ranges over the
weak compositions of `j - n` into `n + 1` parts (source `eq:C07-inverse-majorant`, evaluated). -/
theorem norm_iteratedDeriv_le_majorant {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (j : ℕ) (t : ℝ) :
    ‖iteratedDeriv j v t‖ ≤ (j.factorial : ℝ) * ∑ n ∈ Finset.range (j + 1),
      ∑ l ∈ Finset.finsuppAntidiag (Finset.range (n + 1)) (j - n),
        ∏ i ∈ Finset.range (n + 1),
          ‖riccatiCoefficient v (l i + 1) t‖ / ((l i).factorial : ℝ) := by
  have hy : ∀ k, 0 ≤ ‖xs v k t‖ := fun k => norm_nonneg _
  rw [iteratedDeriv_v hv, norm_neg]
  refine (norm_ev_le v t (nonneg_iterate_D j _)).trans ?_
  rw [φ_iterate_D]
  have hφ : φ (X (true, 0)) = (X 0 : YPoly) := by simp [φ]
  rw [hφ]
  refine (eval_le_of_Le hy (T_iterate_le_K j)).trans (le_of_eq ?_)
  rw [eval_K]
  rfl

end

end NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse
