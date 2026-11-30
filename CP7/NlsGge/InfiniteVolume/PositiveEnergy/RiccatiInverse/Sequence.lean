import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms

set_option autoImplicit false

/-!
# IN-POSITIVE-INVERSE, stage D: the factorial sequence estimate


"The factorial sequence estimate".  With the normalized sequence `z_k = √w_k |x_k|`, each degree
contribution of the coefficientwise majorant is bounded (after the multinomial bound
`binom(h; k) ≥ 2^{∑_{i ≠ m} k_i}` for a largest index `k_m`, `h!/j! ≤ 1/n!`, and the polynomial
factor of the largest index) by a convolution of one `ℓ²` sequence and `n` `ℓ¹` sequences; Young's
inequality, Cauchy–Schwarz for the `ℓ¹` norm and the triangle inequality over degrees give the
pointwise bound.  All infinite sums are nonnegative extended sums; finite output cutoffs are removed
by monotone limits.  Convolutions are coefficients of products of power series over `ℝ≥0`.
-/

namespace NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse

open scoped ENNReal NNReal Nat
open Finset

noncomputable section

/-! ### Factorial combinatorics -/

/-- `binom(A+k, k) ≥ 2^k` for `k ≤ A`, in product form. -/
theorem factorial_mul_two_pow_le {A k : ℕ} (h : k ≤ A) : A ! * k ! * 2 ^ k ≤ (A + k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih := ih (by omega)
    rw [Nat.factorial_succ, pow_succ, show A + (k + 1) = (A + k) + 1 by ring, Nat.factorial_succ]
    calc A ! * ((k + 1) * k !) * (2 ^ k * 2) = (A ! * k ! * 2 ^ k) * (2 * (k + 1)) := by ring
      _ ≤ (A + k)! * (A + k + 1) := Nat.mul_le_mul ih (by omega)
      _ = (A + k + 1) * (A + k)! := by ring

/-- Merging indices bounded by `L` one at a time into a block of size `L`. -/
theorem merge_factorial_le {ι : Type*} [DecidableEq ι] (l : ι → ℕ) (L : ℕ) (t : Finset ι)
    (ht : ∀ i ∈ t, l i ≤ L) :
    L ! * (∏ i ∈ t, ((l i)! * 2 ^ l i)) ≤ (L + ∑ i ∈ t, l i)! := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have ih := ih (fun k hk => ht k (mem_insert_of_mem hk))
    have hli : l i ≤ L + ∑ k ∈ t, l k := (ht i (mem_insert_self _ _)).trans (Nat.le_add_right _ _)
    calc L ! * ((l i)! * 2 ^ l i * ∏ k ∈ t, ((l k)! * 2 ^ l k))
        = (L ! * ∏ k ∈ t, ((l k)! * 2 ^ l k)) * (l i)! * 2 ^ l i := by ring
      _ ≤ (L + ∑ k ∈ t, l k)! * (l i)! * 2 ^ l i := by gcongr
      _ ≤ (L + ∑ k ∈ t, l k + l i)! := factorial_mul_two_pow_le hli
      _ = (L + (l i + ∑ k ∈ t, l k))! := by ring_nf

/-- The source's multinomial bound with a largest index `m`, together with `h! n! ≤ (h+n)!`. -/
theorem tuple_factorial_le (n h : ℕ) (l : ℕ → ℕ) (hl : ∑ i ∈ range (n + 1), l i = h) {m : ℕ}
    (hm : m ∈ range (n + 1)) (hmax : ∀ i ∈ range (n + 1), l i ≤ l m) :
    (l m)! * (∏ i ∈ (range (n + 1)).erase m, ((l i)! * 2 ^ l i)) * n ! ≤ (h + n)! := by
  have h1 := merge_factorial_le l (l m) ((range (n + 1)).erase m)
    (fun i hi => hmax i (mem_of_mem_erase hi))
  rw [add_sum_erase _ _ hm, hl] at h1
  calc (l m)! * (∏ i ∈ (range (n + 1)).erase m, ((l i)! * 2 ^ l i)) * n ! ≤ h ! * n ! :=
        Nat.mul_le_mul_right _ h1
    _ ≤ (h + n)! := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add h n)

/-! ### Convolution norms of power series over `ℝ≥0` -/

open PowerSeries

/-- `ℓ¹` norm of the coefficient sequence. -/
def N1 (P : PowerSeries ℝ≥0) : ℝ≥0∞ := ∑' k, ((coeff k P : ℝ≥0) : ℝ≥0∞)

/-- Square of the `ℓ²` norm of the coefficient sequence. -/
def N2 (P : PowerSeries ℝ≥0) : ℝ≥0∞ := ∑' k, ((coeff k P : ℝ≥0) : ℝ≥0∞) ^ 2

theorem tsum_antidiagonal_mul (f g : ℕ → ℝ≥0∞) :
    ∑' n, ∑ kl ∈ antidiagonal n, f kl.1 * g kl.2 = (∑' n, f n) * ∑' n, g n := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod (f := fun k l => f k * g l),
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).tsum_eq, ENNReal.tsum_sigma']
  congr 1
  funext n
  rw [tsum_fintype]
  exact (Finset.sum_coe_sort (antidiagonal n) (fun kl => f kl.1 * g kl.2)).symm

theorem sum_antidiagonal_fst_le (f : ℕ → ℝ≥0∞) (h : ℕ) :
    ∑ kl ∈ antidiagonal h, f kl.1 ≤ ∑' k, f k := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k _ => f k)]
  exact ENNReal.sum_le_tsum _

/-- Young's inequality for one `ℓ¹` and one `ℓ²` sequence (squared form). -/
theorem N2_mul_le (Q P : PowerSeries ℝ≥0) : N2 (Q * P) ≤ N1 Q ^ 2 * N2 P := by
  have hpt : ∀ h, ((coeff h (Q * P) : ℝ≥0) : ℝ≥0∞) ^ 2 ≤
      N1 Q * ∑ kl ∈ antidiagonal h, ((coeff kl.1 Q : ℝ≥0) : ℝ≥0∞) * ((coeff kl.2 P : ℝ≥0) : ℝ≥0∞) ^ 2 := by
    intro h
    rw [coeff_mul]
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (antidiagonal h)
      (r := fun kl => coeff kl.1 Q * coeff kl.2 P) (f := fun kl => coeff kl.1 Q)
      (g := fun kl => coeff kl.1 Q * coeff kl.2 P ^ 2) (fun _ _ => zero_le) (fun _ _ => zero_le)
      (fun _ _ => le_of_eq (by ring))
    have hcs' : ((∑ kl ∈ antidiagonal h, coeff kl.1 Q * coeff kl.2 P : ℝ≥0) : ℝ≥0∞) ^ 2 ≤
        (∑ kl ∈ antidiagonal h, ((coeff kl.1 Q : ℝ≥0) : ℝ≥0∞)) *
          ∑ kl ∈ antidiagonal h, ((coeff kl.1 Q : ℝ≥0) : ℝ≥0∞) * ((coeff kl.2 P : ℝ≥0) : ℝ≥0∞) ^ 2 := by
      have := ENNReal.coe_le_coe.mpr hcs
      push_cast at this ⊢
      exact this
    exact hcs'.trans (by gcongr; exact sum_antidiagonal_fst_le (fun k => ((coeff k Q : ℝ≥0) : ℝ≥0∞)) h)
  calc N2 (Q * P) ≤ ∑' h, N1 Q * ∑ kl ∈ antidiagonal h,
        ((coeff kl.1 Q : ℝ≥0) : ℝ≥0∞) * ((coeff kl.2 P : ℝ≥0) : ℝ≥0∞) ^ 2 := ENNReal.tsum_le_tsum hpt
    _ = N1 Q * (N1 Q * N2 P) := by
        rw [ENNReal.tsum_mul_left, tsum_antidiagonal_mul (fun k => ((coeff k Q : ℝ≥0) : ℝ≥0∞))
          (fun k => ((coeff k P : ℝ≥0) : ℝ≥0∞) ^ 2)]
        rfl
    _ = N1 Q ^ 2 * N2 P := by ring

theorem N2_pow_mul_le (Q P : PowerSeries ℝ≥0) (n : ℕ) : N2 (Q ^ n * P) ≤ N1 Q ^ (2 * n) * N2 P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    calc N2 (Q * (Q ^ n * P)) ≤ N1 Q ^ 2 * N2 (Q ^ n * P) := N2_mul_le _ _
      _ ≤ N1 Q ^ 2 * (N1 Q ^ (2 * n) * N2 P) := by gcongr
      _ = N1 Q ^ (2 * (n + 1)) * N2 P := by ring

theorem N1_X_pow (n : ℕ) : N1 ((X : PowerSeries ℝ≥0) ^ n) = 1 := by
  unfold N1
  simp_rw [coeff_X_pow]
  rw [tsum_eq_single n (fun k hk => by simp [hk])]
  simp

theorem N1_mk (c : ℕ → ℝ≥0) : N1 (PowerSeries.mk c) = ∑' k, (c k : ℝ≥0∞) := by simp [N1]

theorem N2_mk (z : ℕ → ℝ≥0) : N2 (PowerSeries.mk z) = ∑' k, (z k : ℝ≥0∞) ^ 2 := by simp [N2]

/-- The degree-`n` convolution `X^n · C^n · Z`. -/
def Φ (c z : ℕ → ℝ≥0) (n : ℕ) : PowerSeries ℝ≥0 := X ^ n * ((PowerSeries.mk c) ^ n * PowerSeries.mk z)

theorem N2_Φ_le (c z : ℕ → ℝ≥0) (n : ℕ) :
    N2 (Φ c z n) ≤ (∑' k, (c k : ℝ≥0∞)) ^ (2 * n) * ∑' k, (z k : ℝ≥0∞) ^ 2 := by
  unfold Φ
  calc N2 (X ^ n * ((PowerSeries.mk c) ^ n * PowerSeries.mk z)) ≤ N1 ((X : PowerSeries ℝ≥0) ^ n) ^ 2 *
        N2 ((PowerSeries.mk c) ^ n * PowerSeries.mk z) := N2_mul_le _ _
    _ ≤ 1 * ((∑' k, (c k : ℝ≥0∞)) ^ (2 * n) * ∑' k, (z k : ℝ≥0∞) ^ 2) := by
        rw [N1_X_pow, one_pow, ← N1_mk, ← N2_mk]
        gcongr
        exact N2_pow_mul_le _ _ _
    _ = _ := one_mul _

theorem prod_ite_eq_mul_pow {R : Type*} [CommMonoid R] (s : Finset ℕ) {m : ℕ} (hm : m ∈ s)
    (A B : R) : ∏ i ∈ s, (if i = m then A else B) = A * B ^ (s.card - 1) := by
  rw [← mul_prod_erase s _ hm, if_pos rfl, prod_congr rfl (g := fun _ => B), prod_const,
    card_erase_of_mem hm]
  intro i hi
  rw [if_neg (ne_of_mem_erase hi)]

theorem prod_ite_eq_mul_prod_erase {R : Type*} [CommMonoid R] (s : Finset ℕ) {m : ℕ}
    (hm : m ∈ s) (f g : ℕ → R) :
    ∏ i ∈ s, (if i = m then f i else g i) = f m * ∏ i ∈ s.erase m, g i := by
  rw [← mul_prod_erase s _ hm, if_pos rfl]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [if_neg (ne_of_mem_erase hi)]

/-- The coefficient of `Φ_n` is the convolution sum with the distinguished factor at `m`. -/
theorem coeff_Φ (c z : ℕ → ℝ≥0) {n j : ℕ} (hnj : n ≤ j) {m : ℕ} (hm : m ∈ range (n + 1)) :
    coeff j (Φ c z n) = ∑ l ∈ finsuppAntidiag (range (n + 1)) (j - n),
      z (l m) * ∏ i ∈ (range (n + 1)).erase m, c (l i) := by
  unfold Φ
  rw [coeff_X_pow_mul', if_pos hnj]
  have hprod : (PowerSeries.mk c) ^ n * PowerSeries.mk z =
      ∏ i ∈ range (n + 1), (if i = m then PowerSeries.mk z else PowerSeries.mk c) := by
    rw [prod_ite_eq_mul_pow _ hm, card_range, Nat.add_sub_cancel, mul_comm]
  rw [hprod, coeff_prod]
  refine sum_congr rfl fun l _ => ?_
  rw [← prod_ite_eq_mul_prod_erase _ hm (fun i => z (l i)) (fun i => c (l i))]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-! ### The normalized weights -/

/-- `q_k = (k!)^d (k+1)^{a/2} / b^k`, so that `√w_k = 1/(k! q_k)` and `|x_k|/k! = q_k z_k`. -/
def qf (d a b : ℝ) (k : ℕ) : ℝ := ((k ! : ℕ) : ℝ) ^ (d) * ((k : ℝ) + 1) ^ (a / 2) / b ^ k

/-- `r_k = (k+1)^{a/2} 2^{-dk}`, the factor carried by the non-maximal indices. -/
def rR (d a : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (a / 2) / ((2 : ℝ) ^ (d)) ^ k

theorem qf_pos {d a b : ℝ} (hb : 0 < b) (k : ℕ) : 0 < qf d a b k := by
  unfold qf; positivity

theorem rR_nonneg (d a : ℝ) (k : ℕ) : 0 ≤ rR d a k := by
  unfold rR; positivity

theorem qf_eq_rR {d a b : ℝ} (k : ℕ) :
    qf d a b k = rR d a k * (((k ! : ℕ) : ℝ) * (2 : ℝ) ^ k) ^ (d) / b ^ k := by
  unfold qf rR
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_pow_comm (by norm_num)]
  have h2 : (0 : ℝ) < ((2 : ℝ) ^ (d)) ^ k := by positivity
  field_simp

/-- The per-tuple coefficient bound (source: multinomial bound with a largest index,
`h!/j! ≤ 1/n!` and the polynomial factor of the largest index). -/
theorem prod_qf_le {d a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hd : 0 ≤ d) {n j : ℕ}
    (hnj : n ≤ j) (l : ℕ → ℕ) (hl : ∑ i ∈ range (n + 1), l i = j - n) {m : ℕ}
    (hm : m ∈ range (n + 1)) (hmax : ∀ i ∈ range (n + 1), l i ≤ l m) :
    ∏ i ∈ range (n + 1), qf d a b (l i) ≤
      b ^ n / ((n ! : ℕ) : ℝ) ^ (d) * (∏ i ∈ (range (n + 1)).erase m, rR d a (l i)) *
        qf d a b j := by
  set E := (range (n + 1)).erase m with hE_def
  set PE := ∏ i ∈ E, rR d a (l i) with hPE
  set P : ℝ := ∏ i ∈ E, (((l i)! : ℕ) : ℝ) * (2 : ℝ) ^ l i with hP
  have hPnn : 0 ≤ P := prod_nonneg fun i _ => by positivity
  have hPEnn : 0 ≤ PE := prod_nonneg fun i _ => rR_nonneg d a _
  have hsum : l m + ∑ i ∈ E, l i = j - n := by rw [add_sum_erase _ _ hm, hl]
  have hE : ∏ i ∈ E, qf d a b (l i) = PE * P ^ d / b ^ (∑ i ∈ E, l i) := by
    rw [prod_congr rfl (fun i _ => qf_eq_rR (d := d) (a := a) (b := b) (l i)), prod_div_distrib,
      prod_mul_distrib, prod_pow_eq_pow_sum,
      Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
  -- the natural-number inequality
  have hnat := tuple_factorial_le n (j - n) l hl hm hmax
  rw [Nat.sub_add_cancel hnj] at hnat
  have hreal : (((l m)! : ℕ) : ℝ) * P * ((n ! : ℕ) : ℝ) ≤ ((j ! : ℕ) : ℝ) := by
    rw [hP]; exact_mod_cast hnat
  have hlm : l m ≤ j := by
    have := single_le_sum (f := l) (fun i _ => Nat.zero_le _) hm
    omega
  have hA : ((l m : ℝ) + 1) ^ (a / 2) ≤ ((j : ℝ) + 1) ^ (a / 2) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hlm 1) (by positivity)
  have hF : ((((l m)! : ℕ) : ℝ) * P) ^ d ≤ (((j ! : ℕ) : ℝ)) ^ d / (((n ! : ℕ) : ℝ)) ^ d := by
    have hn0 : (0 : ℝ) < (((n ! : ℕ) : ℝ)) ^ d := by positivity
    rw [le_div_iff₀ hn0, ← Real.mul_rpow (mul_nonneg (by positivity) hPnn) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hreal hd
  have hbpow : b ^ j = b ^ n * b ^ (j - n) := by rw [← pow_add]; congr 1; omega
  calc ∏ i ∈ range (n + 1), qf d a b (l i)
      = PE * ((((l m)! : ℕ) : ℝ) * P) ^ d * ((l m : ℝ) + 1) ^ (a / 2) / b ^ (j - n) := by
        rw [← mul_prod_erase _ _ hm, hE, Real.mul_rpow (by positivity) hPnn, ← hsum, pow_add]
        unfold qf
        have : (0 : ℝ) < b ^ l m := by positivity
        have : (0 : ℝ) < b ^ (∑ i ∈ E, l i) := by positivity
        field_simp
    _ ≤ PE * ((((j ! : ℕ) : ℝ)) ^ d / (((n ! : ℕ) : ℝ)) ^ d) * ((j : ℝ) + 1) ^ (a / 2) /
          b ^ (j - n) := by gcongr
    _ = b ^ n / ((n ! : ℕ) : ℝ) ^ d * PE * qf d a b j := by
        unfold qf
        rw [hbpow]
        have : (0 : ℝ) < b ^ n := by positivity
        have : (0 : ℝ) < b ^ (j - n) := by positivity
        have : (0 : ℝ) < (((n ! : ℕ) : ℝ)) ^ d := by positivity
        field_simp

/-- The normalized sequence `z_k = √w_k y_k = y_k / (k! q_k)`. -/
def zR (d a b : ℝ) (y : ℕ → ℝ) (k : ℕ) : ℝ := y k / (((k ! : ℕ) : ℝ) * qf d a b k)

theorem zR_nonneg {d a b : ℝ} (hb : 0 < b) {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (k : ℕ) :
    0 ≤ zR d a b y k := by
  unfold zR; have := qf_pos (d := d) (a := a) hb k; exact div_nonneg (hy k) (by positivity)

theorem y_div_factorial {d a b : ℝ} (hb : 0 < b) (y : ℕ → ℝ) (k : ℕ) :
    y k / ((k ! : ℕ) : ℝ) = qf d a b k * zR d a b y k := by
  unfold zR
  have := qf_pos (d := d) (a := a) hb k
  have : (0 : ℝ) < ((k ! : ℕ) : ℝ) := by positivity
  field_simp

/-- `ℓ²` and `ℓ¹` sequences as `ℝ≥0` coefficient sequences. -/
def zN (d a b : ℝ) (y : ℕ → ℝ) (k : ℕ) : ℝ≥0 := (zR d a b y k).toNNReal

def cN (d a b : ℝ) (y : ℕ → ℝ) (k : ℕ) : ℝ≥0 := (rR d a k * zR d a b y k).toNNReal

/-- The degree-`n` contribution, normalized, is bounded by `(n+1) b^n/(n!)^d` times the
coefficient of the convolution `Φ_n`. -/
theorem degree_bound {d a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hd : 0 ≤ d) {y : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) {n j : ℕ} (hnj : n ≤ j) :
    (1 / qf d a b j) * ∑ l ∈ finsuppAntidiag (range (n + 1)) (j - n),
        ∏ i ∈ range (n + 1), y (l i) / ((l i)! : ℝ) ≤
      ((n : ℝ) + 1) * b ^ n / ((n ! : ℕ) : ℝ) ^ (d) *
        ((coeff j (Φ (cN d a b y) (zN d a b y) n) : ℝ≥0) : ℝ) := by
  set s := range (n + 1)
  set K : ℝ := b ^ n / ((n ! : ℕ) : ℝ) ^ (d)
  have hK : 0 ≤ K := by positivity
  have hqj := qf_pos (d := d) (a := a) hb j
  have hz := zR_nonneg (d := d) (a := a) hb hy
  -- the symmetrized convolution term
  set T : (ℕ →₀ ℕ) → ℕ → ℝ := fun l m' =>
    zR d a b y (l m') * ∏ i ∈ s.erase m', rR d a (l i) * zR d a b y (l i)
  have hT : ∀ l m', 0 ≤ T l m' := fun l m' =>
    mul_nonneg (hz _) (prod_nonneg fun i _ => mul_nonneg (rR_nonneg _ _ _) (hz _))
  have hterm : ∀ l ∈ finsuppAntidiag s (j - n),
      (1 / qf d a b j) * ∏ i ∈ s, y (l i) / ((l i)! : ℝ) ≤ K * ∑ m' ∈ s, T l m' := by
    intro l hl
    have hl' : ∑ i ∈ s, l i = j - n := (mem_finsuppAntidiag.mp hl).1
    obtain ⟨m, hm, hmax⟩ := exists_max_image s (fun i => l i) ⟨0, by simp [s]⟩
    have hprod : ∏ i ∈ s, y (l i) / ((l i)! : ℝ) =
        (∏ i ∈ s, qf d a b (l i)) * ∏ i ∈ s, zR d a b y (l i) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => y_div_factorial hb y (l i)
    have hzs : (∏ i ∈ s.erase m, rR d a (l i)) * ∏ i ∈ s, zR d a b y (l i) = T l m := by
      simp only [T]
      rw [← mul_prod_erase s _ hm, prod_mul_distrib]
      ring
    have hq := prod_qf_le hb ha hd hnj (fun i => l i) hl' hm hmax
    calc (1 / qf d a b j) * ∏ i ∈ s, y (l i) / ((l i)! : ℝ)
        = (∏ i ∈ s, qf d a b (l i)) / qf d a b j * ∏ i ∈ s, zR d a b y (l i) := by
          rw [hprod]; field_simp
      _ ≤ (K * (∏ i ∈ s.erase m, rR d a (l i)) * qf d a b j) / qf d a b j *
            ∏ i ∈ s, zR d a b y (l i) := by
          gcongr
          exact prod_nonneg fun i _ => hz _
      _ = K * T l m := by rw [← hzs]; field_simp
      _ ≤ K * ∑ m' ∈ s, T l m' := by
          gcongr
          exact single_le_sum (fun i _ => hT l i) hm
  have hcoeff : ∀ m' ∈ s, ∑ l ∈ finsuppAntidiag s (j - n), T l m' =
      ((coeff j (Φ (cN d a b y) (zN d a b y) n) : ℝ≥0) : ℝ) := by
    intro m' hm'
    rw [coeff_Φ _ _ hnj hm']
    push_cast
    refine sum_congr rfl fun l _ => ?_
    simp only [T, zN, cN, Real.coe_toNNReal _ (hz _),
      Real.coe_toNNReal _ (mul_nonneg (rR_nonneg _ _ _) (hz _))]
    rfl
  calc (1 / qf d a b j) * ∑ l ∈ finsuppAntidiag s (j - n), ∏ i ∈ s, y (l i) / ((l i)! : ℝ)
      = ∑ l ∈ finsuppAntidiag s (j - n), (1 / qf d a b j) * ∏ i ∈ s, y (l i) / ((l i)! : ℝ) := by
        rw [mul_sum]
    _ ≤ ∑ l ∈ finsuppAntidiag s (j - n), K * ∑ m' ∈ s, T l m' := sum_le_sum hterm
    _ = K * ∑ m' ∈ s, ∑ l ∈ finsuppAntidiag s (j - n), T l m' := by
        rw [← mul_sum, sum_comm]
    _ = K * ∑ m' ∈ s, ((coeff j (Φ (cN d a b y) (zN d a b y) n) : ℝ≥0) : ℝ) := by
        rw [sum_congr rfl hcoeff]
    _ = ((n : ℝ) + 1) * b ^ n / ((n ! : ℕ) : ℝ) ^ (d) *
          ((coeff j (Φ (cN d a b y) (zN d a b y) n) : ℝ≥0) : ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        simp only [K]
        push_cast
        ring

/-! ### Extended-real inequalities -/

open Filter Topology

theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem le_sq_of_rpow_half_le {x B : ℝ≥0∞} (h : x ^ (1 / 2 : ℝ) ≤ B) : x ≤ B ^ 2 := by
  rw [← rpow_half_sq x]; gcongr

theorem rpow_half_le_of_le_sq {x B : ℝ≥0∞} (h : x ≤ B ^ 2) : x ^ (1 / 2 : ℝ) ≤ B :=
  (ENNReal.rpow_le_rpow h (by norm_num)).trans (le_of_eq (sq_rpow_half B))

/-- Cauchy–Schwarz for nonnegative extended series. -/
theorem tsum_mul_le_sqrt (f g : ℕ → ℝ≥0∞) :
    ∑' k, f k * g k ≤ (∑' k, f k ^ 2) ^ (1 / 2 : ℝ) * (∑' k, g k ^ 2) ^ (1 / 2 : ℝ) := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  refine (ENNReal.inner_le_Lp_mul_Lq (s := range N) (f := f) (g := g)
    Real.HolderConjugate.two_two).trans ?_
  simp only [ENNReal.rpow_two]
  gcongr <;> exact ENNReal.sum_le_tsum _

/-- Minkowski's inequality for a finite family of finite `ℓ²` sums. -/
theorem minkowski_finset (T J : Finset ℕ) (V : ℕ → ℕ → ℝ≥0∞) :
    (∑ j ∈ J, (∑ n ∈ T, V n j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ∑ n ∈ T, (∑ j ∈ J, V n j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos]
  | insert i T hi ih =>
    simp only [sum_insert hi]
    exact (ENNReal.Lp_add_le (s := J) (f := V i) (g := fun j => ∑ n ∈ T, V n j)
      (by norm_num)).trans (add_le_add le_rfl ih)

/-! ### The majorant `G_d` -/

theorem inverseMajorant_mono (d : ℝ) {s t : ℝ≥0} (h : s ≤ t) :
    inverseMajorant d s ≤ inverseMajorant d t := by
  refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
  have : (s : ℝ) ≤ t := by exact_mod_cast h
  gcongr

theorem one_le_inverseMajorant (d : ℝ) (t : ℝ≥0) : 1 ≤ inverseMajorant d t := by
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
  simp

/-- `G_d` is finite at every finite nonnegative argument (ratio test). -/
theorem inverseMajorant_ne_top {d : ℝ} (hd : 0 < d) (t : ℝ≥0) : inverseMajorant d t ≠ ⊤ := by
  unfold inverseMajorant
  set f : ℕ → ℝ := fun k => ((k : ℝ) + 1) * (t : ℝ) ^ k / (k.factorial : ℝ) ^ d with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  suffices hs : Summable f by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hs]; exact ENNReal.ofReal_ne_top
  rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with ht | ht
  · subst ht
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [f, hk0]
  · have htr : (0 : ℝ) < t := by exact_mod_cast ht
    refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
      (Eventually.of_forall fun k => (by positivity : 0 < f k).ne') ?_
    have hratio : ∀ k : ℕ, ‖f (k + 1)‖ / ‖f k‖ =
        (t : ℝ) * (1 + 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) ^ (-d) := by
      intro k
      rw [Real.norm_of_nonneg (hf0 _), Real.norm_of_nonneg (hf0 _)]
      simp only [f, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]
      have : (0 : ℝ) < (k.factorial : ℝ) ^ d := by positivity
      have : (0 : ℝ) < ((k : ℝ) + 1) ^ d := by positivity
      field_simp
      ring
    simp_rw [hratio]
    have h1 : Tendsto (fun k : ℕ => 1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (-d)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hd).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds.mul h1).mul h2

/-- The constant `∑_k (k+1)^a (2^d θ)^{-2k}` is finite when `2^d θ > 1`. -/
theorem K_ne_top {d a θ : ℝ} (hθ0 : 0 < θ) (h : 1 < (2 : ℝ) ^ d * θ) :
    ∑' k, ENNReal.ofReal (rR d a k * θ⁻¹ ^ k) ^ 2 ≠ ⊤ := by
  set ρ : ℝ := (((2 : ℝ) ^ d * θ)⁻¹) ^ 2 with hρ
  have hpos : 0 < (2 : ℝ) ^ d * θ := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := pow_lt_one₀ (inv_nonneg.mpr hpos.le) (inv_lt_one_of_one_lt₀ h) two_ne_zero
  have hf : ∀ k : ℕ, (rR d a k * θ⁻¹ ^ k) ^ 2 = ((k : ℝ) + 1) ^ a * ρ ^ k := by
    intro k
    have h2 : (((k : ℝ) + 1) ^ (a / 2)) ^ 2 = ((k : ℝ) + 1) ^ a := by
      rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; push_cast; ring
    unfold rR
    rw [← h2, hρ]
    ring
  have hN : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (⌈a⌉₊) * ρ ^ k := by
    have h0 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) ⌈a⌉₊ (r := ρ)
      (by rwa [Real.norm_of_nonneg hρ0.le])
    have h1 := ((summable_nat_add_iff 1).mpr h0).mul_left ρ⁻¹
    refine h1.congr fun k => ?_
    push_cast
    rw [pow_succ]
    field_simp
  have hs : Summable fun k : ℕ => ((k : ℝ) + 1) ^ a * ρ ^ k := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hN
    gcongr
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      (Nat.le_ceil a)
  have hnn : ∀ k : ℕ, 0 ≤ rR d a k * θ⁻¹ ^ k :=
    fun k => mul_nonneg (rR_nonneg d a k) (pow_nonneg (inv_nonneg.mpr hθ0.le) k)
  simp_rw [← ENNReal.ofReal_pow (hnn _), hf]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  exact ENNReal.ofReal_ne_top

/-! ### The pointwise sequence estimate -/

/-- The damped Riccati square sum of a nonnegative sequence (the shape of `riccatiNormSq`). -/
def rsq (p a b θ : ℝ) (y : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, weight p a b j * ENNReal.ofReal (θ ^ (2 * j)) * ENNReal.ofReal (y j ^ 2)

theorem weight_eq_sq {p a b : ℝ} (j : ℕ) :
    weight p a b j = ENNReal.ofReal ((1 / (((j ! : ℕ) : ℝ) * qf (p / 2 - 1) a b j)) ^ 2) := by
  unfold weight
  congr 1
  have hx : (0 : ℝ) < ((j ! : ℕ) : ℝ) := by positivity
  have h1 : (((j ! : ℕ) : ℝ) ^ (p / 2 - 1)) ^ 2 * ((j ! : ℕ) : ℝ) ^ 2 = ((j ! : ℕ) : ℝ) ^ p := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_natCast (((j ! : ℕ) : ℝ)) 2,
      ← Real.rpow_add hx]
    congr 1; push_cast; ring
  have h2 : (((j : ℝ) + 1) ^ (a / 2)) ^ 2 = ((j : ℝ) + 1) ^ a := by
    rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; push_cast; ring
  rw [← h1, ← h2]
  unfold qf
  simp only [div_eq_mul_inv, mul_inv, inv_inv, one_mul]
  ring

theorem weight_term {p a b θ : ℝ} (hb : 0 < b) (hθ : 0 ≤ θ) {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k)
    (k : ℕ) :
    weight p a b k * ENNReal.ofReal (θ ^ (2 * k)) * ENNReal.ofReal (y k ^ 2) =
      ENNReal.ofReal (θ ^ k * zR (p / 2 - 1) a b y k) ^ 2 := by
  have hq := qf_pos (d := p / 2 - 1) (a := a) hb k
  rw [weight_eq_sq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (mul_nonneg (pow_nonneg hθ k) (zR_nonneg hb hy k))]
  congr 1
  unfold zR
  ring

theorem weight_A {p a b : ℝ} (hb : 0 < b) {A : ℝ} (hA : 0 ≤ A) (j : ℕ) :
    weight p a b j * ENNReal.ofReal (A ^ 2) =
      ENNReal.ofReal (1 / (((j ! : ℕ) : ℝ) * qf (p / 2 - 1) a b j) * A) ^ 2 := by
  have hq := qf_pos (d := p / 2 - 1) (a := a) hb j
  rw [weight_eq_sq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (mul_nonneg (by positivity) hA)]
  congr 1
  ring

/-- **Factorial sequence estimate** (source: "The factorial sequence estimate"): for a nonnegative
sequence `y` (later `y_k = |p_{k+1}(x)|`) and a nonnegative `A` (later `A_j = |v^{(j)}(x)|`)
majorized by the coefficientwise inverse estimate, the weighted `ℓ²` norm of `A` is at most
`R_1 G_{p/2-1}(C R_θ)`, with `C` depending only on `p, a, b, θ`. -/
theorem sequence_inverse_bound {p a b θ : ℝ} (hp : 2 < p) (ha : 0 ≤ a) (hb : 0 < b)
    (hθ : (2 : ℝ) ^ (-(p / 2 - 1)) < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (y A : ℕ → ℝ), (∀ k, 0 ≤ y k) → (∀ j, 0 ≤ A j) →
      (∀ j, A j ≤ (j ! : ℝ) * ∑ n ∈ range (j + 1),
        ∑ l ∈ finsuppAntidiag (range (n + 1)) (j - n),
          ∏ i ∈ range (n + 1), y (l i) / ((l i)! : ℝ)) →
      rsq p a b 1 y < ⊤ →
      (∑' j : ℕ, weight p a b j * ENNReal.ofReal (A j ^ 2)) ^ (1 / 2 : ℝ) ≤
        rsq p a b 1 y ^ (1 / 2 : ℝ) *
          inverseMajorant (p / 2 - 1) (C * (rsq p a b θ y ^ (1 / 2 : ℝ)).toNNReal) := by
  set d := p / 2 - 1 with hd_def
  have hd : 0 < d := by rw [hd_def]; linarith
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hθ0 : 0 < θ := lt_trans (by positivity) hθ
  have hθ' : 1 < (2 : ℝ) ^ d * θ := by
    rw [Real.rpow_neg (by norm_num)] at hθ
    calc (1 : ℝ) = (2 : ℝ) ^ d * ((2 : ℝ) ^ d)⁻¹ := (mul_inv_cancel₀ h2d.ne').symm
      _ < (2 : ℝ) ^ d * θ := mul_lt_mul_of_pos_left hθ h2d
  set K2 := ∑' k, ENNReal.ofReal (rR d a k * θ⁻¹ ^ k) ^ 2 with hK2
  have hK2top : K2 ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (K_ne_top hθ0 hθ')
  set Kc : ℝ≥0 := (K2 ^ (1 / 2 : ℝ)).toNNReal with hKc_def
  have hKc : K2 ^ (1 / 2 : ℝ) = Kc := (ENNReal.coe_toNNReal hK2top).symm
  refine ⟨b.toNNReal * (Kc + 1), mul_pos (Real.toNNReal_pos.mpr hb) (by positivity), ?_⟩
  intro y A hy hA0 hA hR1
  set z := zN d a b y
  set c := cN d a b y
  set R1h := rsq p a b 1 y ^ (1 / 2 : ℝ)
  set Rθh := rsq p a b θ y ^ (1 / 2 : ℝ)
  -- `‖z‖₂² = R_1²` and `‖c‖₁ ≤ K R_θ`
  have hz2 : ∑' k, (z k : ℝ≥0∞) ^ 2 = rsq p a b 1 y := by
    unfold rsq
    congr 1; funext k
    rw [weight_term hb zero_le_one hy k, one_pow, one_mul]
    rfl
  have hRθ : ∑' k, ENNReal.ofReal (θ ^ k * zR d a b y k) ^ 2 = rsq p a b θ y := by
    unfold rsq
    congr 1; funext k
    rw [weight_term hb hθ0.le hy k]
  have hc1 : ∑' k, (c k : ℝ≥0∞) ≤ Kc * Rθh := by
    have hsplit : ∀ k, (c k : ℝ≥0∞) =
        ENNReal.ofReal (rR d a k * θ⁻¹ ^ k) * ENNReal.ofReal (θ ^ k * zR d a b y k) := by
      intro k
      rw [← ENNReal.ofReal_mul (mul_nonneg (rR_nonneg d a k)
        (pow_nonneg (inv_nonneg.mpr hθ0.le) k))]
      show ENNReal.ofReal (rR d a k * zR d a b y k) = _
      congr 1
      rw [inv_pow]
      field_simp
    simp_rw [hsplit]
    refine (tsum_mul_le_sqrt _ _).trans (le_of_eq ?_)
    rw [hRθ, ← hKc]
  have hRθle : rsq p a b θ y ≤ rsq p a b 1 y := by
    refine ENNReal.tsum_le_tsum fun k => ?_
    gcongr
  have hRθh_top : Rθh ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (lt_of_le_of_lt hRθle hR1).ne
  -- the real per-output bound
  have hreal : ∀ j, 1 / (((j ! : ℕ) : ℝ) * qf d a b j) * A j ≤
      ∑ n ∈ range (j + 1), ((n : ℝ) + 1) * b ^ n / ((n ! : ℕ) : ℝ) ^ d *
        ((coeff j (Φ c z n) : ℝ≥0) : ℝ) := by
    intro j
    have hq := qf_pos (d := d) (a := a) hb j
    have hx : (0 : ℝ) < ((j ! : ℕ) : ℝ) := by positivity
    calc 1 / (((j ! : ℕ) : ℝ) * qf d a b j) * A j
        ≤ 1 / (((j ! : ℕ) : ℝ) * qf d a b j) * ((j ! : ℝ) * ∑ n ∈ range (j + 1),
          ∑ l ∈ finsuppAntidiag (range (n + 1)) (j - n),
            ∏ i ∈ range (n + 1), y (l i) / ((l i)! : ℝ)) :=
          mul_le_mul_of_nonneg_left (hA j) (by positivity)
      _ = ∑ n ∈ range (j + 1), (1 / qf d a b j) *
          ∑ l ∈ finsuppAntidiag (range (n + 1)) (j - n),
            ∏ i ∈ range (n + 1), y (l i) / ((l i)! : ℝ) := by
          rw [← mul_sum]
          field_simp
      _ ≤ _ := sum_le_sum fun n hn =>
          degree_bound hb ha hd.le hy (Nat.lt_succ_iff.mp (mem_range.mp hn))
  set α : ℕ → ℝ := fun n => ((n : ℝ) + 1) * b ^ n / ((n ! : ℕ) : ℝ) ^ d with hα_def
  have hα0 : ∀ n, 0 ≤ α n := fun n => by positivity
  set V : ℕ → ℕ → ℝ≥0∞ := fun n j =>
    ENNReal.ofReal (α n) * ((coeff j (Φ c z n) : ℝ≥0) : ℝ≥0∞) with hV
  have hVj : ∀ j, ENNReal.ofReal (1 / (((j ! : ℕ) : ℝ) * qf d a b j) * A j) ≤
      ∑ n ∈ range (j + 1), V n j := by
    intro j
    refine (ENNReal.ofReal_le_ofReal (hreal j)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => mul_nonneg (hα0 n) (NNReal.coe_nonneg _))]
    refine sum_congr rfl fun n _ => ?_
    rw [ENNReal.ofReal_mul (hα0 n), ENNReal.ofReal_coe_nnreal]
  set B : ℝ≥0∞ := ∑' n, ENNReal.ofReal (α n) * (∑' k, (c k : ℝ≥0∞)) ^ n * R1h with hB
  have hpart : ∀ J, ∑ j ∈ range J, weight p a b j * ENNReal.ofReal (A j ^ 2) ≤ B ^ 2 := by
    intro J
    have h1 : ∑ j ∈ range J, weight p a b j * ENNReal.ofReal (A j ^ 2) ≤
        ∑ j ∈ range J, (∑ n ∈ range J, V n j) ^ (2 : ℝ) := by
      refine sum_le_sum fun j hj => ?_
      rw [weight_A hb (hA0 j) j, ENNReal.rpow_two]
      gcongr
      refine (hVj j).trans (sum_le_sum_of_subset (range_subset_range.mpr ?_))
      exact Nat.succ_le_of_lt (mem_range.mp hj)
    have h3 : ∀ n ∈ range J, (∑ j ∈ range J, V n j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (α n) * (∑' k, (c k : ℝ≥0∞)) ^ n * R1h := by
      intro n _
      apply rpow_half_le_of_le_sq
      calc ∑ j ∈ range J, V n j ^ (2 : ℝ) ≤ ∑' j, V n j ^ 2 := by
            simp_rw [ENNReal.rpow_two]; exact ENNReal.sum_le_tsum _
        _ = ENNReal.ofReal (α n) ^ 2 * N2 (Φ c z n) := by
            simp_rw [hV, mul_pow]; rw [ENNReal.tsum_mul_left]; rfl
        _ ≤ ENNReal.ofReal (α n) ^ 2 *
            ((∑' k, (c k : ℝ≥0∞)) ^ (2 * n) * ∑' k, (z k : ℝ≥0∞) ^ 2) := by
            gcongr; exact N2_Φ_le c z n
        _ = (ENNReal.ofReal (α n) * (∑' k, (c k : ℝ≥0∞)) ^ n * R1h) ^ 2 := by
            rw [hz2, ← rpow_half_sq (rsq p a b 1 y)]
            ring
    have h4 : ∑ n ∈ range J, (∑ j ∈ range J, V n j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ B :=
      (sum_le_sum h3).trans (ENNReal.sum_le_tsum _)
    exact h1.trans (le_sq_of_rpow_half_le ((minkowski_finset _ _ V).trans h4))
  have htsum := ENNReal.tsum_le_of_sum_range_le hpart
  refine (rpow_half_le_of_le_sq htsum).trans ?_
  -- `B ≤ R_1 G_d(C R_θ)`
  rw [hB, ENNReal.tsum_mul_right, mul_comm]
  gcongr
  unfold inverseMajorant
  refine ENNReal.tsum_le_tsum fun n => ?_
  set t : ℝ≥0 := b.toNNReal * (Kc + 1) * Rθh.toNNReal
  have hαe : ENNReal.ofReal (α n) =
      ENNReal.ofReal (((n : ℝ) + 1) / ((n ! : ℕ) : ℝ) ^ d) * ENNReal.ofReal b ^ n := by
    rw [← ENNReal.ofReal_pow hb.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [hα_def]; ring
  have hGe : ENNReal.ofReal (((n : ℝ) + 1) * (t : ℝ) ^ n / (n.factorial : ℝ) ^ d) =
      ENNReal.ofReal (((n : ℝ) + 1) / ((n ! : ℕ) : ℝ) ^ d) * (t : ℝ≥0∞) ^ n := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hαe, hGe, mul_assoc, ← mul_pow]
  gcongr
  calc ENNReal.ofReal b * ∑' k, (c k : ℝ≥0∞) ≤ ENNReal.ofReal b * ((Kc + 1 : ℝ≥0) * Rθh) := by
        gcongr
        refine hc1.trans ?_
        gcongr
        exact_mod_cast le_self_add
    _ = (t : ℝ≥0∞) := by
        simp only [t, ENNReal.coe_mul, ENNReal.coe_toNNReal hRθh_top]
        rw [mul_assoc]
        rfl

end

end NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse
