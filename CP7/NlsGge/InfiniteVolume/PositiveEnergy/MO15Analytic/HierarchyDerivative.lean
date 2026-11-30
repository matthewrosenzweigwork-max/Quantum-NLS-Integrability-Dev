import NlsGge.Signed.SymbolEstimates

set_option autoImplicit false

/-!
# MO-15, block W3a: hierarchy sums of the inserted-word bound as derivatives of `A_{>J}`


"Normalization by the input norms", first display:
`∑_{j>J, j≥k} a_j 16^k C(2j−k,k) H^{2j−2k} ≤ 16^k/(k! H^k) · A_{>J}^{(k)}(H)`
(using `C(2j−k,k) ≤ C(2j,k)`), followed by the derivative estimate of `IN-SYMBOL-ESTIMATES` (3)
(`NlsGge.Signed.factorial_symbol_estimates`), here with the reference `S = F_{p,b}` (`η = 1`).
-/

noncomputable section
open NlsGge.Signed

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic

/-- The tail coefficients `a_{>J}` in the form used by `IN-SYMBOL-ESTIMATES` (3) (`m = J+1`). -/
def tailCoeff (a : ℕ → ℝ) (J : ℕ) : ℕ → ℝ := fun j => if J + 1 ≤ j then a j else 0

/-- Termwise: `C(2j−k,k) H^{2j−2k} ≤ (2j)_k H^{2j−k} / (k! H^k)` for `k ≤ j`, `H > 0`. -/
theorem choose_pow_le_descFactorial (j k : ℕ) (hkj : k ≤ j) {H : ℝ} (hH : 0 < H) :
    ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k) ≤
      ((k.factorial : ℝ) * H ^ k)⁻¹ * ((((2 * j).descFactorial k : ℕ) : ℝ) * H ^ (2 * j - k)) := by
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hHk : (0 : ℝ) < H ^ k := pow_pos hH k
  have hdesc : (((2 * j).descFactorial k : ℕ) : ℝ) = k.factorial * ((2 * j).choose k : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  have hch : ((2 * j - k).choose k : ℝ) ≤ ((2 * j).choose k : ℝ) := by
    exact_mod_cast Nat.choose_le_choose k (Nat.sub_le (2 * j) k)
  have hpow : H ^ (2 * j - k) = H ^ (2 * j - 2 * k) * H ^ k := by
    rw [← pow_add]; congr 1; omega
  rw [hdesc, hpow]
  have e : ((k.factorial : ℝ) * H ^ k)⁻¹ *
      (k.factorial * ((2 * j).choose k : ℝ) * (H ^ (2 * j - 2 * k) * H ^ k)) =
      ((2 * j).choose k : ℝ) * H ^ (2 * j - 2 * k) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hch (pow_nonneg hH.le _)

/-- W3a, series form: the tail of the inserted-word bound over the hierarchy is dominated by the
`k`-th derivative series of `A_{>J}` at `H`. -/
theorem hierarchy_sum_le_deriv {p b B : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) (J k : ℕ) {H : ℝ} (hH : 0 < H) :
    Summable (fun j : ℕ => if J < j ∧ k ≤ j then
        a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)) else 0) ∧
    ∑' j : ℕ, (if J < j ∧ k ≤ j then
        a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)) else 0) ≤
      16 ^ k * ((k.factorial : ℝ) * H ^ k)⁻¹ * evenSeriesDeriv (tailCoeff a J) k H := by
  have hta : ∀ j, 0 ≤ tailCoeff a J j ∧ tailCoeff a J j ≤ B * factorialWeight p b j := by
    intro j
    unfold tailCoeff
    split_ifs
    · exact ha j
    · exact ⟨le_rfl, le_trans (ha j).1 (ha j).2⟩
  have hsum := summable_term (tailCoeff a J) (abs_summable_of_bound hp hta) k H
  have hR : Summable (fun j : ℕ => 16 ^ k * ((k.factorial : ℝ) * H ^ k)⁻¹ *
      (tailCoeff a J j * (((2 * j).descFactorial k : ℕ) : ℝ) * H ^ (2 * j - k))) :=
    hsum.mul_left _
  have hle : ∀ j : ℕ, (if J < j ∧ k ≤ j then
        a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)) else 0) ≤
      16 ^ k * ((k.factorial : ℝ) * H ^ k)⁻¹ *
        (tailCoeff a J j * (((2 * j).descFactorial k : ℕ) : ℝ) * H ^ (2 * j - k)) := by
    intro j
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have hrhs : 0 ≤ 16 ^ k * ((k.factorial : ℝ) * H ^ k)⁻¹ *
        (tailCoeff a J j * (((2 * j).descFactorial k : ℕ) : ℝ) * H ^ (2 * j - k)) := by
      have := (hta j).1
      positivity
    split_ifs with h
    · have ht : tailCoeff a J j = a j := by
        unfold tailCoeff; split_ifs with h' <;> first | rfl | omega
      rw [ht]
      have h1 := choose_pow_le_descFactorial j k h.2 hH
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (ha j).1 (by positivity : (0:ℝ) ≤ 16 ^ k))
      calc a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k))
          = a j * 16 ^ k * (((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)) := by ring
        _ ≤ a j * 16 ^ k * (((k.factorial : ℝ) * H ^ k)⁻¹ *
              ((((2 * j).descFactorial k : ℕ) : ℝ) * H ^ (2 * j - k))) := h2
        _ = _ := by ring
    · exact hrhs
  have hL : Summable (fun j : ℕ => if J < j ∧ k ≤ j then
      a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)) else 0) := by
    refine hR.of_nonneg_of_le (fun j => ?_) hle
    split_ifs
    · have := (ha j).1; positivity
    · exact le_rfl
  refine ⟨hL, ?_⟩
  calc _ ≤ ∑' j : ℕ, 16 ^ k * ((k.factorial : ℝ) * H ^ k)⁻¹ *
        (tailCoeff a J j * (((2 * j).descFactorial k : ℕ) : ℝ) * H ^ (2 * j - k)) :=
        hL.tsum_le_tsum hle hR
    _ = _ := by rw [tsum_mul_left]; rfl

/-- W3a combined with `IN-SYMBOL-ESTIMATES` (3) (reference `S = F_{p,b}`): one constant `C ≥ 1`
(depending on `p, b, B`) such that for all `J`, `k ≥ 1`, `H > 0`
`∑_{j>J, j≥k} a_j 16^k C(2j−k,k) H^{2j−2k} ≤ 16^k/(k! H^k) · C^{k+1} F(H) max(1,H,k^{p/2})^{−k(1−2/p)}`. -/
theorem hierarchy_sum_le_symbol {p b B : ℝ} (hp : 2 < p) (hb : 0 < b) (hB : 0 < B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℕ → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) →
      ∀ (J k : ℕ), 1 ≤ k → ∀ H : ℝ, 0 < H →
        ∑' j : ℕ, (if J < j ∧ k ≤ j then
            a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)) else 0) ≤
          16 ^ k * ((k.factorial : ℝ) * H ^ k)⁻¹ *
            (C ^ (k + 1) * factorialSymbol p b H *
              (max (max 1 H) ((k : ℝ) ^ (p / 2))) ^ (-((k : ℝ) * (1 - 2 / p)))) := by
  obtain ⟨-, -, h3, -⟩ := factorial_symbol_estimates hp hb
  obtain ⟨C, hC1, hC⟩ := h3 B 1 hB one_pos
  refine ⟨C, hC1, fun a ha J k hk H hH => ?_⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨-, hbound⟩ := hC a (factorialSymbol p b) ha (fun r => by rw [one_mul])
  have hta : ∀ j, 0 ≤ tailCoeff a J j ∧ tailCoeff a J j ≤ B * factorialWeight p b j := by
    intro j
    unfold tailCoeff
    split_ifs
    · exact ha j
    · exact ⟨le_rfl, le_trans (ha j).1 (ha j).2⟩
  have hid : iteratedDeriv k (evenSeries (fun j => if J + 1 ≤ j then a j else 0)) H =
      evenSeriesDeriv (tailCoeff a J) k H := by
    have := iteratedDeriv_evenSeries (tailCoeff a J) (abs_summable_of_bound hp0 hta) k
    exact congrFun this H
  obtain ⟨-, hup⟩ := hbound (J + 1) k hk H hH.le
  rw [hid] at hup
  obtain ⟨-, hW⟩ := hierarchy_sum_le_deriv hp0 ha J k hH
  refine hW.trans (mul_le_mul_of_nonneg_left hup ?_)
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  positivity

end NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
