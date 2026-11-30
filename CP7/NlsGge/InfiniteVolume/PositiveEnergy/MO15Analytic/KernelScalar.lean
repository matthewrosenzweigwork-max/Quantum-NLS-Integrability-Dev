import NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic.HierarchyDerivative

set_option autoImplicit false

/-!
# MO-15, block W3c (scalar part): the hierarchy-summed inserted-word kernel

Source: `proof:MO-15`, paragraph "Normalization by the input norms".  The hierarchy-summed
inserted-word bound
`K_{J,k}(H) = ∑_{j>J, j≥k} a_j 16^k C(2j−k,k) H^{2j−2k}`
is estimated
* for `H ≥ 1` by `C^{k+1}/k! · F(H) H^{−k(2−ρ)}` (W3a + `IN-SYMBOL-ESTIMATES` (3)), and then by the
  two-sided bound (1) `F(H) ≤ C (1+bH)^{−(p−1)/p} e^{p b^ρ H^ρ}`;
* for `0 ≤ H ≤ 1` by `C^{k+1}/k!` (source: `≤ 16^k B ∑_{j≥k} (4b²)^j/(j!)^p ≤ C^{k+1}/(k!)^p`;
  here via `(j!)^p ≥ j!·k!`, which gives the weaker `1/k!` used downstream);
* monotonically in `H`, and for fixed `k`, `R` its hierarchy tail tends to zero as `J → ∞`.
-/

noncomputable section
open NlsGge.Signed Finset Filter Topology

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic

/-- The hierarchy-summed inserted-word bound `K_{J,k}(H)`. -/
def hierKernel (a : ℕ → ℝ) (J k : ℕ) (H : ℝ) : ℝ :=
  ∑' j : ℕ, if J < j ∧ k ≤ j then
    a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)) else 0

theorem hierKernel_term_nonneg {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (J k : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (j : ℕ) : 0 ≤ (if J < j ∧ k ≤ j then
      a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)) else 0) := by
  split_ifs
  · exact mul_nonneg (ha0 j) (by positivity)
  · exact le_rfl

theorem hierKernel_nonneg {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (J k : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    0 ≤ hierKernel a J k H :=
  tsum_nonneg (hierKernel_term_nonneg ha0 J k hH)

/-- Termwise domination for `0 ≤ H ≤ 1`. -/
theorem hierKernel_term_le_small {p b B : ℝ} (hp : 2 < p) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) (J k : ℕ) {H : ℝ} (hH0 : 0 ≤ H)
    (hH1 : H ≤ 1) (j : ℕ) :
    (if J < j ∧ k ≤ j then
      a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)) else 0) ≤
      B * 16 ^ k / (k.factorial : ℝ) * ((4 * b ^ 2) ^ j / (j.factorial : ℝ)) := by
  have hB : 0 ≤ B := by
    have h := ha 0
    rw [factorialWeight_zero, mul_one] at h
    linarith [h.1, h.2]
  have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hj0 : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have hrhs : 0 ≤ B * 16 ^ k / (k.factorial : ℝ) * ((4 * b ^ 2) ^ j / (j.factorial : ℝ)) := by
    positivity
  split_ifs with hj
  swap
  · exact hrhs
  obtain ⟨-, hkj⟩ := hj
  obtain ⟨ha0, haB⟩ := ha j
  have hch : ((2 * j - k).choose k : ℝ) ≤ 4 ^ j := by
    have h1 : (2 * j - k).choose k ≤ 2 ^ (2 * j - k) := Nat.choose_le_two_pow _ _
    have h2 : 2 ^ (2 * j - k) ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (2 : ℕ) ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
    exact_mod_cast (h1.trans h2).trans h3.le
  have hHp : H ^ (2 * j - 2 * k) ≤ 1 := pow_le_one₀ hH0 hH1
  have hfac : (j.factorial : ℝ) * k.factorial ≤ (j.factorial : ℝ) ^ p := by
    have h1 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast j.factorial_pos
    have h2 : (j.factorial : ℝ) ^ (2 : ℝ) ≤ (j.factorial : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le h1 hp.le
    have h3 : (k.factorial : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_le hkj
    rw [Real.rpow_two] at h2
    nlinarith
  have hw : a j ≤ B * (b ^ (2 * j) / ((j.factorial : ℝ) ^ p)) := haB
  have hjp : 0 < (j.factorial : ℝ) ^ p := Real.rpow_pos_of_pos hj0 p
  calc a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k))
      ≤ (B * (b ^ (2 * j) / ((j.factorial : ℝ) ^ p))) * (16 ^ k * 4 ^ j * 1) := by
        gcongr
        exact le_trans ha0 hw
    _ = B * 16 ^ k * (4 * b ^ 2) ^ j / ((j.factorial : ℝ) ^ p) := by
        rw [mul_pow, pow_mul]; ring
    _ ≤ B * 16 ^ k * (4 * b ^ 2) ^ j / ((j.factorial : ℝ) * k.factorial) := by
        gcongr
    _ = B * 16 ^ k / (k.factorial : ℝ) * ((4 * b ^ 2) ^ j / (j.factorial : ℝ)) := by
        field_simp

/-- `K_{J,k}(H) ≤ D^{k+1}/k!` for `0 ≤ H ≤ 1`, with `D` depending only on `p, b, B`. -/
theorem hierKernel_le_small {p b B : ℝ} (hp : 2 < p) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ a : ℕ → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) →
      ∀ (J k : ℕ) (H : ℝ), 0 ≤ H → H ≤ 1 →
        Summable (fun j : ℕ => if J < j ∧ k ≤ j then
          a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)) else 0) ∧
        hierKernel a J k H ≤ D ^ (k + 1) / (k.factorial : ℝ) := by
  set E : ℝ := max 1 (B * Real.exp (4 * b ^ 2)) with hE
  refine ⟨16 * E, by have : (1 : ℝ) ≤ E := le_max_left _ _; linarith, fun a ha J k H hH0 hH1 => ?_⟩
  have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hgs : Summable (fun j : ℕ => B * 16 ^ k / (k.factorial : ℝ) *
      ((4 * b ^ 2) ^ j / (j.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hle := hierKernel_term_le_small hp ha J k hH0 hH1
  have hs := hgs.of_nonneg_of_le (hierKernel_term_nonneg (fun j => (ha j).1) J k hH0) hle
  refine ⟨hs, ?_⟩
  have hB : 0 ≤ B := by
    have h := ha 0
    rw [factorialWeight_zero, mul_one] at h
    linarith [h.1, h.2]
  have hexp : ∑' j : ℕ, (4 * b ^ 2) ^ j / (j.factorial : ℝ) ≤ Real.exp (4 * b ^ 2) :=
    Real.tsum_le_of_sum_range_le (fun j => by positivity)
      (fun n => Real.sum_le_exp_of_nonneg (by positivity) n)
  calc hierKernel a J k H
      ≤ ∑' j : ℕ, B * 16 ^ k / (k.factorial : ℝ) * ((4 * b ^ 2) ^ j / (j.factorial : ℝ)) :=
        hs.tsum_le_tsum hle hgs
    _ = B * 16 ^ k / (k.factorial : ℝ) * ∑' j : ℕ, (4 * b ^ 2) ^ j / (j.factorial : ℝ) :=
        tsum_mul_left
    _ ≤ B * 16 ^ k / (k.factorial : ℝ) * Real.exp (4 * b ^ 2) := by gcongr
    _ = 16 ^ k * (B * Real.exp (4 * b ^ 2)) / (k.factorial : ℝ) := by ring
    _ ≤ (16 * E) ^ (k + 1) / (k.factorial : ℝ) := by
        gcongr
        have h1 : (1 : ℝ) ≤ E := le_max_left _ _
        have h2 : B * Real.exp (4 * b ^ 2) ≤ E := le_max_right _ _
        calc (16 : ℝ) ^ k * (B * Real.exp (4 * b ^ 2)) ≤ 16 ^ k * E := by gcongr
          _ = 16 ^ k * 1 * E * 1 := by ring
          _ ≤ 16 ^ k * E ^ k * E * 16 := by
              gcongr
              · exact one_le_pow₀ h1
              · norm_num
          _ = (16 * E) ^ (k + 1) := by ring

/-- Monotonicity in `H`. -/
theorem hierKernel_mono {p b B : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) (J k : ℕ) {H R : ℝ} (hH : 0 ≤ H)
    (hHR : H ≤ R) (hR : 0 < R) : hierKernel a J k H ≤ hierKernel a J k R := by
  obtain ⟨hsR, -⟩ := hierarchy_sum_le_deriv hp ha J k hR
  have hle : ∀ j : ℕ, (if J < j ∧ k ≤ j then
      a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)) else 0) ≤
      (if J < j ∧ k ≤ j then
      a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * R ^ (2 * j - 2 * k)) else 0) := by
    intro j
    split_ifs
    · gcongr
      exact (ha j).1
    · exact le_rfl
  exact (hsR.of_nonneg_of_le (hierKernel_term_nonneg (fun j => (ha j).1) J k hH) hle).tsum_le_tsum
    hle hsR

/-- For fixed `k` and `R > 0` the hierarchy tail `K_{J,k}(R)` tends to zero as `J → ∞`. -/
theorem hierKernel_tail_small {p b B : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) (k : ℕ) {R : ℝ} (hR : 0 < R)
    (ε : ℝ) (hε : 0 < ε) : ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → hierKernel a J k R ≤ ε := by
  set g : ℕ → ℝ := fun j => if k ≤ j then
    a j * (16 ^ k * ((2 * j - k).choose k : ℝ) * R ^ (2 * j - 2 * k)) else 0 with hg
  have hg0 : ∀ j, 0 ≤ g j := by
    intro j; simp only [hg]; split_ifs
    · exact mul_nonneg (ha j).1 (by positivity)
    · exact le_rfl
  obtain ⟨hs0, -⟩ := hierarchy_sum_le_deriv hp ha 0 k hR
  -- `g` is summable: it differs from the `J = 0` series only at `j = 0`
  have hgs : Summable g := by
    rw [← summable_nat_add_iff 1]
    rw [← summable_nat_add_iff 1] at hs0
    refine hs0.congr fun j => ?_
    simp only [hg]
    have : (0 : ℕ) < j + 1 := Nat.succ_pos j
    simp [this]
  have ht := tendsto_sum_nat_add g
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht) ε hε
  refine ⟨N, fun J hJ => ?_⟩
  have hshift : hierKernel a J k R = ∑' i : ℕ, g (i + (J + 1)) := by
    unfold hierKernel
    rw [← (hierarchy_sum_le_deriv hp ha J k hR).1.sum_add_tsum_nat_add (J + 1)]
    · have hz : ∑ i ∈ range (J + 1), (if J < i ∧ k ≤ i then
          a i * (16 ^ k * ((2 * i - k).choose k : ℝ) * R ^ (2 * i - 2 * k)) else 0) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        have : ¬ J < i := by rw [mem_range] at hi; omega
        simp [this]
      rw [hz, zero_add]
      refine tsum_congr fun i => ?_
      simp only [hg]
      have : J < i + (J + 1) := by omega
      simp [this]
  have h1 := hN (J + 1) (by omega)
  rw [Real.dist_eq, sub_zero] at h1
  rw [hshift]
  exact (le_abs_self _).trans h1.le

end NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
