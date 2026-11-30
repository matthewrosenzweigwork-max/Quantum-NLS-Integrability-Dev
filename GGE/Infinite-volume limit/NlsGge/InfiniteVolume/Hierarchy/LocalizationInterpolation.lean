import Mathlib

/-! CP7 HI-14 (static): the abstract Young-chain interpolation behind
`‖g‖²_{H^{j-1}} ≤ η ‖∂^j g‖² + C_j (1+η^{-(j-1)}) ‖g‖²`: for a nonnegative sequence with
`a_m ≤ ½(ε a_{m+1} + a_{m-1}/ε)` (the integration-by-parts/log-convexity step), `∑_{m<j} a_m ≤ η a_j + C_j (1+η^{-(j-1)}) a_0`. -/
set_option autoImplicit false
namespace NlsGge.InfiniteVolume.Hierarchy

theorem young_chain_bound :
    ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℕ → ℝ, (∀ k, 0 ≤ a k) →
      (∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → a m ≤ (ε * a (m + 1) + a (m - 1) / ε) / 2) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        ∑ m ∈ Finset.range j, a m ≤ η * a j + C * (1 + (η⁻¹) ^ (j - 1)) * a 0 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨1, le_rfl, fun a ha hy η hη hη1 => ?_⟩
    simp only [Finset.sum_range_one, Nat.sub_self, pow_zero]
    nlinarith [ha 0, ha 1, mul_nonneg hη.le (ha 1)]
  | succ j hj ih =>
    obtain ⟨C, hC, hih⟩ := ih
    refine ⟨5 * 2 ^ j * C, ?_, fun a ha hy η hη hη1 => ?_⟩
    · have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    set ε : ℝ := η / 2 with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by linarith
    have hεη : 2 * ε = η := by rw [hε]; ring
    have hS := hih a ha hy ε hε0 hε1
    have hjm : (1 : ℕ) ≤ j := hj
    -- Young at m = j
    have hY := hy j hj ε hε0
    have hprev : a (j - 1) ≤ ∑ m ∈ Finset.range j, a m := by
      have : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
      exact Finset.single_le_sum (f := a) (fun k _ => ha k) this
    set D : ℝ := C * (1 + (ε⁻¹) ^ (j - 1)) * a 0 with hD
    have hD0 : 0 ≤ D := by rw [hD]; have := ha 0; positivity
    have h1 : a j ≤ ε * a (j + 1) + D / ε := by
      have h2 : a (j - 1) / ε ≤ a j + D / ε := by
        rw [div_le_iff₀ hε0]
        have : a (j - 1) ≤ ε * a j + D := hprev.trans hS
        have e : (a j + D / ε) * ε = ε * a j + D := by field_simp
        rw [e]; exact this
      have h3 : a j ≤ (ε * a (j + 1) + (a j + D / ε)) / 2 := hY.trans (by linarith)
      linarith
    -- sum bound
    have hsum : ∑ m ∈ Finset.range (j + 1), a m ≤ 2 * ε * a (j + 1) + D * (2 / ε + 1) := by
      rw [Finset.sum_range_succ]
      have hε2 : ε * a j ≤ a j := by nlinarith [ha j]
      have : ∑ m ∈ Finset.range j, a m + a j ≤ (ε * a j + D) + a j := by linarith
      have h4 : (ε * a j + D) + a j ≤ 2 * a j + D := by linarith
      have h5 : 2 * a j ≤ 2 * (ε * a (j + 1) + D / ε) := by linarith
      have h6 : D * (2 / ε + 1) = 2 * (D / ε) + D := by ring
      linarith
    -- convert to η
    rw [show (j + 1 - 1) = j from by omega]
    have hηi : 1 ≤ η⁻¹ := one_le_inv_iff₀.mpr ⟨hη, hη1⟩
    have hεi : ε⁻¹ = 2 * η⁻¹ := by rw [hε]; field_simp
    have hpow : (ε⁻¹) ^ (j - 1) = 2 ^ (j - 1) * (η⁻¹) ^ (j - 1) := by rw [hεi, mul_pow]
    have hcoef : D * (2 / ε + 1) ≤ 5 * 2 ^ j * C * (1 + (η⁻¹) ^ j) * a 0 := by
      have h2e : 2 / ε + 1 ≤ 5 * η⁻¹ := by
        have : 2 / ε = 4 * η⁻¹ := by rw [hε]; field_simp; ring
        rw [this]; linarith
      have hD' : D ≤ C * (1 + 2 ^ (j - 1) * (η⁻¹) ^ (j - 1)) * a 0 := by rw [hD, hpow]
      have hD2 : D * (2 / ε + 1) ≤ (C * (1 + 2 ^ (j - 1) * (η⁻¹) ^ (j - 1)) * a 0) * (5 * η⁻¹) :=
        mul_le_mul hD' h2e (by positivity) (by have := ha 0; positivity)
      refine hD2.trans ?_
      have hj1 : (η⁻¹) ^ (j - 1) * η⁻¹ = (η⁻¹) ^ j := by
        rw [← pow_succ]; congr 1; omega
      have hη1j : η⁻¹ ≤ (η⁻¹) ^ j := by
        calc η⁻¹ = (η⁻¹) ^ 1 := (pow_one _).symm
          _ ≤ (η⁻¹) ^ j := pow_le_pow_right₀ hηi hj
      have h2j : (2 : ℝ) ^ (j - 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      have hC0 : 0 ≤ C := by linarith
      have ha0 := ha 0
      have hpos : 0 ≤ (η⁻¹) ^ j := by positivity
      calc (C * (1 + 2 ^ (j - 1) * (η⁻¹) ^ (j - 1)) * a 0) * (5 * η⁻¹)
          = 5 * C * a 0 * (η⁻¹ + 2 ^ (j - 1) * ((η⁻¹) ^ (j - 1) * η⁻¹)) := by ring
        _ = 5 * C * a 0 * (η⁻¹ + 2 ^ (j - 1) * (η⁻¹) ^ j) := by rw [hj1]
        _ ≤ 5 * C * a 0 * (2 ^ j * (1 + (η⁻¹) ^ j)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h2jp : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
              rw [← pow_succ']; congr 1; omega
            have h2j1 : (1 : ℝ) ≤ 2 ^ (j - 1) := one_le_pow₀ (by norm_num)
            have h2j' : 1 + (2 : ℝ) ^ (j - 1) ≤ 2 ^ j := by linarith
            have hmain : η⁻¹ + 2 ^ (j - 1) * (η⁻¹) ^ j ≤ 2 ^ j * (η⁻¹) ^ j := by
              nlinarith [mul_le_mul_of_nonneg_right h2j' hpos]
            calc η⁻¹ + 2 ^ (j - 1) * (η⁻¹) ^ j ≤ 2 ^ j * (η⁻¹) ^ j := hmain
              _ ≤ 2 ^ j * (1 + (η⁻¹) ^ j) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        _ = 5 * 2 ^ j * C * (1 + (η⁻¹) ^ j) * a 0 := by ring
    calc ∑ m ∈ Finset.range (j + 1), a m ≤ 2 * ε * a (j + 1) + D * (2 / ε + 1) := hsum
      _ ≤ η * a (j + 1) + 5 * 2 ^ j * C * (1 + (η⁻¹) ^ j) * a 0 := by rw [hεη]; linarith

/-- Abstract coercivity of the modified energy `y = a_j + r + M a_0` (`|r| ≤ K₁ ∑_{m<j} a_m`, `M = 1 + C' K₁^j`):
`c_j ∑_{m≤j} a_m ≤ y ≤ (2 + K₁ + C' K₁^j) ∑_{m≤j} a_m`, with `c_j, C'` depending only on `j`. -/
theorem coercivity_abstract :
    ∀ j : ℕ, 1 ≤ j → ∃ cj C' : ℝ, 0 < cj ∧ 1 ≤ C' ∧ ∀ a : ℕ → ℝ, (∀ k, 0 ≤ a k) →
      (∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → a m ≤ (ε * a (m + 1) + a (m - 1) / ε) / 2) →
      ∀ K₁ : ℝ, 1 ≤ K₁ → ∀ r : ℝ, |r| ≤ K₁ * ∑ m ∈ Finset.range j, a m →
        cj * ∑ m ∈ Finset.range (j + 1), a m ≤ a j + r + (1 + C' * K₁ ^ j) * a 0 ∧
        a j + r + (1 + C' * K₁ ^ j) * a 0 ≤ (2 + K₁ + C' * K₁ ^ j) * ∑ m ∈ Finset.range (j + 1), a m := by
  intro j hj
  obtain ⟨C, hC, hch⟩ := young_chain_bound j hj
  refine ⟨1 / (2 * (2 * C + 2)), C * 2 ^ j, by positivity, ?_, fun a ha hy K₁ hK₁ r hr => ?_⟩
  · have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  have hK0 : 0 < K₁ := by linarith
  have hS0 : 0 ≤ ∑ m ∈ Finset.range j, a m := Finset.sum_nonneg fun k _ => ha k
  have hsum : ∑ m ∈ Finset.range (j + 1), a m = ∑ m ∈ Finset.range j, a m + a j := Finset.sum_range_succ _ _
  have ha0 := ha 0
  have haj := ha j
  -- interpolation with η = 1/(2K₁)
  have hη0 : 0 < 1 / (2 * K₁) := by positivity
  have hη1 : 1 / (2 * K₁) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hI := hch a ha hy (1 / (2 * K₁)) hη0 hη1
  have hηinv : (1 / (2 * K₁))⁻¹ = 2 * K₁ := by rw [one_div, inv_inv]
  rw [hηinv] at hI
  -- K₁ * (∑_{m<j}) ≤ a_j / 2 + C (2K₁)^j a_0
  have hKS : K₁ * ∑ m ∈ Finset.range j, a m ≤ a j / 2 + C * (2 * K₁) ^ j * a 0 := by
    have h1 : K₁ * ∑ m ∈ Finset.range j, a m ≤ K₁ * (1 / (2 * K₁) * a j + C * (1 + (2 * K₁) ^ (j - 1)) * a 0) :=
      mul_le_mul_of_nonneg_left hI hK0.le
    have h2 : K₁ * (1 / (2 * K₁) * a j) = a j / 2 := by field_simp
    have h3 : K₁ * (1 + (2 * K₁) ^ (j - 1)) ≤ (2 * K₁) ^ j := by
      have hp : (2 * K₁) ^ j = (2 * K₁) ^ (j - 1) * (2 * K₁) := by rw [← pow_succ]; congr 1; omega
      have h2K : (1 : ℝ) ≤ 2 * K₁ := by linarith
      have hp1 : (1 : ℝ) ≤ (2 * K₁) ^ (j - 1) := one_le_pow₀ h2K
      rw [hp]; nlinarith
    calc K₁ * ∑ m ∈ Finset.range j, a m ≤ K₁ * (1 / (2 * K₁) * a j + C * (1 + (2 * K₁) ^ (j - 1)) * a 0) := h1
      _ = a j / 2 + C * (K₁ * (1 + (2 * K₁) ^ (j - 1))) * a 0 := by rw [mul_add, h2]; ring
      _ ≤ a j / 2 + C * (2 * K₁) ^ j * a 0 := by
          have : C * (K₁ * (1 + (2 * K₁) ^ (j - 1))) ≤ C * (2 * K₁) ^ j := mul_le_mul_of_nonneg_left h3 (by linarith)
          nlinarith [mul_le_mul_of_nonneg_right this ha0]
  have hrabs := abs_le.mp hr
  have hpow : C * (2 * K₁) ^ j = C * 2 ^ j * K₁ ^ j := by rw [mul_pow]; ring
  constructor
  · -- lower bound
    have hlow : a j / 2 + a 0 ≤ a j + r + (1 + C * 2 ^ j * K₁ ^ j) * a 0 := by
      have : -(a j / 2 + C * (2 * K₁) ^ j * a 0) ≤ r := by linarith [hrabs.1]
      rw [hpow] at hKS
      nlinarith [this]
    -- Sobolev equivalence: ∑_{m≤j} a_m ≤ (2C+2)(a_j/... ) via η = 1
    have hI1 := hch a ha hy 1 one_pos le_rfl
    simp only [inv_one, one_pow] at hI1
    have hsum2 : ∑ m ∈ Finset.range (j + 1), a m ≤ (2 * C + 2) * (a j / 2 + a 0) := by
      rw [hsum]; nlinarith
    have hpos : 0 < 2 * C + 2 := by linarith
    calc 1 / (2 * (2 * C + 2)) * ∑ m ∈ Finset.range (j + 1), a m
        ≤ 1 / (2 * (2 * C + 2)) * ((2 * C + 2) * (a j / 2 + a 0)) :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = (a j / 2 + a 0) / 2 := by field_simp
      _ ≤ a j / 2 + a 0 := by nlinarith [ha0, haj]
      _ ≤ _ := hlow
  · -- upper bound
    have hup : r ≤ K₁ * ∑ m ∈ Finset.range j, a m := (le_abs_self r).trans hr
    have hM : 0 ≤ 1 + C * 2 ^ j * K₁ ^ j := by positivity
    have hpow1 : (1 + C * 2 ^ j * K₁ ^ j) * a 0 ≤ (1 + C * 2 ^ j * K₁ ^ j) * ∑ m ∈ Finset.range (j + 1), a m := by
      refine mul_le_mul_of_nonneg_left ?_ hM
      have : a 0 ≤ ∑ m ∈ Finset.range (j + 1), a m :=
        Finset.single_le_sum (f := a) (fun k _ => ha k) (Finset.mem_range.mpr (by omega))
      exact this
    have hjle : a j ≤ ∑ m ∈ Finset.range (j + 1), a m :=
      Finset.single_le_sum (f := a) (fun k _ => ha k) (Finset.mem_range.mpr (by omega))
    have hSle : ∑ m ∈ Finset.range j, a m ≤ ∑ m ∈ Finset.range (j + 1), a m := by rw [hsum]; linarith
    have hK : K₁ * ∑ m ∈ Finset.range j, a m ≤ K₁ * ∑ m ∈ Finset.range (j + 1), a m :=
      mul_le_mul_of_nonneg_left hSle hK0.le
    nlinarith [hpow1, hjle, hK, hup]

end NlsGge.InfiniteVolume.Hierarchy
