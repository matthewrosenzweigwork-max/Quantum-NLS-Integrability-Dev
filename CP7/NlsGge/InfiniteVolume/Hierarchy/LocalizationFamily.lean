import Mathlib

/-! CP7 HI-14 (static, r70): from a family of `L^ε`-bounds (one constant per `ε`) to a single subpolynomial constant
`C_L ≥ 1` (chosen before the parameters `(S, t)`), by a diagonal infimum over `ε = 1/(n+1)`. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy

theorem subpoly_of_family {α : Type*} (valid : ℕ → α → Prop) (E R : ℕ → α → ℝ) (hR : ∀ L p, 0 ≤ R L p)
    (hP : ∀ ε : ℝ, 0 < ε → ∃ Q : ℝ, 0 ≤ Q ∧ ∀ L : ℕ, 1 ≤ L → ∀ p, valid L p → E L p ≤ Q * (L : ℝ) ^ ε * R L p) :
    ∃ CL : ℕ → ℝ, (∀ L, 1 ≤ CL L) ∧ (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → CL L ≤ K * (L : ℝ) ^ ε) ∧
      ∀ L : ℕ, 1 ≤ L → ∀ p, valid L p → E L p ≤ CL L * R L p := by
  choose! Q hQ0 hQ using hP
  let f : ℕ → ℕ → ℝ := fun L n => Q (1 / ((n : ℝ) + 1)) * (L : ℝ) ^ (1 / ((n : ℝ) + 1))
  have hf0 : ∀ L n, 0 ≤ f L n := fun L n =>
    mul_nonneg (hQ0 _ (by positivity)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hbdd : ∀ L, BddBelow (Set.range (f L)) := fun L => ⟨0, by rintro _ ⟨n, rfl⟩; exact hf0 L n⟩
  refine ⟨fun L => max 1 (⨅ n, f L n), fun L => le_max_left _ _, ?_, ?_⟩
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨max (Q (1 / ((n : ℝ) + 1))) 1, fun L hL => ?_⟩
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ ε := Real.one_le_rpow hL1 hε.le
    have h2 : (⨅ n, f L n) ≤ f L n := ciInf_le (hbdd L) n
    have h3 : f L n ≤ Q (1 / ((n : ℝ) + 1)) * (L : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hn.le) (hQ0 _ (by positivity))
    refine max_le ?_ ?_
    · calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max (Q (1 / ((n : ℝ) + 1))) 1 * (L : ℝ) ^ ε :=
          mul_le_mul (le_max_right _ _) h1 zero_le_one ((zero_le_one).trans (le_max_right _ _))
    · calc _ ≤ Q (1 / ((n : ℝ) + 1)) * (L : ℝ) ^ ε := h2.trans h3
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro L hL p hp
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have key : ∀ n : ℕ, E L p ≤ f L n * R L p := fun n => hQ (1 / ((n : ℝ) + 1)) (by positivity) L hL p hp
    rcases (hR L p).eq_or_lt with h0 | hpos
    · have := key 0
      rw [← h0] at this ⊢
      simpa using this
    · have h1 : E L p / R L p ≤ ⨅ n, f L n :=
        le_ciInf fun n => (div_le_iff₀ hpos).mpr (key n)
      have h2 : E L p ≤ (⨅ n, f L n) * R L p := (div_le_iff₀ hpos).mp h1
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)

end NlsGge.InfiniteVolume.Hierarchy
end
