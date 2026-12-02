import LiebLiniger.FixedPeriod.Conditional.Nls004Defs
import LiebLiniger.FixedPeriod.Spectral.RemainderBounds

/-! G27d: transport the source action admissibility condition to the scaled
geometric rates. The scalar rate identity is proved locally so this file does
not depend on the still-unmerged G26b packet. -/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Weights

/-- Nonnegative actions whose full geometric rate-weighted series is finite. -/
def admissibleGeom (b : ℝ) (d : ℕ → ℝ) (E : ℤ → ℝ) : Prop :=
  (∀ m : ℤ, 0 ≤ E m) ∧
    Summable (fun m : ℤ => rate b d m * E m / jn m ^ (3 / 2 : ℝ))

/-- At the physical scaling, the scaled geometric rate times the scaled
action is exactly the source rate times the original action. This is the
scalar identity `a_m (E_m)` used in the admissibility transport. -/
theorem G27d_rate_scale (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ)
    (E : ℤ → ℝ) (m : ℤ) :
    rate (1 / L) (fun j => c j / L) m * (L * E m) =
      weight c (2 * Real.pi * (m : ℝ) / L) * E m := by
  have hrate :
      rate (1 / L) (fun j => c j / L) m =
        L⁻¹ * weight c (2 * Real.pi * (m : ℝ) / L) := by
    change weight (fun j => c j / L) ((1 / L) * (2 * Real.pi * (m : ℝ))) = _
    have harg : (1 / L) * (2 * Real.pi * (m : ℝ)) =
        (2 * Real.pi * (m : ℝ)) / L := by
      field_simp [ne_of_gt hL] <;> ring
    rw [harg]
    unfold weight
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    simp only [weightTerm, coefficient]
    ring
  rw [hrate]
  field_simp [ne_of_gt hL] <;> ring

private theorem G27d_summand_scale (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ)
    (E : ℤ → ℝ) (m : ℤ) :
    rate (1 / L) (fun j => c j / L) m * (L * E m) / jn m ^ (3 / 2 : ℝ) =
      weight c (2 * Real.pi * (m : ℝ) / L) * E m /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
  rw [G27d_rate_scale L hL c E m]
  rfl

/-- Scaling actions by `L` carries geometric admissibility at `(1/L,c/L)`
exactly to the original spectral admissibility set at period `L`. -/
theorem admissible_scale {L : ℝ} [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) (E : ℤ → ℝ) :
    admissibleGeom (1 / L) (fun j => c j / L) (fun m => L * E m) ↔
      E ∈ Spectral.admissibleActionSet c L := by
  have hL : 0 < L := Fact.out
  have hterms :
      (fun m : ℤ =>
        rate (1 / L) (fun j => c j / L) m * (L * E m) /
          jn m ^ (3 / 2 : ℝ)) =
      (fun m : ℤ =>
        weight c (2 * Real.pi * (m : ℝ) / L) * E m /
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) := by
    funext m
    exact G27d_summand_scale L hL c E m
  constructor
  · rintro ⟨hscaled_nonneg, hscaled_sum⟩
    have hnonneg : ∀ m : ℤ, 0 ≤ E m := by
      intro m
      have hprod : 0 ≤ L * E m := hscaled_nonneg m
      have hinv : 0 ≤ L⁻¹ := (inv_pos.mpr hL).le
      calc
        0 ≤ L⁻¹ * (L * E m) := mul_nonneg hinv hprod
        _ = E m := by field_simp [ne_of_gt hL]
    refine ⟨hnonneg, lt_top_iff_ne_top.mpr ?_⟩
    apply (Spectral.fullWeightActionSum_ne_top_iff hc L E hnonneg).2
    exact hterms ▸ hscaled_sum
  · rintro ⟨hE_nonneg, hfinite⟩
    have hscaled_nonneg : ∀ m : ℤ, 0 ≤ L * E m := by
      intro m
      exact mul_nonneg hL.le (hE_nonneg m)
    refine ⟨hscaled_nonneg, ?_⟩
    have hsource_sum : Summable (fun m : ℤ =>
        weight c (2 * Real.pi * (m : ℝ) / L) * E m /
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) :=
      (Spectral.fullWeightActionSum_ne_top_iff hc L E hE_nonneg).1
        (lt_top_iff_ne_top.mp hfinite)
    exact hterms.symm ▸ hsource_sum

end LiebLiniger.FixedPeriod.Conditional.Nls004
