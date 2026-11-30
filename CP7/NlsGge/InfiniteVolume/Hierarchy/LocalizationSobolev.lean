import NlsGge.InfiniteVolume.Hierarchy.Interpolation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationInterpolation

/-! CP7 HI-14 (static): `H^k(ℝ)` squared norm (literal probe definition), the integration-by-parts Young step for compactly
supported smooth functions, and the interpolation inequality
`‖g‖²_{H^{j-1}} ≤ η‖∂^j g‖² + C_j (1+η^{-(j-1)})‖g‖²` (`0 < η ≤ 1`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI14Probe

/-- Formal statement. -/
def lineSobolevNormSq (k : ℕ) (f : ℝ → ℂ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), ∫ x, ‖iteratedDeriv m f x‖ ^ 2

end NlsGge.InfiniteVolume.Hierarchy.CP7HI14Probe

namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

/-- Young step from the integration-by-parts log-convexity of derivative `L²` norms. -/
theorem derivative_young (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (m : ℕ) (hm : 1 ≤ m)
    (ε : ℝ) (hε : 0 < ε) :
    ∫ x, ‖iteratedDeriv m g x‖ ^ 2 ≤
      (ε * (∫ x, ‖iteratedDeriv (m + 1) g x‖ ^ 2) + (∫ x, ‖iteratedDeriv (m - 1) g x‖ ^ 2) / ε) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hlc := NlsGge.InfiniteVolume.Nls.derivativeL2_logConvex (SmoothField.ofContDiff g hg) hc k
  have hsq : ∀ n : ℕ, lpNorm (iteratedDeriv n g) 2 volume ^ 2 = ∫ x, ‖iteratedDeriv n g x‖ ^ 2 := fun n =>
    NlsGge.InfiniteVolume.Nls.lpNorm_two_sq _ (memLp_iteratedDeriv_of_hasCompactSupport hg hc n 2)
  simp only [SmoothField.ofContDiff] at hlc
  have hA0 : 0 ≤ lpNorm (iteratedDeriv k g) 2 volume := lpNorm_nonneg
  have hA2 : 0 ≤ lpNorm (iteratedDeriv (k + 2) g) 2 volume := lpNorm_nonneg
  set A := lpNorm (iteratedDeriv k g) 2 volume
  set B := lpNorm (iteratedDeriv (k + 2) g) 2 volume
  have h1 : ∫ x, ‖iteratedDeriv (k + 1) g x‖ ^ 2 ≤ A * B := by rw [← hsq]; exact hlc
  have h2 : A * B ≤ (ε * B ^ 2 + A ^ 2 / ε) / 2 := by
    have : 0 ≤ (ε * B - A) ^ 2 / ε := by positivity
    have e : (ε * B ^ 2 + A ^ 2 / ε) / 2 - A * B = (ε * B - A) ^ 2 / ε / 2 := by field_simp; ring
    nlinarith [this]
  have h3 := h1.trans h2
  change ∫ x, ‖iteratedDeriv (k + 1) g x‖ ^ 2 ≤
    (ε * (∫ x, ‖iteratedDeriv (k + 2) g x‖ ^ 2) + (∫ x, ‖iteratedDeriv k g x‖ ^ 2) / ε) / 2
  rw [← hsq (k + 2), ← hsq k]
  exact h3

theorem lineSobolev_interpolation :
    ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        lineSobolevNormSq (j - 1) g ≤ η * (∫ x, ‖iteratedDeriv j g x‖ ^ 2) +
          C * (1 + (η⁻¹) ^ (j - 1)) * (∫ x, ‖g x‖ ^ 2) := by
  intro j hj
  obtain ⟨C, hC, h⟩ := young_chain_bound j hj
  refine ⟨C, hC, fun g hg hc η hη hη1 => ?_⟩
  have := h (fun m => ∫ x, ‖iteratedDeriv m g x‖ ^ 2) (fun k => integral_nonneg fun x => sq_nonneg _)
    (fun m hm ε hε => by simpa using derivative_young g hg hc m hm ε hε) η hη hη1
  unfold lineSobolevNormSq
  rw [Nat.sub_add_cancel hj]
  beta_reduce at this
  simp only [iteratedDeriv_zero] at this
  exact this

end NlsGge.InfiniteVolume.Hierarchy
