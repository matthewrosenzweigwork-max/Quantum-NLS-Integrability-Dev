import NlsGge.InfiniteVolume.Nls.Classes

set_option autoImplicit false

/-!
# NS-19, part A: the spatial energy window `E_R(t)`

Source: `proof:NS-19`, first sentence: "Local energy integrability and Tonelli give
`E_R ∈ L¹_loc`".  For a locally integrable nonnegative space-time density `D` and a bounded spatial
window `[a,b]`, the time function `t ↦ ∫_a^b D(t,x) dx` is a.e.-measurable, integrable on bounded
time intervals, and finite for almost every time.
-/

namespace NlsGge.InfiniteVolume.Nls

open MeasureTheory
open scoped ENNReal

theorem localEnergyIntegrable_add {D₁ D₂ : ℝ × ℝ → ℝ≥0∞} (h₁ : LocalEnergyIntegrable D₁)
    (h₂ : LocalEnergyIntegrable D₂) : LocalEnergyIntegrable (fun z => D₁ z + D₂ z) := by
  refine ⟨h₁.1.add h₂.1, fun R hR => ?_⟩
  rw [lintegral_add_left' h₁.1.restrict]
  exact ENNReal.add_lt_top.mpr ⟨h₁.2 R hR, h₂.2 R hR⟩

theorem aemeasurable_restrict_prod {D : ℝ × ℝ → ℝ≥0∞} (hD : AEMeasurable D volume)
    (s t : Set ℝ) : AEMeasurable D ((volume.restrict s).prod (volume.restrict t)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hD.restrict

/-- The window integral over a time set as a space-time integral (Tonelli). -/
theorem lintegral_window_eq {D : ℝ × ℝ → ℝ≥0∞} (hD : AEMeasurable D volume) (s : Set ℝ)
    (a b : ℝ) :
    ∫⁻ t in s, ∫⁻ x in Set.Icc a b, D (t, x) = ∫⁻ z in s ×ˢ Set.Icc a b, D z := by
  rw [← lintegral_prod D (aemeasurable_restrict_prod hD s (Set.Icc a b)), Measure.prod_restrict,
    ← Measure.volume_eq_prod]

theorem aemeasurable_window {D : ℝ × ℝ → ℝ≥0∞} (hD : AEMeasurable D volume) (a b : ℝ) :
    AEMeasurable (fun t => ∫⁻ x in Set.Icc a b, D (t, x)) volume := by
  have h := aemeasurable_restrict_prod hD Set.univ (Set.Icc a b)
  rw [Measure.restrict_univ] at h
  exact h.lintegral_prod_right'

/-- `E_R ∈ L¹_loc`: the window integral is integrable on every bounded time interval. -/
theorem lintegral_window_lt_top {D : ℝ × ℝ → ℝ≥0∞} (hD : LocalEnergyIntegrable D) (a b T : ℝ) :
    ∫⁻ t in Set.Icc (-T) T, ∫⁻ x in Set.Icc a b, D (t, x) < ⊤ := by
  rw [lintegral_window_eq hD.1]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = max |T| (max |a| |b|) + 1 := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  have hsub : Set.Icc (-T) T ×ˢ Set.Icc a b ⊆ Set.Icc (-S, -S) (S, S) := by
    rw [← Set.Icc_prod_Icc]
    refine Set.prod_mono (Set.Icc_subset_Icc ?_ ?_) (Set.Icc_subset_Icc ?_ ?_)
    · have := le_abs_self T; have := le_max_left |T| (max |a| |b|); linarith
    · have := le_abs_self T; have := le_max_left |T| (max |a| |b|); linarith
    · have := neg_abs_le a; have := le_max_left |a| |b|
      have := le_max_right |T| (max |a| |b|); linarith
    · have := le_abs_self b; have := le_max_right |a| |b|
      have := le_max_right |T| (max |a| |b|); linarith
  exact lt_of_le_of_lt (lintegral_mono_set hsub) (hD.2 S hS0)

/-- `E_R(t) < ∞` for almost every time. -/
theorem ae_window_lt_top {D : ℝ × ℝ → ℝ≥0∞} (hD : LocalEnergyIntegrable D) (a b : ℝ) :
    ∀ᵐ t : ℝ, ∫⁻ x in Set.Icc a b, D (t, x) < ⊤ := by
  have hn : ∀ n : ℕ, ∀ᵐ t : ℝ, t ∈ Set.Icc (-(n : ℝ)) n → ∫⁻ x in Set.Icc a b, D (t, x) < ⊤ := by
    intro n
    rw [← ae_restrict_iff' measurableSet_Icc]
    exact ae_lt_top' (aemeasurable_window hD.1 a b).restrict
      (lintegral_window_lt_top hD a b n).ne
  filter_upwards [ae_all_iff.mpr hn] with t ht
  obtain ⟨n, hn⟩ := exists_nat_ge |t|
  exact ht n ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

end NlsGge.InfiniteVolume.Nls
