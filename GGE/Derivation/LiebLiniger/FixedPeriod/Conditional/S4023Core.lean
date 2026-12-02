/-
CONTRACT-FREE cores for the conditional `LLFP-S4-023` (support-only; see `S4023.NOTES.md`):
dominated convergence in `L^p` along a countably generated filter (in particular `𝓝[>] 0`), for a real-valued family with an `L^p` majorant.
No contract field, no project import.
-/
import Mathlib

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

namespace S4023Core

open MeasureTheory Filter
open scoped Topology ENNReal

/-- Contract-free core (dominated convergence in `L^p`, `1 ≤ p < ∞`, along a countably generated filter): if `F i` are measurable with
`‖F i x‖ ≤ ‖G x‖` for `μ`-a.e. `x` (eventually in `i`), `G ∈ L^p(μ)`, and `F i x → 0` for `μ`-a.e. `x`, then
`eLpNorm (F i) p μ → 0` (genuine `eLpNorm`, no totalization), and `F i ∈ L^p(μ)` eventually. -/
theorem tendsto_eLpNorm_zero_of_dominated {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → α → ℝ} {G : α → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hG : MemLp G (ENNReal.ofReal p) μ) (hmeas : ∀ᶠ i in l, Measurable (F i))
    (hbd : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ ‖G x‖) (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (F i) (ENNReal.ofReal p) μ) l (𝓝 0) ∧
      ∀ᶠ i in l, MemLp (F i) (ENNReal.ofReal p) μ := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp
  have hne0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hnetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hfinG : ∫⁻ x, ‖G x‖ₑ ^ p ∂μ ≠ ⊤ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hne0 hnetop hG.eLpNorm_lt_top
    rw [hpt] at this
    exact this.ne
  have hmem : ∀ᶠ i in l, MemLp (F i) (ENNReal.ofReal p) μ := by
    filter_upwards [hmeas, hbd] with i hi hb
    exact hG.of_le hi.aestronglyMeasurable hb
  refine ⟨?_, hmem⟩
  have hlint : Tendsto (fun i => ∫⁻ x, ‖F i x‖ₑ ^ p ∂μ) l (𝓝 (∫⁻ _x, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun x => ‖G x‖ₑ ^ p) ?_ ?_ hfinG ?_
    · filter_upwards [hmeas] with i hi
      exact (hi.enorm).pow_const p
    · filter_upwards [hbd] with i hb
      filter_upwards [hb] with x hx
      exact ENNReal.rpow_le_rpow (by simpa [enorm_le_iff_norm_le] using hx) hp0.le
    · filter_upwards [hlim] with x hx
      have h1 : Tendsto (fun i => ‖F i x‖ₑ) l (𝓝 0) := by
        have h : Tendsto (fun i => ‖F i x‖ₑ) l (𝓝 ‖(0 : ℝ)‖ₑ) := (continuous_enorm.tendsto (0 : ℝ)).comp hx
        rwa [enorm_zero] at h
      have h2 : Tendsto (fun i => ‖F i x‖ₑ ^ p) l (𝓝 ((0 : ℝ≥0∞) ^ p)) :=
        (ENNReal.continuous_rpow_const (y := p)).tendsto 0 |>.comp h1
      rwa [ENNReal.zero_rpow_of_pos hp0] at h2
  rw [lintegral_zero] at hlint
  have h3 := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0 |>.comp hlint
  have h0 : (0 : ℝ≥0∞) ^ (1 / p) = 0 := ENNReal.zero_rpow_of_pos (by positivity)
  rw [h0] at h3
  refine h3.congr' ?_
  filter_upwards [hmeas] with i hi
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne0 hnetop hi.aestronglyMeasurable, hpt]
  rfl

end S4023Core

end LiebLiniger.FixedPeriod.Conditional
