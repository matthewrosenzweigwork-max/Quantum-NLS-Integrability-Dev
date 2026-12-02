import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! LLFP-Q2-012, finite-dimensional tail step.

Source (frozen TeX line 1021): for a finite-dimensional law `ν_d` on `ℂ^d` with radial moments
`∫ s^r dν_d ≤ M^r` (`s(z) = ∑_j ‖z_j‖²`, `r ≥ 1`), the tail `{s > a}` has `ν_d`-measure zero
whenever `a > M ≥ 0`.

Route. Markov's inequality for the nonnegative function `s^r` at level `a^r` gives
`ν_d{s > a} ≤ (M/a)^r`. Since `0 ≤ M/a < 1`, letting `r → ∞` gives probability zero.

Only the bound `≤ M` is proved here. Equality is not claimed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2012

/-- The radial square sum `s(z) = ∑ j, ‖z j‖ ^ 2` on `ℂ^d`. -/
def radialSq {d : ℕ} (z : Fin d → ℂ) : ℝ := ∑ j, ‖z j‖ ^ 2

lemma radialSq_nonneg {d : ℕ} (z : Fin d → ℂ) : 0 ≤ radialSq z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma continuous_radialSq (d : ℕ) : Continuous (fun z : Fin d → ℂ => radialSq z) := by
  unfold radialSq
  fun_prop

/-- Markov's inequality for one radial power: for `M < a` and `ν`-integrable `s^r` with
`∫ s^r dν ≤ M^r`, the tail `{a < s}` has `ν`-measure at most `ofReal ((M/a)^r)`. -/
theorem measure_radialSq_gt_le_ofReal_pow {d : ℕ} {M a : ℝ} (hM : 0 ≤ M) (ha : M < a)
    (ν : ProbabilityMeasure (Fin d → ℂ)) (r : ℕ)
    (hint : Integrable (fun z : Fin d → ℂ => radialSq z ^ r) (ν : Measure (Fin d → ℂ)))
    (hmom : ∫ z, radialSq z ^ r ∂(ν : Measure (Fin d → ℂ)) ≤ M ^ r) :
    (ν : Measure (Fin d → ℂ)) {z | a < radialSq z} ≤ ENNReal.ofReal ((M / a) ^ r) := by
  have ha0 : 0 < a := lt_of_le_of_lt hM ha
  have hgnn : 0 ≤ᵐ[(ν : Measure (Fin d → ℂ))] (fun z : Fin d → ℂ => radialSq z ^ r) :=
    Eventually.of_forall fun z => pow_nonneg (radialSq_nonneg z) r
  have hgm : Measurable (fun z : Fin d → ℂ => ENNReal.ofReal (radialSq z ^ r)) :=
    ((continuous_radialSq d).pow r).measurable.ennreal_ofReal
  have hsub : {z : Fin d → ℂ | a < radialSq z} ⊆
      {z | ENNReal.ofReal (a ^ r) ≤ ENNReal.ofReal (radialSq z ^ r)} := fun z hz =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha0.le (le_of_lt hz) r)
  have hmark := meas_ge_le_lintegral_div (μ := (ν : Measure (Fin d → ℂ))) hgm.aemeasurable
    (ε := ENNReal.ofReal (a ^ r)) (ENNReal.ofReal_pos.2 (pow_pos ha0 r)).ne'
    ENNReal.ofReal_ne_top
  have hlint : ∫⁻ z, ENNReal.ofReal (radialSq z ^ r) ∂(ν : Measure (Fin d → ℂ)) ≤
      ENNReal.ofReal (M ^ r) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hgnn]
    exact ENNReal.ofReal_le_ofReal hmom
  calc (ν : Measure (Fin d → ℂ)) {z | a < radialSq z}
      ≤ (ν : Measure (Fin d → ℂ))
          {z | ENNReal.ofReal (a ^ r) ≤ ENNReal.ofReal (radialSq z ^ r)} := measure_mono hsub
    _ ≤ (∫⁻ z, ENNReal.ofReal (radialSq z ^ r) ∂(ν : Measure (Fin d → ℂ))) /
          ENNReal.ofReal (a ^ r) := hmark
    _ ≤ ENNReal.ofReal (M ^ r) / ENNReal.ofReal (a ^ r) :=
          ENNReal.div_le_div_right hlint _
    _ = ENNReal.ofReal ((M / a) ^ r) := by
          rw [div_pow, ENNReal.ofReal_div_of_pos (pow_pos ha0 r)]

/-- A finite-dimensional law with radial moments `≤ M^r` (for all `r ≥ 1`) gives the tail
`{a < s}` probability zero, for every `a > M ≥ 0`. -/
theorem measure_radialSq_gt_eq_zero {d : ℕ} {M a : ℝ} (hM : 0 ≤ M) (ha : M < a)
    (ν : ProbabilityMeasure (Fin d → ℂ))
    (hint : ∀ r : ℕ, 1 ≤ r →
      Integrable (fun z : Fin d → ℂ => radialSq z ^ r) (ν : Measure (Fin d → ℂ)))
    (hmom : ∀ r : ℕ, 1 ≤ r → ∫ z, radialSq z ^ r ∂(ν : Measure (Fin d → ℂ)) ≤ M ^ r) :
    (ν : Measure (Fin d → ℂ)) {z | a < radialSq z} = 0 := by
  have hlim : Tendsto (fun r : ℕ => ENNReal.ofReal ((M / a) ^ r)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℕ => (M / a) ^ r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hM (lt_of_le_of_lt hM ha).le)
        ((div_lt_one (lt_of_le_of_lt hM ha)).2 ha)
    have := ENNReal.tendsto_ofReal h0
    rwa [ENNReal.ofReal_zero] at this
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact measure_radialSq_gt_le_ofReal_pow hM ha ν r (hint r hr) (hmom r hr)

end LLFPQ2012

end LiebLiniger.FixedPeriod.Quantum
