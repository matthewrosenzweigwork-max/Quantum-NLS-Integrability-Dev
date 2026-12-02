import LiebLiniger.FixedPeriod.CellAveraging

/-! LLFP-S3-012 on the existing physical unit-interval L² carrier. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace LiebLiniger.FixedPeriod.VariationalLimitCandidate

open CellAveragingCandidate

abbrev UnitL2 := Lp (α := ℝ) ℝ 2 unitMeasure

/-- The fixed-period quadratic part, with the exact source coefficient. -/
def quadraticPart (L : ℝ) (q p : UnitL2) : ℝ := L / 2 * ‖q - p‖ ^ 2

lemma norm_sub_sq_eq_integral (q p : UnitL2) :
    ‖q - p‖ ^ 2 = ∫ t : ℝ, (q t - p t) ^ 2 ∂unitMeasure := by
  calc
    ‖q - p‖ ^ 2 = inner ℝ (q - p) (q - p) := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ t : ℝ, (q t - p t) ^ 2 ∂unitMeasure := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub q p] with t ht
      rw [ht]
      simp only [Real.inner_apply, Pi.sub_apply, sq]

lemma quadraticPart_eq_integral (L : ℝ) (q p : UnitL2) :
    quadraticPart L q p = L / 2 * ∫ t : ℝ, (q t - p t) ^ 2 ∂unitMeasure := by
  rw [quadraticPart, norm_sub_sq_eq_integral]

/-- Exact S3-012: both strong L² convergence premises are explicit. -/
theorem quadratic_part_tendsto {ι : Type*} {l : Filter ι} (L : ℝ)
    {qε pε : ι → UnitL2} {f p : UnitL2}
    (hq : Tendsto qε l (𝓝 f)) (hp : Tendsto pε l (𝓝 p)) :
    Tendsto (fun ε => quadraticPart L (qε ε) (pε ε)) l (𝓝 (quadraticPart L f p)) := by
  exact ((hq.sub hp).norm.pow 2).const_mul (L / 2)

/-- The same limit written with the actual source unit-interval integrals. -/
theorem quadratic_integral_tendsto {ι : Type*} {l : Filter ι} (L : ℝ)
    {qε pε : ι → UnitL2} {f p : UnitL2}
    (hq : Tendsto qε l (𝓝 f)) (hp : Tendsto pε l (𝓝 p)) :
    Tendsto (fun ε => L / 2 * ∫ t : ℝ, (qε ε t - pε ε t) ^ 2 ∂unitMeasure) l
      (𝓝 (L / 2 * ∫ t : ℝ, (f t - p t) ^ 2 ∂unitMeasure)) := by
  simpa only [quadraticPart_eq_integral] using quadratic_part_tendsto L hq hp

end LiebLiniger.FixedPeriod.VariationalLimitCandidate
