/-
LLFP-S2-018, generic layer (CONDITIONAL node, support-only, no ledger credit; contract-free, mentions no spectral
object): let `rho >= 0` be integrable and `T` a.e.-strongly measurable with `|T| rho` integrable.  For `delta > 0` the two
truncated transport kernels
`T(r) rho(r) rho(s) 1_{|r-s|>delta} / (r-s)` and `T(s) rho(r) rho(s) 1_{|r-s|>delta} / (r-s)`
are integrable on `R^2` (product Lebesgue measure).  Proof (source skeleton): `|r-s|^{-1} <= delta^{-1}` on the truncated
region, and `(r,s) |-> |T r| rho r * rho s` is the tensor product of two integrable functions (Fubini/Tonelli).
Frozen source SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561
(`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.468-473, `sp:prop:minimizer`).
Aux names `LLFPCond_aux_S2018_*`, headlines `LLFPS2018_*`.
-/
import Mathlib

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open scoped ENNReal

/-- The truncation region `{(r,s) : |r-s| > delta}`. -/
def LLFPS2018Region (δ : ℝ) : Set (ℝ × ℝ) := {rs | |rs.1 - rs.2| > δ}

theorem LLFPCond_aux_S2018_region_measurable (δ : ℝ) : MeasurableSet (LLFPS2018Region δ) :=
  measurableSet_lt measurable_const ((measurable_fst.sub measurable_snd).abs)

/-- First truncated kernel `T(r) rho(r) rho(s) 1_{|r-s|>delta} / (r-s)`. -/
def LLFPS2018Kernel1 (T ρ : ℝ → ℝ) (δ : ℝ) : ℝ × ℝ → ℝ :=
  (LLFPS2018Region δ).indicator fun rs => T rs.1 * ρ rs.1 * ρ rs.2 / (rs.1 - rs.2)

/-- Second truncated kernel `T(s) rho(r) rho(s) 1_{|r-s|>delta} / (r-s)`. -/
def LLFPS2018Kernel2 (T ρ : ℝ → ℝ) (δ : ℝ) : ℝ × ℝ → ℝ :=
  (LLFPS2018Region δ).indicator fun rs => T rs.2 * ρ rs.1 * ρ rs.2 / (rs.1 - rs.2)

/-- On the truncated region `|r-s|^{-1} <= delta^{-1}`, so the absolute value of the kernel with numerator `n` is at most
`delta^{-1} |n|`. -/
theorem LLFPCond_aux_S2018_norm_le {δ : ℝ} (hδ : 0 < δ) (n : ℝ ) {r s : ℝ} (h : |r - s| > δ) :
    ‖n / (r - s)‖ ≤ δ⁻¹ * |n| := by
  have hpos : 0 < |r - s| := hδ.trans h
  rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg n)
  exact inv_anti₀ hδ h.le

theorem LLFPS2018_kernel1_integrable {ρ T : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hρ0 : ∀ r, 0 ≤ ρ r)
    (hρ : Integrable ρ) (hT : AEStronglyMeasurable T volume)
    (hTρ : Integrable (fun r => |T r| * ρ r)) :
    Integrable (LLFPS2018Kernel1 T ρ δ) (volume.prod volume) := by
  have hmeas : AEMeasurable (LLFPS2018Kernel1 T ρ δ) (volume.prod volume) := by
    refine AEMeasurable.indicator ?_ (LLFPCond_aux_S2018_region_measurable δ)
    have h1 : AEMeasurable (fun rs : ℝ × ℝ => T rs.1) (volume.prod volume) :=
      hT.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : AEMeasurable (fun rs : ℝ × ℝ => ρ rs.1) (volume.prod volume) :=
      hρ.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h3 : AEMeasurable (fun rs : ℝ × ℝ => ρ rs.2) (volume.prod volume) :=
      hρ.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact ((h1.mul h2).mul h3).div (measurable_fst.sub measurable_snd).aemeasurable
  refine Integrable.mono' ((hTρ.mul_prod hρ).const_mul δ⁻¹) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun rs => ?_)
  by_cases h : rs ∈ LLFPS2018Region δ
  · rw [LLFPS2018Kernel1, indicator_of_mem h]
    refine (LLFPCond_aux_S2018_norm_le hδ _ h).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hρ0 rs.1), abs_of_nonneg (hρ0 rs.2)]
  · rw [LLFPS2018Kernel1, indicator_of_notMem h, norm_zero]
    exact mul_nonneg (inv_nonneg.2 hδ.le) (mul_nonneg (mul_nonneg (abs_nonneg _) (hρ0 _)) (hρ0 _))

theorem LLFPS2018_kernel2_integrable {ρ T : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hρ0 : ∀ r, 0 ≤ ρ r)
    (hρ : Integrable ρ) (hT : AEStronglyMeasurable T volume)
    (hTρ : Integrable (fun r => |T r| * ρ r)) :
    Integrable (LLFPS2018Kernel2 T ρ δ) (volume.prod volume) := by
  have hmeas : AEMeasurable (LLFPS2018Kernel2 T ρ δ) (volume.prod volume) := by
    refine AEMeasurable.indicator ?_ (LLFPCond_aux_S2018_region_measurable δ)
    have h1 : AEMeasurable (fun rs : ℝ × ℝ => T rs.2) (volume.prod volume) :=
      hT.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h2 : AEMeasurable (fun rs : ℝ × ℝ => ρ rs.1) (volume.prod volume) :=
      hρ.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h3 : AEMeasurable (fun rs : ℝ × ℝ => ρ rs.2) (volume.prod volume) :=
      hρ.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact ((h1.mul h2).mul h3).div (measurable_fst.sub measurable_snd).aemeasurable
  refine Integrable.mono' ((hρ.mul_prod hTρ).const_mul δ⁻¹) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun rs => ?_)
  by_cases h : rs ∈ LLFPS2018Region δ
  · rw [LLFPS2018Kernel2, indicator_of_mem h]
    refine (LLFPCond_aux_S2018_norm_le hδ _ h).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hρ0 rs.1), abs_of_nonneg (hρ0 rs.2)]
    ring
  · rw [LLFPS2018Kernel2, indicator_of_notMem h, norm_zero]
    exact mul_nonneg (inv_nonneg.2 hδ.le) (mul_nonneg (hρ0 _) (mul_nonneg (abs_nonneg _) (hρ0 _)))

/-- **Generic S2-018** (contract-free): both truncated kernels are absolutely integrable on `R^2`. -/
theorem LLFPS2018_kernels_integrable {ρ T : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hρ0 : ∀ r, 0 ≤ ρ r)
    (hρ : Integrable ρ) (hT : AEStronglyMeasurable T volume)
    (hTρ : Integrable (fun r => |T r| * ρ r)) :
    Integrable (LLFPS2018Kernel1 T ρ δ) (volume.prod volume) ∧
      Integrable (LLFPS2018Kernel2 T ρ δ) (volume.prod volume) :=
  ⟨LLFPS2018_kernel1_integrable hδ hρ0 hρ hT hTρ, LLFPS2018_kernel2_integrable hδ hρ0 hρ hT hTρ⟩

end LiebLiniger.FixedPeriod.Conditional
