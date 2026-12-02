import LiebLiniger.FixedPeriod.Atomic.NLS.LLFP_NLS_001Radial
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact polar disintegration for the concrete complex Gaussian. All integrals
are nonnegative extended integrals; no integrability assumption or totalized
real integral is substituted for the joint action/phase law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set NlsGge.Measure
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.GaussianPolar

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Physical action and quotient-circle phase of the original complex coordinate. -/
def actionPhase (z : ℂ) : ℝ × AddCircle (2 * Real.pi) :=
  (‖z‖ ^ 2, ((Complex.arg z : ℝ) : AddCircle (2 * Real.pi)))

theorem measurable_actionPhase : Measurable actionPhase := by
  refine (measurable_norm.pow_const 2).prodMk ?_
  exact AddCircle.measurable_mk'.comp Complex.measurable_arg

/-- The exact polar chart computes both original variables on its domain. -/
theorem actionPhase_polar (p : ℝ × ℝ)
    (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :
    actionPhase (Complex.polarCoord.symm p) =
      (p.1 ^ 2, (p.2 : AddCircle (2 * Real.pi))) := by
  have hinv := Complex.polarCoord.right_inv hp
  rw [Complex.polarCoord_apply] at hinv
  have hn := congrArg Prod.fst hinv
  have ha := congrArg Prod.snd hinv
  change ‖Complex.polarCoord.symm p‖ = p.1 at hn
  change Complex.arg (Complex.polarCoord.symm p) = p.2 at ha
  simp only [actionPhase, hn, ha]

def radialActionMass (a : ℝ) (s : Set ℝ) : ℝ≥0∞ := by
  classical
  exact ∫⁻ r in Ioi (0 : ℝ),
    if r ^ 2 ∈ s then ENNReal.ofReal (r * (a / Real.pi * Real.exp (-a * r ^ 2))) else 0

def angularMass (t : Set (AddCircle (2 * Real.pi))) : ℝ≥0∞ := by
  classical
  exact ∫⁻ θ in Ioo (-Real.pi) Real.pi,
    if (θ : AddCircle (2 * Real.pi)) ∈ t then (1 : ℝ≥0∞) else 0

/-- Exact rectangular factorization from the actual Gaussian density and
polar Jacobian, with no joint independence premise. -/
theorem actionPhase_rectangle (a : ℝ) (ha : 0 < a)
    (s : Set ℝ) (hs : MeasurableSet s)
    (t : Set (AddCircle (2 * Real.pi))) (ht : MeasurableSet t) :
    (complexGaussian a).map actionPhase (s ×ˢ t) =
      radialActionMass a s * angularMass t := by
  classical
  rw [Measure.map_apply measurable_actionPhase (hs.prod ht),
    complexGaussian_density a ha,
    withDensity_apply _ (measurable_actionPhase (hs.prod ht)),
    ← lintegral_indicator (measurable_actionPhase (hs.prod ht)),
    ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  let F : ℝ → ℝ≥0∞ := fun r =>
    if r ^ 2 ∈ s then ENNReal.ofReal (r * (a / Real.pi * Real.exp (-a * r ^ 2))) else 0
  let G : ℝ → ℝ≥0∞ := fun θ =>
    if (θ : AddCircle (2 * Real.pi)) ∈ t then 1 else 0
  have hF : Measurable F := by
    apply Measurable.ite (hs.preimage (by fun_prop)) <;> fun_prop
  have hG : Measurable G := by
    apply Measurable.ite (ht.preimage AddCircle.measurable_mk') <;> fun_prop
  have hpoint : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 •
        (actionPhase ⁻¹' (s ×ˢ t)).indicator
          (fun z : ℂ => ENNReal.ofReal (a / Real.pi * Real.exp (-a * ‖z‖ ^ 2)))
          (Complex.polarCoord.symm p) = F p.1 * G p.2 := by
    intro p hp
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    have hab := actionPhase_polar p hp
    simp only [Set.indicator, Set.mem_preimage, hab, Set.mem_prod,
      smul_eq_mul, hn, F, G]
    by_cases hs1 : p.1 ^ 2 ∈ s <;> by_cases ht1 : (p.2 : AddCircle (2 * Real.pi)) ∈ t <;>
      simp [hs1, ht1, ENNReal.ofReal_mul hp.1.le]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpoint,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hF.aemeasurable hG.aemeasurable]
  rfl

end LiebLiniger.FixedPeriod.GaussianPolar
end
