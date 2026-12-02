import LiebLiniger.FixedPeriod.Quantum.PeriodFourierConvention
import NlsGge.GK38.PairPotential
import Mathlib.MeasureTheory.Function.L2Space

/-! The literal GK unit-cover representatives realize the physical complex
L² inner product. Integrability is established before the integral identity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.Pilot NlsGge.GK38
open LiebLiniger.FixedPeriod.Quantum
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The same unit physical L² fields have integrable products on the actual
real period and their cover integral is exactly the physical inner product. -/
theorem physicalUnit_cover_inner_integrable_and_eq (f g : PhysicalL2) :
    IntervalIntegrable (fun t : ℝ => star (coverRep38 f t) * coverRep38 g t)
      volume 0 1 ∧
    (∫ t in (0 : ℝ)..1, star (coverRep38 f t) * coverRep38 g t) = inner ℂ f g := by
  let m : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let p : ℝ → PhysicalCircle := fun t => (t : PhysicalCircle)
  have hp : MeasurePreserving p m spatialMeasure := by
    simpa only [p, m, PhysicalCircle, spatialMeasure, zero_add, periodOne_volume_eq_haar] using
      (AddCircle.measurePreserving_mk (1 : ℝ) 0)
  have hc : Integrable (fun x : PhysicalCircle => inner ℂ (f x) (g x)) spatialMeasure :=
    L2.integrable_inner f g
  have hcomp : Integrable (fun t : ℝ => inner ℂ (f (p t)) (g (p t))) m := by
    exact hp.integrable_comp_of_integrable hc
  have hae : (fun t : ℝ => inner ℂ (f (p t)) (g (p t))) =ᵐ[m]
      (fun t : ℝ => star (coverRep38 f t) * coverRep38 g t) := by
    filter_upwards [ae_restrict_of_ae (coverRep38_ae_phys f),
      ae_restrict_of_ae (coverRep38_ae_phys g)] with t hf hg
    change inner ℂ (f (t : PhysicalCircle)) (g (t : PhysicalCircle)) = _
    rw [hf, hg]
    simp only [RCLike.inner_apply', starRingEnd_apply]
  have hi : Integrable (fun t : ℝ => star (coverRep38 f t) * coverRep38 g t) m :=
    hcomp.congr hae
  have hmap : (∫ x : PhysicalCircle, inner ℂ (f x) (g x) ∂spatialMeasure) =
      ∫ t : ℝ, inner ℂ (f (p t)) (g (p t)) ∂m := by
    let F : PhysicalCircle → ℂ := fun x => inner ℂ (f x) (g x)
    have hF : AEStronglyMeasurable F (Measure.map p m) := by
      rw [hp.map_eq]
      exact hc.aestronglyMeasurable
    have hm := congrArg (fun ν : Measure PhysicalCircle => ∫ x, F x ∂ν) hp.map_eq
    have hchange := integral_map hp.measurable.aemeasurable hF
    change (∫ x : PhysicalCircle, F x ∂spatialMeasure) = ∫ t : ℝ, F (p t) ∂m
    exact hm.symm.trans hchange
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  · rw [intervalIntegral.integral_of_le zero_le_one, L2.inner_def]
    exact (integral_congr_ae hae.symm).trans hmap.symm
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
