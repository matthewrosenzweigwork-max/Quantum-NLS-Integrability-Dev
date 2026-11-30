import Mathlib

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace NlsGge.Probability

theorem finite_measure_radon_nikodym {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hνμ : ν ≪ μ) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f μ ∧
      (∀ A, MeasurableSet A → ν A = ENNReal.ofReal (∫ x in A, f x ∂μ)) ∧
      (∫ x, f x ∂μ) = (ν univ).toReal ∧
      (∀ g : Ω → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable g μ →
        (∀ A, MeasurableSet A → ν A = ENNReal.ofReal (∫ x in A, g x ∂μ)) →
        g =ᵐ[μ] f) := by
  let f : Ω → ℝ := fun x => (ν.rnDeriv μ x).toReal
  have hfmeas : Measurable f := (Measure.measurable_rnDeriv ν μ).ennreal_toReal
  have hfpos : ∀ x, 0 ≤ f x := fun _ => ENNReal.toReal_nonneg
  have hfint : Integrable f μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (Measure.integrableOn_toReal_rnDeriv (μ := ν) (ν := μ)
        (s := univ) (measure_ne_top ν univ))
  have hfset : ∀ A, MeasurableSet A →
      ν A = ENNReal.ofReal (∫ x in A, f x ∂μ) := by
    intro A hA
    rw [show (∫ x in A, f x ∂μ) = (ν A).toReal from
      Measure.setIntegral_toReal_rnDeriv hνμ A]
    exact (ENNReal.ofReal_toReal (measure_ne_top ν A)).symm
  refine ⟨f, hfmeas, hfpos, hfint, hfset,
    Measure.integral_toReal_rnDeriv hνμ, ?_⟩
  intro g hgmeas hgpos hgint hgset
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => hgint.integrableOn) (fun s _ _ => hfint.integrableOn)
  intro s hs _
  have h := congrArg ENNReal.toReal ((hgset s hs).symm.trans (hfset s hs))
  simpa only [ENNReal.toReal_ofReal (setIntegral_nonneg hs (fun x _ => hgpos x)),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs (fun x _ => hfpos x))] using h

end NlsGge.Probability
