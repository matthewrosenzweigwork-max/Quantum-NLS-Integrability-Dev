import NlsGge.InfiniteVolume.Specification.SP05GrandAssembly
import NlsGge.Signed.FourierChartIdentification
import NlsGge.Signed.ScalarLikelihoodFP09Conditional
import NlsGge.Signed.IdentificationDefinitions
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.Signed.FiniteGapLimit

/-! ===== FP-09 general root `NlsGge.Signed.Periodic.scalar_likelihood_identity` (fp09-root-module, 2026-11-22).


VERBATIM, under that file's L10-14 file-level context. Part 2: the root, with the APPROVED statement text

`NlsGge.Specification.SP05Grand.fp01_signed_holds : FP01SignedStatement`. ===== -/

section FP09SignedConditional

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff
namespace NlsGge.Signed.Periodic
open CP7FP09Probe ScalarLikelihood

/-- FP-09 conclusion conditional on the amended FP-01 statement. -/
theorem scalar_likelihood_identity_of_fp01_signed
    (hFP01 : FP01SignedStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p) :
    let σ := physicalCorrection β a₀ a₂
    let w := convexSobolevWeight (lt_trans two_pos hp) hσ s
    let γ := physicalGaussianLaw p b hp hb σ hσ L hL
    -- All scalar sums are formed only after this produced absolute-convergence witness.
    ∃ hV : ∀ c : WeightedCircle w L,
        Summable (fun j : ℕ => |σ j * remainderOn w L j c|),
      -- Genuine derivative integrals, before using their values in the remainder.
      (∀ (c : WeightedCircle w L) (j : ℕ),
        IntervalIntegrable (fun x => ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2)
          volume 0 L) ∧
      Continuous (scalarOnDomain w L σ hV) ∧
      -- Existence of the common-Gaussian L¹ limit is asserted, not assumed.
      ∃ (hE : ∀ N : ℕ, FourierEnergySummable β L hL N) (f : SmoothPeriodic L → ℝ),
        Measurable f ∧ (∀ u, 0 < f u) ∧ Integrable f γ ∧
        (∀ N : ℕ, Integrable (liftedFourierDensity β σ L hL N (hE N)) γ) ∧
        Tendsto (fun N : ℕ => ∫ u, |liftedFourierDensity β σ L hL N (hE N) u - f u| ∂γ)
          atTop (𝓝 0) ∧
        -- An actual weighted representative, with exact smooth realization; no off-domain scalar value.
        (∀ᵐ u ∂γ, ∃ c : WeightedCircle w L,
          smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL c = u ∧
          f u = Real.exp (-scalarOnDomain w L σ hV c +
            a₀ * periodCharge 0 L u.val.toFun + a₂ * periodCharge 1 L u.val.toFun)) ∧
        -- The identity identifies ANY L¹ representative with this same scalar likelihood.
        (∀ g : SmoothPeriodic L → ℝ, Integrable g γ →
          Tendsto (fun N : ℕ => ∫ u, |liftedFourierDensity β σ L hL N (hE N) u - g u| ∂γ)
            atTop (𝓝 0) → g =ᵐ[γ] f) := by
  dsimp only
  obtain ⟨hV, hint, hcont, hE, hpoint⟩ :=
    ae_likelihood_projection_limit hp hb β hβ a₀ a₂ hσ L hL s hs₁ hs₂
  obtain ⟨_, _, ⟨μ, hμ, _⟩, hrepresent⟩ := hFP01 p b hp hb β hβ L hL
  obtain ⟨f, hE₁, hfm, hfp, hfi, _, hF₁, hL₁, _⟩ :=
    (hrepresent μ hμ.1 hμ.2).2.2 a₀ a₂ ha₀ ha₂ hσ
  have hseq (N : ℕ) : liftedFourierDensity β (physicalCorrection β a₀ a₂) L hL N (hE N) =
      fun u : SmoothPeriodic L => CP7FP07Probe.liftedFourierDensity β
        (physicalCorrection β a₀ a₂) L N (hE₁ N) u.val :=
    funext fun u => liftedFourierDensity_eq_fp01 β _ L hL N (hE N) (hE₁ N) u
  have hF (N : ℕ) : Integrable
      (liftedFourierDensity β (physicalCorrection β a₀ a₂) L hL N (hE N))
      (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) := by
    rw [hseq N]
    exact hF₁ N
  have hLf : Tendsto (fun N : ℕ => ∫ u,
      |liftedFourierDensity β (physicalCorrection β a₀ a₂) L hL N (hE N) u - f u|
      ∂physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)
      atTop (𝓝 0) := by
    have hL₁' : Tendsto (fun N : ℕ => ∫ u : SmoothPeriodic L,
        |CP7FP07Probe.liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE₁ N) u.val - f u|
        ∂physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) atTop (𝓝 0) := hL₁
    simpa only [hseq] using hL₁'
  refine ⟨hV, hint, hcont, hE, f, hfm, hfp, hfi, hF, hLf, ?_, ?_⟩
  · let realize := smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL
    let scalar := fun c => Real.exp (-scalarOnDomain
      (convexSobolevWeight (lt_trans two_pos hp) hσ s) L (physicalCorrection β a₀ a₂) hV c +
      a₀ * periodCharge 0 L (realize c).val.toFun + a₂ * periodCharge 1 L (realize c).val.toFun)
    have hD : ∀ᵐ u ∂physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL,
        ∃ c, realize c = u ∧ Tendsto
          (fun N => liftedFourierDensity β (physicalCorrection β a₀ a₂) L hL N (hE N) u)
          atTop (𝓝 (scalar c)) := by
      filter_upwards [hpoint] with u hu
      obtain ⟨c, hc, hlim⟩ := hu
      change realize c = u at hc
      exact ⟨c, hc, by simpa only [scalar, hc] using hlim⟩
    have hid := ae_exists_eq_of_tendstoInMeasure realize scalar
      (tendstoInMeasure_of_integral_abs_sub_tendsto hF hfi hLf) hD
    filter_upwards [hid] with u hu
    obtain ⟨c, hc, heq⟩ := hu
    exact ⟨c, hc, by simpa only [scalar, hc] using heq⟩
  · intro g hgi hLg
    exact ae_eq_of_integral_abs_sub_tendsto hF hgi hfi hLg hLf

end NlsGge.Signed.Periodic
end
end FP09SignedConditional

section FP09Root
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed

namespace NlsGge.Signed.Periodic
open CP7FP09Probe

/-- thm:FP-09, APPROVED statement e9f9a512 verbatim: proved from the proved signed FP-01 (`SP05Grand.fp01_signed_holds`). -/
theorem scalar_likelihood_identity
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p) :
    let σ := physicalCorrection β a₀ a₂
    let w := convexSobolevWeight (lt_trans two_pos hp) hσ s
    let γ := physicalGaussianLaw p b hp hb σ hσ L hL
    -- All scalar sums are formed only after this produced absolute-convergence witness.
    ∃ hV : ∀ c : WeightedCircle w L,
        Summable (fun j : ℕ => |σ j * remainderOn w L j c|),
      -- Genuine derivative integrals, before using their values in the remainder.
      (∀ (c : WeightedCircle w L) (j : ℕ),
        IntervalIntegrable (fun x => ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2)
          volume 0 L) ∧
      Continuous (scalarOnDomain w L σ hV) ∧
      -- Existence of the common-Gaussian L¹ limit is asserted, not assumed.
      ∃ (hE : ∀ N : ℕ, FourierEnergySummable β L hL N) (f : SmoothPeriodic L → ℝ),
        Measurable f ∧ (∀ u, 0 < f u) ∧ Integrable f γ ∧
        (∀ N : ℕ, Integrable (liftedFourierDensity β σ L hL N (hE N)) γ) ∧
        Tendsto (fun N : ℕ => ∫ u, |liftedFourierDensity β σ L hL N (hE N) u - f u| ∂γ)
          atTop (𝓝 0) ∧
        -- An actual weighted representative, with exact smooth realization; no off-domain scalar value.
        (∀ᵐ u ∂γ, ∃ c : WeightedCircle w L,
          smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL c = u ∧
          f u = Real.exp (-scalarOnDomain w L σ hV c +
            a₀ * periodCharge 0 L u.val.toFun + a₂ * periodCharge 1 L u.val.toFun)) ∧
        -- The identity identifies ANY L¹ representative with this same scalar likelihood.
        (∀ g : SmoothPeriodic L → ℝ, Integrable g γ →
          Tendsto (fun N : ℕ => ∫ u, |liftedFourierDensity β σ L hL N (hE N) u - g u| ∂γ)
            atTop (𝓝 0) → g =ᵐ[γ] f) := by
  exact scalar_likelihood_identity_of_fp01_signed NlsGge.Specification.SP05Grand.fp01_signed_holds
    p b hp hb β hβ L hL a₀ a₂ ha₀ ha₂ hσ s hs₁ hs₂

end NlsGge.Signed.Periodic
end
end FP09Root
