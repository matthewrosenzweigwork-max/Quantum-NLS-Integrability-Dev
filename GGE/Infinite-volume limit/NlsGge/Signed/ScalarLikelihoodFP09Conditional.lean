import NlsGge.Signed.ScalarLikelihoodFP09Limits
import NlsGge.Signed.ReferenceIndependenceFP07Conditional
import NlsGge.Signed.ScalarLikelihoodFP09Domain
import NlsGge.Signed.ScalarLikelihoodL1Uniqueness

/-!
# Scalar identification conditional on the exact approved FP-01 statement

The finite likelihoods are identified with FP-01's literal Fourier definitions.
Only the complete approved FP-01 statement may supply the L¹ existence step.
No unproved theorem is imported; the resulting assembly is conditional.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed

namespace NlsGge.Signed.Periodic.ScalarLikelihood

/-- FP-09's finite lifted density is the exact FP-01 density, using the
shared physical chart. The energy witnesses affect only the guarded domain. -/
theorem liftedFourierDensity_eq_fp01 (β σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : CP7FP09Probe.FourierEnergySummable β L hL N)
    (hE₁ : CP7FP07Probe.FourierEnergySummable β L N) (u : SmoothPeriodic L) :
    CP7FP09Probe.liftedFourierDensity β σ L hL N hE u =
      CP7FP07Probe.liftedFourierDensity β σ L N hE₁ u.val := by
  unfold CP7FP09Probe.liftedFourierDensity CP7FP07Probe.liftedFourierDensity
  rw [smoothFourierCoefficients_eq_periodicFourierCoeff]
  congr 1
  congr 1
  unfold CP7FP09Probe.fourierEnergy CP7FP07Probe.fullEnergy chargeEnergy
  apply congrArg Neg.neg
  apply tsum_congr
  intro j
  congr 2
  funext x
  exact FourierChart.fourierChart_toFun L hL N _ x

end NlsGge.Signed.Periodic.ScalarLikelihood

namespace NlsGge.Signed.Periodic
open CP7FP09Probe ScalarLikelihood

/-- The full approved FP-09 conclusion, conditional only on the entire
approved FP-01 statement. The unconditional FP-09 root remains open. -/
theorem scalar_likelihood_identity_of_fp01
    (hFP01 :
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β) (L : ℝ) (hL : 0 < L),
      -- every finite Fourier normalizer is a genuine positive finite number
      (∃ (hE : ∀ N : ℕ, CP7FP07Probe.FourierEnergySummable β L N),
        ∀ N : ℕ, 0 < CP7FP07Probe.fourierPartition β L N (hE N) ∧ CP7FP07Probe.fourierPartition β L N (hE N) < ⊤) ∧
      -- every finite-gap (active set Λ) normalizer is a genuine positive finite number
      (∀ Λ : Finset ℤ, ∃ hE : FiniteGap.FiniteGapEnergySummable β L hL Λ,
        0 < FiniteGap.finiteGapPartition β L hL Λ hE ∧ FiniteGap.finiteGapPartition β L hL Λ hE < ⊤) ∧
      -- one Borel probability μ_{W,L} on smooth fields: the Sobolev weak limit of the Fourier laws, unique
      (∃! μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧ CP7FP07Probe.IsFourierCanonicalLimit β L hL μ) ∧
      (∀ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ → CP7FP07Probe.IsFourierCanonicalLimit β L hL μ →
        -- every increasing finite-gap exhaustion: positive finite normalizers and Sobolev weak convergence to μ
        (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k : ℕ, n ∈ Λs k) →
          ∃ (hE : ∀ k : ℕ, FiniteGap.FiniteGapEnergySummable β L hL (Λs k))
            (hpos : ∀ k : ℕ, 0 < FiniteGap.finiteGapPartition β L hL (Λs k) (hE k))
            (hfin : ∀ k : ℕ, FiniteGap.finiteGapPartition β L hL (Λs k) (hE k) < ⊤),
            ∀ m : ℕ, 1 ≤ m → ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
              Tendsto (fun k : ℕ => ∫ u, G (physicalSobolevEmbedding L hL m u)
                  ∂(FiniteGap.finiteGapLaw β L hL (Λs k) (hE k) (hpos k) (hfin k)))
                atTop (𝓝 (∫ u, G (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
        -- weak convergence in the physical weighted space X_{S,s,L} = WeightedCircle (convexSobolevWeight … S s) L of DEF-WEIGHTED,
        -- for EACH convexifying reference S = W + a₀ + a₂ r² of β and each 1/2 < s < 1 - 1/p; laws on smooth fields are carried by X
        -- through its measurable field realization `smoothFromCoefficients` (same μ, same finite-gap laws)
        (∀ (a₀ a₂ : ℝ) (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
          ∃ ν : @Measure (NlsGge.InfiniteVolume.WeightedCircle
              (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) (borel _),
            @IsProbabilityMeasure _ (borel _) ν ∧
            @Measure.map _ _ (borel _) _ (smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL) ν = μ ∧
            (∃ (hE : ∀ N : ℕ, CP7FP07Probe.FourierEnergySummable β L N)
              (hpos : ∀ N : ℕ, 0 < CP7FP07Probe.fourierPartition β L N (hE N))
              (hfin : ∀ N : ℕ, CP7FP07Probe.fourierPartition β L N (hE N) < ⊤),
              ∀ G : BoundedContinuousFunction (NlsGge.InfiniteVolume.WeightedCircle
                  (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) ℝ,
                Tendsto (fun N : ℕ => ∫ z, G (CP7FP07Probe.coordsToCircle
                    (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L N z)
                    ∂(CP7FP07Probe.normalizedFourierCoordinateMeasure β L N (hE N) (hpos N) (hfin N)))
                  atTop (𝓝 (∫ x, G x ∂ν))) ∧
            (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k : ℕ, n ∈ Λs k) →
              ∃ (hE : ∀ k : ℕ, FiniteGap.FiniteGapEnergySummable β L hL (Λs k))
                (hpos : ∀ k : ℕ, 0 < FiniteGap.finiteGapPartition β L hL (Λs k) (hE k))
                (hfin : ∀ k : ℕ, FiniteGap.finiteGapPartition β L hL (Λs k) (hE k) < ⊤)
                (ν' : ℕ → @Measure (NlsGge.InfiniteVolume.WeightedCircle
                  (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) (borel _)),
                (∀ k : ℕ, @IsProbabilityMeasure _ (borel _) (ν' k) ∧
                  @Measure.map _ _ (borel _) _ (smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL) (ν' k) =
                    FiniteGap.finiteGapLaw β L hL (Λs k) (hE k) (hpos k) (hfin k)) ∧
                ∀ G : BoundedContinuousFunction (NlsGge.InfiniteVolume.WeightedCircle
                    (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) ℝ,
                  Tendsto (fun k : ℕ => ∫ x, G x ∂(ν' k)) atTop (𝓝 (∫ x, G x ∂ν)))) ∧
        -- likelihood representation for each convexifying reference S = W + a₀ + a₂ r²
        (∀ (a₀ a₂ : ℝ) (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)),
          ∃ (f : SmoothPeriodic L → ℝ) (hE : ∀ N : ℕ, CP7FP07Probe.FourierEnergySummable β L N),
            Measurable f ∧ (∀ u, 0 < f u) ∧
            Integrable f (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) ∧
            0 < ∫ u, f u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) ∧
            (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
                CP7FP07Probe.liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE N) u.val)
              (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)) ∧
            Tendsto (fun N : ℕ => ∫ u, |CP7FP07Probe.liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE N) u.val - f u|
                ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL))
              atTop (𝓝 0) ∧
            μ = (ENNReal.ofReal (∫ u, f u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)))⁻¹ •
              (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL).withDensity
                (fun u => ENNReal.ofReal (f u)))))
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
    (hrepresent μ hμ.1 hμ.2).2.2 a₀ a₂ hσ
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
    simpa only [hseq] using hL₁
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
