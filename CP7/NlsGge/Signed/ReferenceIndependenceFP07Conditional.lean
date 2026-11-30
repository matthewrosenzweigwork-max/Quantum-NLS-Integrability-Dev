import NlsGge.Signed.ReferenceIndependenceFP07Uniqueness
import NlsGge.Signed.FiniteGapChartDensity

/-!
# FP-07 assembly conditional on the complete approved FP-01 statement

The sole additional premise is the whole approved FP-01 command type, copied
literally using the identical Fourier definitions. No FP-01 theorem is proved
or imported here. This result is conditional and does not certify FP-07.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff

namespace NlsGge.Signed.Periodic.CP7FP07Probe

/-- Literal approved FP-01 finite-coordinate inclusion. -/
def coordsToCircle (w : NlsGge.InfiniteVolume.PositiveWeight) (L : ℝ) (N : ℕ) (z : FourierCoordinates N) :
    NlsGge.InfiniteVolume.WeightedCircle w L :=
  ⟨fun n => if h : n ∈ fourierModes N then z ⟨n, h⟩ else 0, by
    show Memℓp (NlsGge.Pilot.weightedCoordinates _ _) 2
    refine Memℓp.of_exponent_ge (memℓp_zero ?_) (by simp)
    refine (fourierModes N).finite_toSet.subset ?_
    intro n hn
    by_contra h
    apply hn
    simp only [NlsGge.Pilot.weightedCoordinates]
    rw [Finset.mem_coe] at h
    rw [dif_neg h, mul_zero]⟩

end NlsGge.Signed.Periodic.CP7FP07Probe

namespace NlsGge.Signed.Periodic
open CP7FP07Probe

/-- The exact FP-07 existence, convergence and reference-law equality conclusions,
conditional only on the entire approved FP-01 statement below. -/
theorem reference_independent_law_of_fp01
    (hFP01 :
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β) (L : ℝ) (hL : 0 < L),
      -- every finite Fourier normalizer is a genuine positive finite number
      (∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N),
        ∀ N : ℕ, 0 < fourierPartition β L N (hE N) ∧ fourierPartition β L N (hE N) < ⊤) ∧
      -- every finite-gap (active set Λ) normalizer is a genuine positive finite number
      (∀ Λ : Finset ℤ, ∃ hE : FiniteGap.FiniteGapEnergySummable β L hL Λ,
        0 < FiniteGap.finiteGapPartition β L hL Λ hE ∧ FiniteGap.finiteGapPartition β L hL Λ hE < ⊤) ∧
      -- one Borel probability μ_{W,L} on smooth fields: the Sobolev weak limit of the Fourier laws, unique
      (∃! μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧ IsFourierCanonicalLimit β L hL μ) ∧
      (∀ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ → IsFourierCanonicalLimit β L hL μ →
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
        (∀ (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
          ∃ ν : @Measure (NlsGge.InfiniteVolume.WeightedCircle
              (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) (borel _),
            @IsProbabilityMeasure _ (borel _) ν ∧
            @Measure.map _ _ (borel _) _ (smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL) ν = μ ∧
            (∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N)
              (hpos : ∀ N : ℕ, 0 < fourierPartition β L N (hE N))
              (hfin : ∀ N : ℕ, fourierPartition β L N (hE N) < ⊤),
              ∀ G : BoundedContinuousFunction (NlsGge.InfiniteVolume.WeightedCircle
                  (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) ℝ,
                Tendsto (fun N : ℕ => ∫ z, G (coordsToCircle
                    (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L N z)
                    ∂(normalizedFourierCoordinateMeasure β L N (hE N) (hpos N) (hfin N)))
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
        (∀ (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)),
          ∃ (f : SmoothPeriodic L → ℝ) (hE : ∀ N : ℕ, FourierEnergySummable β L N),
            Measurable f ∧ (∀ u, 0 < f u) ∧
            Integrable f (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) ∧
            0 < ∫ u, f u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) ∧
            (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
                liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE N) u.val)
              (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)) ∧
            Tendsto (fun N : ℕ => ∫ u, |liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE N) u.val - f u|
                ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL))
              atTop (𝓝 0) ∧
            μ = (ENNReal.ofReal (∫ u, f u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)))⁻¹ •
              (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL).withDensity
                (fun u => ENNReal.ofReal (f u))))) :
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ), IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L),
    ∀ (a₀₁ a₂₁ : ℝ) (ha₀₁ : 0 ≤ a₀₁) (ha₂₁ : 0 ≤ a₂₁) (hS₁ : IsConvexReference p b (physicalCorrection β a₀₁ a₂₁)),
    ∀ (a₀₂ a₂₂ : ℝ) (ha₀₂ : 0 ≤ a₀₂) (ha₂₂ : 0 ≤ a₂₂) (hS₂ : IsConvexReference p b (physicalCorrection β a₀₂ a₂₂)),
    let S₁ := physicalCorrection β a₀₁ a₂₁
    let S₂ := physicalCorrection β a₀₂ a₂₂
    let γ₁ := physicalGaussianLaw p b hp hb S₁ hS₁ L hL
    let γ₂ := physicalGaussianLaw p b hp hb S₂ hS₂ L hL
    ∃! μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧ IsFourierCanonicalLimit β L hL μ ∧
      ∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N)
        (f₁ f₂ : SmoothPeriodic L → ℝ),
        Measurable f₁ ∧ Measurable f₂ ∧
        (∀ u, 0 < f₁ u) ∧ (∀ u, 0 < f₂ u) ∧
        Integrable f₁ γ₁ ∧ Integrable f₂ γ₂ ∧
        0 < ∫ u, f₁ u ∂γ₁ ∧ 0 < ∫ u, f₂ u ∂γ₂ ∧
        (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
          liftedFourierDensity β S₁ L N (hE N) u.val) γ₁) ∧
        (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
          liftedFourierDensity β S₂ L N (hE N) u.val) γ₂) ∧
        Tendsto (fun N : ℕ => ∫ u,
          |liftedFourierDensity β S₁ L N (hE N) u.val - f₁ u| ∂γ₁) atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => ∫ u,
          |liftedFourierDensity β S₂ L N (hE N) u.val - f₂ u| ∂γ₂) atTop (𝓝 0) ∧
        let μ₁ := (ENNReal.ofReal (∫ u, f₁ u ∂γ₁))⁻¹ •
          γ₁.withDensity (fun u => ENNReal.ofReal (f₁ u))
        let μ₂ := (ENNReal.ofReal (∫ u, f₂ u ∂γ₂))⁻¹ •
          γ₂.withDensity (fun u => ENNReal.ofReal (f₂ u))
        IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
        IsFourierCanonicalLimit β L hL μ₁ ∧ IsFourierCanonicalLimit β L hL μ₂ ∧
        μ₁ = μ ∧ μ₂ = μ ∧ μ₁ = μ₂ := by
  intro p b hp hb β hβ L hL a₀₁ a₂₁ ha₀₁ ha₂₁ hS₁ a₀₂ a₂₂ ha₀₂ ha₂₂ hS₂
  dsimp only
  obtain ⟨_, _, ⟨μ, hμ, huniq⟩, hrepresent⟩ := hFP01 p b hp hb β hβ L hL
  obtain ⟨f₁, hE₁, hm₁, hp₁, hi₁, hz₁, hfi₁, hlim₁, hrep₁⟩ :=
    (hrepresent μ hμ.1 hμ.2).2.2 a₀₁ a₂₁ ha₀₁ ha₂₁ hS₁
  obtain ⟨f₂, _hE₂, hm₂, hp₂, hi₂, hz₂, hfi₂, hlim₂, hrep₂⟩ :=
    (hrepresent μ hμ.1 hμ.2).2.2 a₀₂ a₂₂ ha₀₂ ha₂₂ hS₂
  refine ⟨μ, ⟨hμ.1, hμ.2, hE₁, f₁, f₂, hm₁, hm₂, hp₁, hp₂,
    hi₁, hi₂, hz₁, hz₂, hfi₁, hfi₂, hlim₁, hlim₂, ?_⟩, ?_⟩
  · rw [← hrep₁, ← hrep₂]
    exact ⟨hμ.1, hμ.1, hμ.2, hμ.2, rfl, rfl, rfl⟩
  · intro ν hν
    exact huniq ν ⟨hν.1, hν.2.1⟩

end NlsGge.Signed.Periodic
