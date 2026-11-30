import NlsGge.Signed.IdentificationFP05Assembly

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff

/-! ===== VERBATIM COPY: lines 13-14 (opens, wrapped in a section) and 16-85 (FP01SignedStatement) of sp05_c2_fp09.lean (sha256 5c363881b4415fefaa5d3920866e83146cf2c08b8a7829077a3a9912b82b689e; the statement text is that of SIGN-RESTORE-20261120/FP01_signs.lean lines 210-272) ===== -/
section FP01Copy
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff

namespace NlsGge.Signed.Periodic
open CP7FP01Probe

/-- The approved amended FP-01 statement (sign binders `0 ≤ a₀`, `0 ≤ a₂` in the two reference-dependent clauses). -/
def FP01SignedStatement : Prop :=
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
                (fun u => ENNReal.ofReal (f u))))

end NlsGge.Signed.Periodic

end FP01Copy
end
