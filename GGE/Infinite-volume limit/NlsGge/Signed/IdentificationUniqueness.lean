import NlsGge.Signed.IdentificationDefinitions
import NlsGge.Signed.ReferenceIndependenceTrace

/-!
# FP-01: uniqueness of the Fourier canonical limit law (hard-chain, round 40)

Dependency-independent part of `thm:FP-01` (third clause, uniqueness half): two Borel probability laws on smooth
`L`-periodic fields which are both Sobolev weak limits of the Fourier canonical laws (`IsFourierCanonicalLimit`) agree.
Already the `H¹` tests determine the law: `measure_eq_of_physicalH1_test_limits` (built, `ReferenceIndependenceTrace`:
the `H¹` embedding is a measurable embedding of the smooth fields, so bounded continuous `H¹` tests separate finite laws).
The two limit predicates carry their own normalizer witnesses; these are proofs, so the two Fourier sequences coincide.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology

namespace NlsGge.Signed.Periodic.CP7FP01Probe

theorem fourierCanonicalLimit_unique (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    {μ ν : Measure (SmoothPeriodic L)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsFourierCanonicalLimit β L hL μ) (hν : IsFourierCanonicalLimit β L hL ν) : μ = ν := by
  obtain ⟨hE, hpos, hfin, h1⟩ := hμ
  obtain ⟨hE', hpos', hfin', h2⟩ := hν
  exact NlsGge.Signed.Periodic.ReferenceIndependence.measure_eq_of_physicalH1_test_limits L hL
    (fun N G => ∫ z, G (physicalSobolevEmbedding L hL 1 (fourierSmooth L hL.ne' N z))
      ∂(normalizedFourierCoordinateMeasure β L N (hE N) (hpos N) (hfin N)))
    (fun G => h1 1 le_rfl G) (fun G => h2 1 le_rfl G)

/-- The uniqueness half of the `∃!` clause of `thm:FP-01`. -/
theorem fourierCanonicalLimit_unique' (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) :
    ∀ μ ν : Measure (SmoothPeriodic L), (IsProbabilityMeasure μ ∧ IsFourierCanonicalLimit β L hL μ) →
      (IsProbabilityMeasure ν ∧ IsFourierCanonicalLimit β L hL ν) → μ = ν := by
  rintro μ ν ⟨hμp, hμ⟩ ⟨hνp, hν⟩
  exact fourierCanonicalLimit_unique β L hL hμ hν

end NlsGge.Signed.Periodic.CP7FP01Probe
