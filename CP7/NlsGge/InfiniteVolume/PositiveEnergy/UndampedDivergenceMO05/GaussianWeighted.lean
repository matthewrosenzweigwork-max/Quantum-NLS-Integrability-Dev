import NlsGge.Signed.PeriodicGaussian

/-!
# MO-05 helper (hard-chain): the physical Gaussian lives in the weighted carrier

`proof:MO-05` ("Choose 1/2 < s < 1 - 1/p. The Gaussian belongs almost surely to the weighted field
space"): for the actual physical Gaussian law (DEF-GAUSSIAN) at any positive period `L` and any
`s > 1/2`, almost every sample is the source-facing realization `convexFieldOfCoeffs` of a
coefficient vector of the finite-norm weighted Hilbert space `X_{S,s,L}` (DEF-WEIGHTED).
Reuses `ae_cmPhysicalCoefficients_range` (DEF-FOURIER-CAMERON-MARTIN) and
`convexFieldOfCoeffs_realizes` (DEF-WEIGHTED).
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO05

open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume

theorem ae_exists_weightedCoeffs (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs : 1 / 2 < s) (hp0 : 0 < p) :
    ∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
      ∃ c : WeightedCircle (convexSobolevWeight hp0 hsc s) L,
        convexFieldOfCoeffs hp0 hb hsc s hL c = u.val.toFun := by
  haveI : Fact (∀ ξ, 0 < evenSeries sc ξ) := ⟨IsConvexReference.evenSeries_pos hp0 hsc⟩
  have hmap := (physicalGaussianLaw_characterization p b hp hb sc hsc L hL).2.1
  have hz := NlsGge.Probability.ae_cmPhysicalCoefficients_range (evenSeries sc) L hL s hs
  have hz' : ∀ᵐ z ∂(physicalGaussianLaw p b hp hb sc hsc L hL).map (smoothFourierCoefficients L),
      z ∈ Set.range (NlsGge.Probability.cmPhysicalCoefficients (evenSeries sc) L s) := by
    rw [hmap]; exact hz
  have hu := ae_of_ae_map (measurable_smoothFourierCoefficients L).aemeasurable hz'
  filter_upwards [hu] with u hu
  rw [NlsGge.Probability.cmPhysicalCoefficients_range] at hu
  have hsum : Summable (fun n : ℤ =>
      NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries sc) L s n *
        ‖periodicFourierCoeff L u.val.toFun n‖ ^ 2) := by
    have := hu
    simp only [Set.mem_setOf_eq, smoothFourierCoefficients_eq_periodicFourierCoeff] at this
    exact this
  have hfin : periodicWeightedNormSq (convexSobolevWeight hp0 hsc s) L u.val.toFun < ⊤ := by
    unfold periodicWeightedNormSq coeffNormSq
    have hnn : ∀ n : ℤ, 0 ≤ NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries sc) L s n *
        ‖periodicFourierCoeff L u.val.toFun n‖ ^ 2 := fun n =>
      mul_nonneg ((NlsGge.Probability.cmPhysicalAmbientWeight_pos (evenSeries sc) L s).out n).le
        (sq_nonneg _)
    have heq : ∀ n : ℤ, ENNReal.ofReal ((convexSobolevWeight hp0 hsc s).toFun (freq L n)) *
        (‖periodicFourierCoeff L u.val.toFun n‖₊ : ℝ≥0∞) ^ 2 =
        ENNReal.ofReal (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries sc) L s n *
          ‖periodicFourierCoeff L u.val.toFun n‖ ^ 2) := by
      intro n
      rw [ENNReal.ofReal_mul ((NlsGge.Probability.cmPhysicalAmbientWeight_pos
        (evenSeries sc) L s).out n).le, ENNReal.ofReal_pow (norm_nonneg _)]
      congr 1
      congr 1
      exact (ENNReal.ofReal_coe_nnreal (p := ‖periodicFourierCoeff L u.val.toFun n‖₊)).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    exact ENNReal.ofReal_lt_top
  obtain ⟨c, -, hc⟩ := convexFieldOfCoeffs_realizes hp0 hb hsc s hL u.val.toFun
    (smoothPeriodic_contDiff L u).continuous u.2 hfin
  exact ⟨c, hc⟩

end NlsGge.InfiniteVolume.PositiveEnergy.MO05
