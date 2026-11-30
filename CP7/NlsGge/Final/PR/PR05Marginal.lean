import NlsGge.Signed.GaussianExpectationSummability
import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.Measure.ActualCountableGaussianFiniteRestriction
import NlsGge.Signed.Convexification
import NlsGge.Signed.ScalarRemainderTails
import NlsGge.Signed.ScalarLikelihoodFP09Limits
import NlsGge.Signed.IdentificationNormalizers
import NlsGge.Signed.IdentificationFP05Clauses
import NlsGge.Signed.FourierPartitionBoundPlane
import NlsGge.InfiniteVolume.Moments.ReferenceReservesGaussianRemainder
import NlsGge.InfiniteVolume.Moments.ReferenceReservesFourier
import NlsGge.Signed.FourierPartialParseval
import NlsGge.Signed.PeriodicInvarianceFourier
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.Signed.FourierPartitionBoundSchurFinal
import NlsGge.InfiniteVolume.Specification.SP05GrandAssembly
import NlsGge.InfiniteVolume.Moments.ReferenceReservesGapBounds
import NlsGge.InfiniteVolume.Moments.ReferenceReservesGaussianInterchange
import NlsGge.Signed.FP05Main
import NlsGge.Signed.FiniteGapLimitEnergy
import NlsGge.Final.PR.Chain

noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP09Probe
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
open scoped ENNReal
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP09Probe
open scoped ENNReal
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Pressure.MassAnchorConditional
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
--
/-! Owner-required Gaussian marginal characterization of the approved PR-05 definition `cutoffGaussian`

`|n| ≤ N` Fourier-coordinate marginal of the DEF-MASS-ANCHOR smooth-field law
`physicalGaussianLaw p b hp hb (physicalCorrection σ t 0) (mass_shift_convex …) L hL` (the law used in
`massShiftGaussianPressure`), the zero mode included; its precision on mode `n` is `S(2πn/L) + t > 0` and every
coordinate is the proper complex Gaussian with real-component variance `1/(2·precision)`, mean square
`1/precision`.  No new definitions; no hypotheses beyond those of the DEF-MASS-ANCHOR law. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Pressure.CP7PR05Draft
open MeasureTheory Filter Topology
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe

/-- The zero mode belongs to every cutoff index set. -/
theorem zero_mem_fourierModes (N : ℕ) : (0 : ℤ) ∈ fourierModes N := by
  simp [fourierModes]

/-- Marginal characterization: the cutoff Gaussian is the pushforward of the DEF-MASS-ANCHOR physical Gaussian
law at `S + t` (period `L`) under restriction of its orthonormal Fourier coefficients to `|n| ≤ N`. -/
theorem cutoffGaussian_eq_map_physicalGaussianLaw (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (t : ℝ) (ht : 0 ≤ t) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    cutoffGaussian σ t L N =
      (physicalGaussianLaw p b hp hb (physicalCorrection σ t 0)
          (NlsGge.Pressure.MassAnchorConditional.mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht)
          L hL).map
        (fun (u : SmoothPeriodic L) (n : {n : ℤ // n ∈ fourierModes N}) =>
          smoothFourierCoefficients L u n.1) := by
  obtain ⟨-, hmap, -⟩ := physicalGaussianLaw_characterization p b hp hb (physicalCorrection σ t 0)
    (NlsGge.Pressure.MassAnchorConditional.mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht) L hL
  have hcomp : (fun (u : SmoothPeriodic L) (n : {n : ℤ // n ∈ fourierModes N}) =>
      smoothFourierCoefficients L u n.1) =
      PR05Support.cutoffRestrict N ∘ smoothFourierCoefficients L := rfl
  rw [hcomp, ← Measure.map_map (PR05Support.measurable_cutoffRestrict N)
    (measurable_smoothFourierCoefficients L), hmap]
  exact (PR05Support.cutoff_map_restrict
    (fun n : ℤ => evenSeries (physicalCorrection σ t 0) (physicalFrequency L n)) N).symm

/-- Equivalently (R38 note D1), the cutoff Gaussian is the `|n| ≤ N` coordinate marginal of the countable Fourier
coordinate law `fourierCoordinateLaw (S+t) L`, which is the Fourier image of the DEF-MASS-ANCHOR law. -/
theorem cutoffGaussian_eq_map_fourierCoordinateLaw (σ : ℕ → ℝ) (t L : ℝ) (N : ℕ) :
    cutoffGaussian σ t L N =
      (fourierCoordinateLaw (evenSeries (physicalCorrection σ t 0)) L).map
        (fun (x : ℤ → ℂ) (n : {n : ℤ // n ∈ fourierModes N}) => x n.1) :=
  (PR05Support.cutoff_map_restrict
    (fun n : ℤ => evenSeries (physicalCorrection σ t 0) (physicalFrequency L n)) N).symm

/-- The precision of mode `n` is `S(2πn/L) + t`. -/
theorem cutoffGaussian_precision_eq (p b : ℝ) (hp : 2 < p) (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
    (t L : ℝ) (n : ℤ) :
    evenSeries (physicalCorrection σ t 0) (physicalFrequency L n) = evenSeries σ (physicalFrequency L n) + t :=
  NlsGge.Pressure.MassAnchorConditional.mass_shift_symbol (lt_trans two_pos hp) σ hσ t _

/-- The cutoff Gaussian is the product over `|n| ≤ N` of proper complex Gaussians of precision `S(2πn/L)+t`. -/
theorem cutoffGaussian_eq_finiteComplexGaussian_shift (p b : ℝ) (hp : 2 < p) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (t L : ℝ) (N : ℕ) :
    cutoffGaussian σ t L N = NlsGge.Measure.finiteComplexGaussian
      (fun n : {n : ℤ // n ∈ fourierModes N} => evenSeries σ (physicalFrequency L n) + t) := by
  unfold cutoffGaussian
  congr 1
  funext n
  exact cutoffGaussian_precision_eq p b hp σ hσ t L n

/-- Every precision is strictly positive for `t ≥ 0`. -/
theorem cutoffGaussian_precision_pos (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (t : ℝ) (ht : 0 ≤ t) (L : ℝ) (n : ℤ) :
    0 < evenSeries (physicalCorrection σ t 0) (physicalFrequency L n) :=
  NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans two_pos hp)
    (NlsGge.Pressure.MassAnchorConditional.mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht) _

/-- One-coordinate marginal: mode `n` is the proper complex Gaussian of precision `S(2πn/L)+t`. -/
theorem cutoffGaussian_map_eval (σ : ℕ → ℝ) (t L : ℝ) (N : ℕ) (n : {n : ℤ // n ∈ fourierModes N}) :
    (cutoffGaussian σ t L N).map (fun z : FourierCoordinates N => z n) =
      NlsGge.Measure.complexGaussian (evenSeries (physicalCorrection σ t 0) (physicalFrequency L n)) := by
  unfold cutoffGaussian NlsGge.Measure.finiteComplexGaussian
  exact (measurePreserving_eval
    (fun m : {n : ℤ // n ∈ fourierModes N} =>
      NlsGge.Measure.complexGaussian (evenSeries (physicalCorrection σ t 0) (physicalFrequency L m))) n).map_eq

/-- Variance convention: each real component of mode `n` has variance `1/(2·(S(2πn/L)+t))`. -/
theorem cutoffGaussian_componentVariance (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (t : ℝ) (ht : 0 ≤ t) (L : ℝ) (n : ℤ) :
    (NlsGge.Measure.componentVariance (evenSeries (physicalCorrection σ t 0) (physicalFrequency L n)) : ℝ) =
      1 / (2 * (evenSeries σ (physicalFrequency L n) + t)) := by
  rw [NlsGge.Measure.componentVariance_coe _ (cutoffGaussian_precision_pos p b hp hb σ hσ t ht L n),
    cutoffGaussian_precision_eq p b hp σ hσ t L n]

/-- Mean square of mode `n` under the cutoff Gaussian: `1/(S(2πn/L)+t)`. -/
theorem cutoffGaussian_integral_sqNorm (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (t : ℝ) (ht : 0 ≤ t) (L : ℝ) (N : ℕ)
    (n : {n : ℤ // n ∈ fourierModes N}) :
    (∫ z, ‖z n‖ ^ 2 ∂(cutoffGaussian σ t L N)) = 1 / (evenSeries σ (physicalFrequency L n) + t) := by
  have hm : Measurable (fun z : FourierCoordinates N => z n) := measurable_pi_apply n
  have h := integral_map (μ := cutoffGaussian σ t L N) hm.aemeasurable
    (f := fun w : ℂ => ‖w‖ ^ 2) (by fun_prop)
  rw [cutoffGaussian_map_eval] at h
  rw [← h, NlsGge.Measure.integral_complexGaussian_sqNorm _
    (cutoffGaussian_precision_pos p b hp hb σ hσ t ht L n), cutoffGaussian_precision_eq p b hp σ hσ t L n]

/-- Zero-mode marginal: precision `S(0) + t`. -/
theorem cutoffGaussian_zero_mode (σ : ℕ → ℝ) (t L : ℝ) (N : ℕ) :
    (cutoffGaussian σ t L N).map (fun z : FourierCoordinates N => z ⟨0, zero_mem_fourierModes N⟩) =
      NlsGge.Measure.complexGaussian (evenSeries (physicalCorrection σ t 0) 0) := by
  rw [cutoffGaussian_map_eval]
  simp [physicalFrequency]

/-- Formal statement. -/
theorem cutoffGaussian_marginal_characterization (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (t : ℝ) (ht : 0 ≤ t) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    cutoffGaussian σ t L N =
      (physicalGaussianLaw p b hp hb (physicalCorrection σ t 0)
          (NlsGge.Pressure.MassAnchorConditional.mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht)
          L hL).map
        (fun (u : SmoothPeriodic L) (n : {n : ℤ // n ∈ fourierModes N}) =>
          smoothFourierCoefficients L u n.1) ∧
    cutoffGaussian σ t L N = NlsGge.Measure.finiteComplexGaussian
      (fun n : {n : ℤ // n ∈ fourierModes N} => evenSeries σ (physicalFrequency L n) + t) ∧
    (0 : ℤ) ∈ fourierModes N ∧
    ∀ n : {n : ℤ // n ∈ fourierModes N},
      0 < evenSeries σ (physicalFrequency L n) + t ∧
      (cutoffGaussian σ t L N).map (fun z : FourierCoordinates N => z n) =
        NlsGge.Measure.complexGaussian (evenSeries σ (physicalFrequency L n) + t) ∧
      (NlsGge.Measure.componentVariance (evenSeries σ (physicalFrequency L n) + t) : ℝ) =
        1 / (2 * (evenSeries σ (physicalFrequency L n) + t)) ∧
      (∫ z, ‖z n‖ ^ 2 ∂(cutoffGaussian σ t L N)) = 1 / (evenSeries σ (physicalFrequency L n) + t) := by
  refine ⟨cutoffGaussian_eq_map_physicalGaussianLaw p b hp hb σ hσ t ht L hL N,
    cutoffGaussian_eq_finiteComplexGaussian_shift p b hp σ hσ t L N, zero_mem_fourierModes N, fun n => ?_⟩
  have hpos := cutoffGaussian_precision_pos p b hp hb σ hσ t ht L n
  have heq := cutoffGaussian_precision_eq p b hp σ hσ t L n
  rw [heq] at hpos
  refine ⟨hpos, ?_, NlsGge.Measure.componentVariance_coe _ hpos,
    cutoffGaussian_integral_sqNorm p b hp hb σ hσ t ht L N n⟩
  rw [cutoffGaussian_map_eval, heq]

end NlsGge.Pressure.CP7PR05Draft
end
