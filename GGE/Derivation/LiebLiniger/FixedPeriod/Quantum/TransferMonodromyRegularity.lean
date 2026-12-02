import LiebLiniger.FixedPeriod.Quantum.TransferVolterraSeries
import LiebLiniger.FixedPeriod.Quantum.TransferSymbolSeries
import LiebLiniger.FixedPeriod.Quantum.VolterraTransferCentered

/-! Q1-008 consumes the actual constructed centered monodromy from Q1-007.
All estimates and summability proofs are supplied by the checked coefficient
series. The pointwise trace identity transports those results to the SAME field.
The source discriminant identity is a separate obligation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ContDiff Topology
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- Equality of the genuine centered endpoint-trace function and its already
summable physical coefficient series, with no monodromy identity as a premise. -/
theorem transferCenteredTrace_eq_symbolSeries (ζ : ℂ) :
    (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
      Matrix.trace (transferDysonCentered L ζ u (L / 2))) =
        transferSymbolSeries L ζ := by
  funext u
  exact (transferDysonCentered_endpoint_trace L ζ u).trans
    (transferDysonTrace_eq_transferSymbolSeries L ζ u)

/-- The actual endpoint trace is smooth to every real order on physical L². -/
theorem transferCenteredTrace_contDiff_real (ζ : ℂ) :
    ContDiff ℝ ∞ (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
      Matrix.trace (transferDysonCentered L ζ u (L / 2))) := by
  rw [transferCenteredTrace_eq_symbolSeries]
  exact transferSymbolSeries_contDiff_real L ζ

/-- Every real derivative of the actual trace is the convergent derivative
series of the SAME source coefficients. -/
theorem transferCenteredTrace_iteratedFDeriv (d : ℕ) (ζ : ℂ) :
    iteratedFDeriv ℝ d (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
      Matrix.trace (transferDysonCentered L ζ u (L / 2))) =
        transferSymbolDerivativeSeries L d ζ := by
  rw [transferCenteredTrace_eq_symbolSeries]
  exact transferSymbolSeries_iteratedFDeriv L d ζ

/-- Source uniformity on every full physical field ball and compact spectral
set, with its actual trace derivatives as the limit, including order zero. -/
theorem transferCenteredTrace_uniform_derivatives
    (d : ℕ) {R : ℝ} (hR : 0 ≤ R) (K : Set ℂ) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N (z : ℂ × Lp ℂ 2 (volume : Measure (AddCircle L))) =>
        ∑ r ∈ Finset.range N, iteratedFDeriv ℝ d (transferSymbolCoefficient L z.1 r) z.2)
      (fun z => iteratedFDeriv ℝ d
        (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
          Matrix.trace (transferDysonCentered L z.1 u (L / 2))) z.2)
      atTop (K ×ˢ Metric.closedBall 0 R) := by
  simpa only [transferCenteredTrace_eq_symbolSeries] using
    transferSymbolSeries_uniform_derivatives L d hR K hK

end LiebLiniger.FixedPeriod.Quantum
