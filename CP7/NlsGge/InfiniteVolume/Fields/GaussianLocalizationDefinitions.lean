import NlsGge.Signed.GaussianSupport
import NlsGge.Signed.SymbolEstimates
import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology ContDiff
noncomputable section

namespace NlsGge.Thermodynamic
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed.Periodic

namespace GaussianLocalization

/-- Literal compact Gevrey class in thm:ST-07. -/
def CompactGevrey (σ : ℝ) (χ : ℝ → ℝ) : Prop :=
  IsGevrey σ χ ∧ HasCompactSupport χ

/-- Physical, rather than 2π-normalized, line Fourier transform. -/
def cutoffFourier (χ : ℝ → ℝ) (r : ℝ) : ℂ :=
  ∫ x : ℝ, (χ x : ℂ) * Complex.exp (-((r * x : ℝ) : ℂ) * Complex.I)

/-- Recenter the physical patch at h onto its fixed auxiliary circle. -/
def localizedField (χ : ℝ → ℝ) (h : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun x => (χ x : ℂ) * f (x + h)

/-- Nonnegative extended Fourier energy on an auxiliary circle. -/
def localizedEnergy (w : PositiveWeight) (T : ℝ) (χ : ℝ → ℝ)
    (h : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  cellWeightedNormSq w T (localizedField χ h f)

/-- Tail strictly above frequency R; R=0 omits just the zero mode. -/
def localizedTail (w : PositiveWeight) (T R : ℝ) (χ : ℝ → ℝ)
    (h : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∑' n : ℤ, if R < |freq T n| then
    ENNReal.ofReal (w.toFun (freq T n)) *
      (‖cellFourierCoeff T (localizedField χ h f) n‖₊ : ℝ≥0∞) ^ 2 else 0

/-- The real CM energy, with the essential factor two. -/
def intrinsicEnergy (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
    (T : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  2 * cellWeightedNormSq (sobolevWeight S hS 0) T f

/-- Literal derivative series Qχ. Convergence is a theorem conclusion. -/
def precisionTest (sc : ℕ → ℝ) (χ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x

/-- Harmonicity in the Gevrey test sense, including actual integrability. -/
def GevreyHarmonic (sc : ℕ → ℝ) (σ : ℝ) (I : Set ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ χ : ℝ → ℝ, CompactGevrey σ χ → tsupport χ ⊆ I →
    Integrable (fun x => f x * (precisionTest sc χ x : ℂ)) ∧
    (∫ x : ℝ, f x * (precisionTest sc χ x : ℂ)) = 0

/-- Observations are the actual smooth restriction, not arbitrary σ-fields. -/
@[instance_reducible] def observedSigma (L : ℝ) (O : TopologicalSpace.Opens ℝ) :
    MeasurableSpace (SmoothPeriodic L) :=
  MeasurableSpace.comap
    (fun u : SmoothPeriodic L => SmoothField.restrict (show O ≤ ⊤ from le_top) u.val)
    (borel (SmoothField O))

/-- Finite real evaluations, retaining both real components. -/
def realEvaluations {L : ℝ} {k : ℕ} (x : Fin k → ℝ)
    (f : SmoothPeriodic L → ℝ → ℂ) (u : SmoothPeriodic L) :
    EuclideanSpace ℝ (Fin k × Bool) :=
  WithLp.toLp 2 (fun i => if i.2 then (f u (x i.1)).re else (f u (x i.1)).im)

end GaussianLocalization
end NlsGge.Thermodynamic
