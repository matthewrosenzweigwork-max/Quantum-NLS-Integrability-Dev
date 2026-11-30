import NlsGge.Signed.PhysicalPeriodScaling
import NlsGge.ThirdConsultation.G6.BirkhoffBasic
import NlsGge.Hierarchy.Positive.Definitions

/-! Literal encodings copied from the independently approved IN-PHYSICAL-PERIOD
statement, SHA256 155648f43b94006012db70866732aa58deab7f4c78c2314759144bdc88d15798.
The historical probe namespace is retained to preserve the exact reviewed types. -/
set_option autoImplicit false
open MeasureTheory
open NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal
noncomputable section
namespace NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe

/-- Actual L² class of v(y)=L*u(L*y), with the unit normalized Haar measure. -/
def unitL2 (L : ℝ) (u : SmoothPeriodic L) : PhysicalL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 (periodUnitize L u))

/-- The SAME concrete period-one Phi, with the source's physical normalization. -/
def physicalPhi (L : ℝ) (u : SmoothPeriodic L) (n : ℤ) : ℂ :=
  (Real.sqrt L : ℂ)⁻¹ * physicalBirkhoff (unitL2 L u) n

def physicalAction (L : ℝ) (u : SmoothPeriodic L) (n : ℤ) : ℝ :=
  ‖physicalPhi L u n‖ ^ 2

/-- Half trace of the actual ordered Dyson series on the PHYSICAL interval [0,L]. -/
def physicalHalfTrace (L : ℝ) (u : SmoothPeriodic L) (ζ : ℂ) : ℂ :=
  Matrix.trace (actualComplexZsDysonTsum u.val.toFun ζ L) / 2

/-- Imaginary quasimomentum boundary value, with k_L(ζ)~ζ, hence division by L. -/
def physicalHeight (L : ℝ) (u : SmoothPeriodic L) (lam : ℝ) : ℝ :=
  L⁻¹ * Real.arcosh (max 1 ‖physicalHalfTrace L u (lam : ℂ)‖)

/-- Labelled endpoints at πn/L, transported from the SAME unit spectral data. -/
def gapLower (L : ℝ) (u : SmoothPeriodic L) (n : ℤ) : ℝ :=
  actualGapLowerAllE02_38 (unitL2 L u) n / L

def gapUpper (L : ℝ) (u : SmoothPeriodic L) (n : ℤ) : ℝ :=
  actualGapUpperAllE02_38 (unitL2 L u) n / L

/-- Exact transformed coefficients of S_L(r)=L⁻¹*S(r/L), and also of W_L. -/
def scaledCoefficients (L : ℝ) (c : ℕ → ℝ) (j : ℕ) : ℝ := c j / L ^ (2 * j + 1)

/-- Enumerate every mode -N,...,N, including zero. -/
def mode (N : ℕ) (i : Fin (2 * N + 1)) : ℤ := (i.val : ℤ) - (N : ℤ)

abbrev Plane (N : ℕ) := Fin (2 * N + 1) → ℂ

/-- Physical orthonormal Fourier synthesis; products and charges are unprojected. -/
def planeField (L : ℝ) (N : ℕ) (z : Plane N) (x : ℝ) : ℂ :=
  (Real.sqrt L : ℂ)⁻¹ * ∑ i : Fin (2 * N + 1),
    z i * Complex.exp (((physicalFrequency L (mode N i) * x : ℝ) : ℂ) * Complex.I)

/-- Full charge-series convergence, not a hierarchy truncation. -/
def EnergySummable (c : ℕ → ℝ) (L : ℝ) (N : ℕ) : Prop :=
  ∀ z : Plane N, Summable (fun j : ℕ => c j * periodCharge j L (planeField L N z))

/-- Raw canonical integral is used only with the produced convergence witness. -/
def rawCanonical (c : ℕ → ℝ) (L : ℝ) (N : ℕ) (_h : EnergySummable c L N) : ℝ≥0∞ :=
  ∫⁻ z : Plane N, ENNReal.ofReal (Real.exp
    (-∑' j : ℕ, c j * periodCharge j L (planeField L N z)))

/-- Raw free Gaussian integral against ordinary product PLANAR Lebesgue measure. -/
def rawFree (S : ℝ → ℝ) (L : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ z : Plane N, ENNReal.ofReal (Real.exp
    (-∑ i : Fin (2 * N + 1), S (physicalFrequency L (mode N i)) * ‖z i‖ ^ 2))

end NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
