import LiebLiniger.FixedPeriod.Conditional.Nls004G06aRaw
import LiebLiniger.FixedPeriod.Conditional.Nls004G26J
import LiebLiniger.FixedPeriod.Conditional.Nls004G25Dilation
import LiebLiniger.FixedPeriod.Conditional.NLS003Scaling
import LiebLiniger.FixedPeriod.Conditional.F0007Chain

/-!
# NLS-004 G26-D: period-`L` plane objects and unit free normalizers (SUPPORT-ONLY, author Nls004G26Core)

Definitions only (no hypothesis, no weakening) for the G26 packets of `nls004-gap/G26_G27_DESIGN.md`.
Coordinator decisions (notational): unit-side objects live in `PeriodL2 1` with real phases; the period-`L`
energy is the real `tsum` of `periodLocalCharge`; this file owns `freeZ` and `relativeZ`.

* `planeRealL L N z x = ∑ i, z i * ((√L)⁻¹ * exp (2π i m_i x / L))`: smooth `L`-periodic representative of
  `periodFourierFieldL2 L N z`;
* `energyL L c N z = ∑' j, coefficient c j * periodLocalCharge L (planeRealL L N z) j`;
* `rawZL`, `nuL`, `nuField`, `freeZL`, `relativeZL`: the period-`L` raw integral, plane law, its image in
  `PeriodL2 L`, free normalizer `∏ i, π / W(2π m_i / L)` and relative partition function;
* `freeZ b c N = ∏ i, π / rate b c m_i`, `relativeZ b c N = rawZ b c N / freeZ b c N`: unit-period analogues.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory NlsGge NlsGge.Weights NlsGge.Pilot
open LiebLiniger.FixedPeriod.Conditional.F0007Chain

/-- The real-line representative `x ↦ ∑ i, z i * ((√L)⁻¹ * exp (2π i m_i x / L))` of the period-`L`
finite Fourier field. -/
def planeRealL (L : ℝ) (N : ℕ) (z : FourierPlane N) (x : ℝ) : ℂ :=
  ∑ i : Fin (2 * N + 1), z i * ((Real.sqrt L : ℂ)⁻¹ *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (modeIndex N i : ℂ) * (x : ℂ) / (L : ℂ)))

/-- The period-`L` energy `∑' j, β_j Q_(2j)^{(L)}(planeRealL L N z)` (real `tsum`, totalized). -/
def energyL (L : ℝ) (c : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) : ℝ :=
  ∑' j : ℕ, coefficient c j * periodLocalCharge L (planeRealL L N z) j

/-- The period-`L` raw integral `∫ exp (-energyL) d(planeVolume N)`. -/
def rawZL (L : ℝ) (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∫ z : FourierPlane N, Real.exp (-(energyL L c N z)) ∂(planeVolume N)

/-- The period-`L` plane law `exp (-energyL) / rawZL` on the finite Fourier plane. -/
def nuL (L : ℝ) (c : ℕ → ℝ) (N : ℕ) : Measure (FourierPlane N) :=
  (planeVolume N).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-(energyL L c N z)) / rawZL L c N))

/-- The period-`L` plane law transported to `PeriodL2 L` by `periodFourierFieldL2 L N` (the measurable structure on `PeriodL2 L` is a class argument, as elsewhere
in the repo; the library supplies the Borel one). -/
def nuField (L : ℝ) [Fact (0 < L)] [MeasurableSpace (PeriodL2 L)] (c : ℕ → ℝ) (N : ℕ) :
    Measure (PeriodL2 L) :=
  (nuL L c N).map (periodFourierFieldL2 L N)

/-- The period-`L` free (Gaussian) normalizer `∏ i, π / W(2π m_i / L)`. -/
def freeZL (L : ℝ) (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ i : Fin (2 * N + 1), Real.pi / weight c (2 * Real.pi * (modeIndex N i : ℝ) / L)

/-- The period-`L` relative partition function `rawZL / freeZL`. -/
def relativeZL (L : ℝ) (c : ℕ → ℝ) (N : ℕ) : ℝ := rawZL L c N / freeZL L c N

/-- The unit-period free (Gaussian) normalizer `∏ i, π / rate b c m_i`. -/
def freeZ (b : ℝ) (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ i : Fin (2 * N + 1), Real.pi / rate b c (modeIndex N i)

/-- The unit-period relative partition function `rawZ / freeZ`. -/
def relativeZ (b : ℝ) (c : ℕ → ℝ) (N : ℕ) : ℝ := rawZ b c N / freeZ b c N

theorem planeRealL_def (L : ℝ) (N : ℕ) (z : FourierPlane N) (x : ℝ) :
    planeRealL L N z x = ∑ i : Fin (2 * N + 1), z i * ((Real.sqrt L : ℂ)⁻¹ *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (modeIndex N i : ℂ) * (x : ℂ) / (L : ℂ))) := rfl

theorem energyL_def (L : ℝ) (c : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) :
    energyL L c N z = ∑' j : ℕ, coefficient c j * periodLocalCharge L (planeRealL L N z) j := rfl

theorem freeZ_def (b : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    freeZ b c N = ∏ i : Fin (2 * N + 1), Real.pi / rate b c (modeIndex N i) := rfl

theorem relativeZ_def (b : ℝ) (c : ℕ → ℝ) (N : ℕ) : relativeZ b c N = rawZ b c N / freeZ b c N := rfl

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
