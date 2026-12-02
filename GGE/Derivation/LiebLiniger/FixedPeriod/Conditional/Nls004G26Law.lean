import LiebLiniger.FixedPeriod.Conditional.Nls004G26Raw
import NlsGge.Definitions.BorelL2

/-!
# NLS-004 G26f: finite-plane and field law transport (support-only)

The coefficient map is literally `z i ↦ (√L : ℂ) * z i`. The proof uses the
existing energy equality and real volume Jacobian, with the raw normalizer
scaled by `L^(2*N+1)`. The zero mode and `N = 0` remain included.

Binder interpretation: `L : ℝ` is the physical period, `hL` means `0 < L`.
The implicit real bounds `lo`, `up` and `c : BoundedCoefficients lo up` package
`0 < lo`, `lo ≤ up`, and `lo ≤ c.val j ≤ up` for every natural `j`.
`N : ℕ` selects the full `2*N+1` complex Fourier plane. The first equality is
between Borel measures on that plane, with the original ordinary product complex
volume densities on both sides. The second equality transports physical-volume
period-`L` fields by the same map `u(y) ↦ L*u(L*y)` into unit Haar L².

The G26d/e dependency is the byte-identical chain pin `ed750ede85862f8335e2d2c5f72a53012358ab78`;
its independent review is pending. These results do not assert campaign acceptance.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory NlsGge NlsGge.Weights NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal

/-- The original physical plane law scales to the geometric unit-period plane law. -/
theorem nuL_map_scale (L : ℝ) (hL : 0 < L) {lo up : ℝ}
    (c : BoundedCoefficients lo up) (N : ℕ) :
    (nuL L c.val N).map (fun z i => (Real.sqrt L : ℂ) * z i) =
      nuN (1 / L) (fun j => c.val j / L) N := by
  let S : FourierPlane N → FourierPlane N := fun z i => (Real.sqrt L : ℂ) * z i
  have hS : Measurable S := by fun_prop
  let d : BoundedCoefficients (lo / L) (up / L) :=
    ⟨fun j => c.val j / L, div_pos c.property.1 hL,
      div_le_div_of_nonneg_right c.property.2.1 hL.le,
      fun j => ⟨div_le_div_of_nonneg_right (c.property.2.2 j).1 hL.le,
        div_le_div_of_nonneg_right (c.property.2.2 j).2 hL.le⟩⟩
  let F : FourierPlane N → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (-(geomEnergy (1 / L) (fun j => c.val j / L) N z)) /
      rawZ (1 / L) (fun j => c.val j / L) N)
  have hF : Measurable F :=
    ((continuous_geomEnergy (lo / L) (up / L) (1 / L) (one_div_pos.mpr hL)
      d.property.1 d.property.2.1 d N).neg.rexp.div_const _).measurable.ennreal_ofReal
  have hZ : rawZL L c.val N ≠ 0 := (rawZL_pos L hL c N).ne'
  have hK : L ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ hL.ne'
  have hden (z : FourierPlane N) :
      ENNReal.ofReal (Real.exp (-(energyL L c.val N z)) / rawZL L c.val N) =
        ENNReal.ofReal (L ^ (2 * N + 1)) * F (S z) := by
    dsimp only [F, S]
    rw [geomEnergy_scale L hL c.val N, rawZ_scale L hL c N,
      ← ENNReal.ofReal_mul (pow_pos hL _).le]
    congr 1
    field_simp [hZ, hK]
  have hJac : L ^ (2 * N + 1) * L ^ (-(2 * (N : ℤ) + 1)) = 1 := by
    rw [show -(2 * (N : ℤ) + 1) = -((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, mul_inv_cancel₀ hK]
  ext s hs
  rw [Measure.map_apply hS hs, nuL, withDensity_apply _ (hS hs), nuN_def,
    withDensity_apply _ hs, ← lintegral_indicator (hS hs), ← lintegral_indicator hs]
  change (∫⁻ z, (S ⁻¹' s).indicator
    (fun z => ENNReal.ofReal (Real.exp (-(energyL L c.val N z)) / rawZL L c.val N)) z
      ∂(planeVolume N)) = ∫⁻ z, s.indicator F z ∂(planeVolume N)
  have hind : (S ⁻¹' s).indicator
      (fun z => ENNReal.ofReal (Real.exp (-(energyL L c.val N z)) / rawZL L c.val N)) =
      fun z => ENNReal.ofReal (L ^ (2 * N + 1)) * s.indicator F (S z) := by
    funext z
    by_cases hz : S z ∈ s
    · simp only [Set.indicator_of_mem (show z ∈ S ⁻¹' s from hz),
        Set.indicator_of_mem hz]
      exact hden z
    · simp only [Set.indicator_of_notMem (show z ∉ S ⁻¹' s from hz),
        Set.indicator_of_notMem hz, mul_zero]
  have hSF : Measurable (fun z => s.indicator F (S z)) := (hF.indicator hs).comp hS
  rw [hind, lintegral_const_mul _ hSF,
    lintegral_planeVolume_comp_sqrt_mul L hL N _ (hF.indicator hs),
    ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hL _).le, hJac,
    ENNReal.ofReal_one, one_mul]

-- The rescaling API spells the unit carrier with Haar measure directly,
-- whereas `PhysicalL2` spells the definitionally equal `spatialMeasure`.
local instance : MeasurableSpace
    (Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))) :=
  physicalL2MeasurableSpace

local instance : BorelSpace
    (Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))) :=
  physicalL2BorelSpace

local instance (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (F0007Chain.PeriodL2 L) := borel _

local instance (L : ℝ) [Fact (0 < L)] :
    BorelSpace (F0007Chain.PeriodL2 L) := ⟨rfl⟩

/-- The same physical period rescaling transports the finite Fourier field laws. -/
theorem nuField_map_SL (L : ℝ) [Fact (0 < L)] {lo up : ℝ}
    (c : BoundedCoefficients lo up) (N : ℕ) :
    (nuField L c.val N).map (periodRescaledPhysicalPotential L) =
      (nuN (1 / L) (fun j => c.val j / L) N).map (planeL2 N) := by
  let S : FourierPlane N → FourierPlane N := fun z i => (Real.sqrt L : ℂ) * z i
  have hS : Measurable S := by fun_prop
  have hfield : Continuous (periodFourierFieldL2 L N) := by
    unfold periodFourierFieldL2
    exact continuous_finsetSum Finset.univ
      (fun i _ => (continuous_apply i).smul continuous_const)
  have hSL : Measurable (periodRescaledPhysicalPotential L) := by
    have heq : periodRescaledPhysicalPotential L =
        ⇑(periodPhysicalRescalingCLM L) :=
      funext fun u =>
        (periodPhysicalRescalingCLM_apply L u).symm
    rw [heq]
    exact (periodPhysicalRescalingCLM L).continuous.measurable
  have hcomp : periodRescaledPhysicalPotential L ∘ periodFourierFieldL2 L N =
      planeL2 N ∘ S := by
    funext z
    exact periodRescaledPhysicalPotential_periodFourierFieldL2 L N z
  rw [nuField, Measure.map_map hSL hfield.measurable, hcomp]
  change (nuL L c.val N).map (planeL2 N ∘ S) =
    (nuN (1 / L) (fun j => c.val j / L) N).map (planeL2 N)
  rw [← Measure.map_map (measurable_planeL2 N) hS, nuL_map_scale L Fact.out c N]

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
