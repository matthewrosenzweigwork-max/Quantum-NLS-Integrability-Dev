import LiebLiniger.FixedPeriod.Conditional.NlsUnitSource
import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapter
import LiebLiniger.FixedPeriod.Atomic.NLS.LLFP_NLS_001
import LiebLiniger.FixedPeriod.Spectral.GGEWeights

/-! Supporting reflected unit-law bindings for LLFP-NLS-002. No claim acceptance. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory NlsGge NlsGge.Pilot NlsGge.Weights NlsGge.Measure
open NlsGge.ThirdConsultation NlsGge.HierarchyRiccati.Core
open scoped ENNReal Topology
namespace LiebLiniger.FixedPeriod.Conditional.NlsTwo
open Spectral GaussianPolar NlsUnit

local instance : MeasurableSpace NlsGge.GK38.Lib.L2Z := borel _
local instance : BorelSpace NlsGge.GK38.Lib.L2Z := ⟨rfl⟩

/-- The coefficient bounds are exactly those of the supplied NLS sequence. -/
def coefficientBounds {lo up : ℝ} (c : BoundedCoefficients lo up) : CoefficientBounds c.val where
  lower := lo
  upper := up
  lower_pos := c.property.1
  lower_le_upper := c.property.2.1
  lower_le := fun j => (c.property.2.2 j).1
  le_upper := fun j => (c.property.2.2 j).2

/-- Reflection changes neither the even full weight nor its zero mode. -/
theorem rate_neg {lo up : ℝ} (c : BoundedCoefficients lo up) (m : ℤ) :
    weight c.val (2 * Real.pi * ((-m : ℤ) : ℝ)) =
      weight c.val (2 * Real.pi * (m : ℝ)) := by
  simp only [Int.cast_neg, mul_neg, weight_even]

/-- Reindex any actual probability product by the reflection involution. -/
theorem infinitePi_reflect {X : Type*} [MeasurableSpace X] (μ : ℤ → Measure X)
    [∀ n, IsProbabilityMeasure (μ n)] :
    (Measure.infinitePi μ).map (fun x n => x (-n)) =
      Measure.infinitePi (fun n => μ (-n)) :=
  Measure.map_infinitePi_infinitePi_of_inj (Equiv.neg ℤ).injective

/-- The source Gaussian has the original LLFP reflected action law at L=1. -/
theorem gaussian_reflected_actions {lo up : ℝ} (c : BoundedCoefficients lo up) :
    (fullWeightSequenceGaussian c.val).map (fun z m => ‖z (-m)‖ ^ 2) =
      fullWeightActionLaw (coefficientBounds c) 1 := by
  have hm : Measurable (fun z : ℤ → ℂ => fun n => ‖z n‖ ^ 2) := by fun_prop
  have hr : Measurable (fun x : ℤ → ℝ => fun n => x (-n)) := by fun_prop
  change (countableComplexGaussian (fun n : ℤ => weight c.val (2 * Real.pi * (n : ℝ)))).map _ = _
  rw [show (fun z : ℤ → ℂ => fun m => ‖z (-m)‖ ^ 2) =
    (fun x : ℤ → ℝ => fun m => x (-m)) ∘ (fun z : ℤ → ℂ => fun n => ‖z n‖ ^ 2) from rfl,
    ← Measure.map_map hr hm,
    countableComplexGaussian_actions (fun n : ℤ => weight c.val (2 * Real.pi * (n : ℝ)))
      (fun n => weight_pos lo up c.val c.property.1 (fun j => (c.property.2.2 j).1)
        (fun j => (c.property.2.2 j).2) _)]
  let (n : ℤ) : IsProbabilityMeasure
      (expMeasure (weight c.val (2 * Real.pi * (n : ℝ)))) :=
    isProbabilityMeasure_expMeasure
      (weight_pos lo up c.val c.property.1 (fun j => (c.property.2.2 j).1)
        (fun j => (c.property.2.2 j).2) _)
  rw [infinitePi_reflect]
  simp only [rate_neg, fullWeightActionLaw, div_one]

/-- Absolute convergence is preserved before the real sum is reindexed. -/
theorem reflected_hasSum {f : ℤ → ℝ} {s : ℝ} (hf : HasSum f s) :
    HasSum (fun m : ℤ => f (-m)) s :=
  (Equiv.neg ℤ).hasSum_iff.mpr hf

theorem reflected_abs_summable {f : ℤ → ℝ} (hf : Summable (fun n => |f n|)) :
    Summable (fun m : ℤ => |f (-m)|) :=
  (Equiv.neg ℤ).summable_iff.mpr hf

/-- The actual almost-sure gap remainder is transported without infinite subtraction. -/
theorem reflected_gap_remainder_ae {lo up : ℝ} (c : BoundedCoefficients lo up) :
    ∀ᵐ z ∂fullWeightSequenceGaussian c.val,
      Summable (fun m : ℤ => |NlsGge.SpectralFoundations.gapRemainderTermE02_38
        (weight c.val) (I.physicalOfSequence z) (-m)|) ∧
      HasSum (fun m : ℤ => NlsGge.SpectralFoundations.gapRemainderTermE02_38
        (weight c.val) (I.physicalOfSequence z) (-m))
        (I.sequenceRemainder (weight c.val) z) := by
  filter_upwards [unit_gap_remainder_ae c] with z hz
  refine ⟨reflected_abs_summable hz.1, reflected_hasSum ?_⟩
  rw [hz.2]
  exact hz.1.of_abs.hasSum

/-- The unit law uses the inverse of exactly the adapter's `Phi_actual`. -/
theorem unitTargetLawL2_eq_Phi_actual_inverse {lo up : ℝ}
    (c : BoundedCoefficients lo up) :
    unitTargetLawL2 c = Measure.map Phi_actual.symm (unitWeightedGaussian c) :=
  unitTargetLawL2_eq_actual_inverse c

end LiebLiniger.FixedPeriod.Conditional.NlsTwo
