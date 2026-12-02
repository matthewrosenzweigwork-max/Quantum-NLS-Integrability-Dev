import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_008
import LiebLiniger.FixedPeriod.Discharged.S3033CompleteDischarged

/-! Finite exact charge vectors on the common occupation-label space.
Support-only S5-014 work. No source theorem or node acceptance is claimed.
The indices range over an arbitrary finite set, including zero.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped BoundedContinuousFunction Topology ENNReal BigOperators
namespace LiebLiniger.FixedPeriod.S5Charge
open Spectral Quantum S5003 S5005 Conditional S5Density

attribute [local instance] cfgMeasurableSpace cfgDiscreteMeasurableSpace

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- The exact scaled even eigenvalue vector of the Bethe label of a configuration. -/
def configChargeVector (ε : ℝ) (hε : 0 < ε) (F : Finset ℕ)
    (n : ℤ →₀ ℕ) : F → ℝ :=
  fun j => ε * ∑ a : Fin (configLabel n).1,
    (LLFPB5_G_canonicalRoots L ε hε (configLabel n).2 a) ^ (2 * j.val)

/-- The exact eigenvalue vector lifted to the original action space. -/
def labelChargeVector (F : Finset ℕ) (ε : ℝ) (E : ℤ → ℝ) : F → ℝ :=
  fun j => quantumEvenCharge L hc E j.val ε

theorem configChargeVector_measurable (ε : ℝ) (hε : 0 < ε) (F : Finset ℕ) :
    Measurable (configChargeVector L ε hε F) := measurable_of_countable _

/-- Positive epsilon uses exactly the existing admissible floor configuration. -/
theorem labelChargeVector_of_pos (F : Finset ℕ) (ε : ℝ) (hε : 0 < ε)
    (E : ℤ → ℝ) :
    labelChargeVector L hc F ε E =
      configChargeVector L ε hε F (occupationConfig L ε hc E) := by
  funext j
  exact quantumEvenCharge_of_pos L hc E j.val ε hε

theorem labelChargeVector_measurable (F : Finset ℕ) (ε : ℝ) :
    Measurable (labelChargeVector L hc F ε) := by
  by_cases hε : 0 < ε
  · have heq : labelChargeVector L hc F ε =
        configChargeVector L ε hε F ∘ occupationConfig L ε hc :=
      funext (labelChargeVector_of_pos L hc F ε hε)
    rw [heq]
    exact (configChargeVector_measurable L ε hε F).comp
      (occupationConfig_measurable L ε hε hc)
  · have heq : labelChargeVector L hc F ε = fun _ => 0 := by
      funext E j
      simp only [labelChargeVector, quantumEvenCharge, dite_eq_right hε, Pi.zero_apply]
    rw [heq]
    exact measurable_const

/-- The joint eigenvalue law under the exact quantum occupation law. -/
def quantumChargeLaw (ε : ℝ) (hε : 0 < ε) (c : ℕ → ℝ) (F : Finset ℕ) :
    Measure (F → ℝ) :=
  (quantumOccupationLaw L ε hε c).map (configChargeVector L ε hε F)

/-- The ENNReal density and the normalized real density are the same function. -/
theorem tiltedDensity_eq_quantumDensity (ε : ℝ) (hε : 0 < ε) :
    tiltedDensity L ε hε hc = fun E => ENNReal.ofReal (quantumDensity L hc ε E) := by
  funext E
  rw [quantumDensity_eq_labelDensity L hc ε hε E]
  rfl

/-- The exact joint charge law is the pushforward of the normalized lifted density.
This is a proved composition of the occupation law, not an assumed spectral law. -/
theorem quantumChargeLaw_eq_label_map (ε : ℝ) (hε : 0 < ε) (F : Finset ℕ) :
    quantumChargeLaw L ε hε c F =
      ((fullWeightActionLaw hc L).withDensity
        (fun E => ENNReal.ofReal (quantumDensity L hc ε E))).map
          (labelChargeVector L hc F ε) := by
  unfold quantumChargeLaw
  rw [← map_tilted_eq_quantumOccupationLaw L ε hε hc,
    Measure.map_map (configChargeVector_measurable L ε hε F)
      (occupationConfig_measurable L ε hε hc),
    tiltedDensity_eq_quantumDensity L hc ε hε]
  congr 1
  funext E
  exact (labelChargeVector_of_pos L hc F ε hε E).symm

/-- Bounded-continuous tests of the exact joint law have the lifted integral formula. -/
theorem integral_quantumChargeLaw (ε : ℝ) (hε : 0 < ε) (F : Finset ℕ)
    (f : (F → ℝ) →ᵇ ℝ) :
    ∫ x, f x ∂quantumChargeLaw L ε hε c F =
      ∫ E, quantumDensity L hc ε E * f (labelChargeVector L hc F ε E)
        ∂fullWeightActionLaw hc L := by
  rw [quantumChargeLaw_eq_label_map L hc ε hε F,
    integral_map (labelChargeVector_measurable L hc F ε).aemeasurable
      f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (quantumDensity_measurable L hc ε).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun E => by
    dsimp only
    rw [ENNReal.toReal_ofReal (by
      rw [quantumDensity_eq_labelDensity L hc ε hε]
      exact G001.labelDensity_nonneg L ε hε hc E), smul_eq_mul]

end LiebLiniger.FixedPeriod.S5Charge
