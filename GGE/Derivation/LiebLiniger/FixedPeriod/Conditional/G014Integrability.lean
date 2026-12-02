import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_001
import LiebLiniger.FixedPeriod.Conditional.S5012Envelope
import LiebLiniger.FixedPeriod.Quantum.WeylUnitary

/-! LLFP-G-014 support: integrability of the literal finite-charge polynomial,
including its Weyl diagonal, with the exact normalized density. No provider contract.
The operator trace-class claim is separate; see G014.NOTES.md. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional
open MeasureTheory NlsGge
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral
  LiebLiniger.FixedPeriod.EXT LiebLiniger.FixedPeriod.S5003
  LiebLiniger.FixedPeriod.S5005 LiebLiniger.FixedPeriod.G001
  LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped ENNReal InnerProductSpace
attribute [local instance] cfgMeasurableSpace cfgDiscreteMeasurableSpace

variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
  {c : ℕ → ℝ} (hc : CoefficientBounds c) (F : Finset ℕ) (P : MvPolynomial F ℂ)

/-- The joint spectral polynomial at the Bethe label of a finite occupation configuration. -/
def G014configPolynomial (n : ℤ →₀ ℕ) : ℂ :=
  MvPolynomial.eval (fun j : F =>
    ((ε * LLFPExtChargeEigenvalue L ε hε j (configLabel n).2 : ℝ) : ℂ)) P

/-- The polynomial of the actual quantum charges, using the accepted vacuum extension. -/
def G014actionPolynomial (E : ℤ → ℝ) : ℂ :=
  G014configPolynomial L ε hε F P (occupationConfig L ε hc E)

theorem G014actionPolynomial_measurable :
    Measurable (G014actionPolynomial L ε hε hc F P) :=
  (measurable_of_countable _).comp (occupationConfig_measurable L ε hε hc)

/-- Identification with the SAME canonical roots used in the S5-012 envelope. -/
theorem G014actionPolynomial_eq (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) :
    G014actionPolynomial L ε hε hc F P E =
      MvPolynomial.eval (fun j : F =>
        ((quantumCharge (admissibleActions L Fact.out hc E hE.1
          ((fullWeightActionSum_ne_top_iff hc L E hE.1).1 hE.2.ne)) j ε hε : ℝ) : ℂ)) P := by
  let D := admissibleActions L Fact.out hc E hE.1
    ((fullWeightActionSum_ne_top_iff hc L E hE.1).1 hE.2.ne)
  have hn : occupationConfig L ε hc E = D.configuration ε := by
    ext m
    exact admissibleOccupationConfiguration_apply hc L Fact.out ε E hE m
  unfold G014actionPolynomial G014configPolynomial
  rw [hn]
  apply congrArg (fun x : F → ℂ => MvPolynomial.eval x P)
  funext j
  unfold LLFPExtChargeEigenvalue
  rw [canonicalRoots_configLabel]
  rfl

theorem G014actionPolynomial_envelope :
    ∀ᵐ E ∂fullWeightActionLaw hc L,
      ‖G014actionPolynomial L ε hε hc F P E‖ ≤ chargePolyEnvelope L F P E := by
  filter_upwards [admissibleActionSet_ae hc L] with E hE
  rw [G014actionPolynomial_eq L ε hε hc F P E hE]
  exact LLFPS5012_quantum_envelope L Fact.out hc E hE.1
    ((fullWeightActionSum_ne_top_iff hc L E hE.1).1 hE.2.ne) F P ε hε

/-- Fixed-epsilon bound, with no small-epsilon restriction. -/
theorem G014labelDensity_le (E : ℤ → ℝ) :
    labelDensity L ε hε hc E ≤ (relativePartition L ε hε c)⁻¹ := by
  unfold labelDensity
  have he : Real.exp (-remainder L ε hε hc E) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (remainder_nonneg L ε hε hc E))
  simpa only [one_div] using
    (div_le_div_of_nonneg_right he (relativePartition_pos L ε hε hc).le)

/-- The absolute spectral polynomial is integrable against the normalized label density. -/
theorem G014weightedPolynomial_integrable :
    Integrable (fun E => (labelDensity L ε hε hc E : ℂ) *
      G014actionPolynomial L ε hε hc F P E) (fullWeightActionLaw hc L) := by
  have hG : Integrable (chargePolyEnvelope L F P) (fullWeightActionLaw hc L) := by
    simpa only [Real.rpow_one] using chargePolyEnvelope_moments hc L F Fact.out P 1 zero_le_one
  refine (hG.const_mul (relativePartition L ε hε c)⁻¹).mono'
    (((Complex.measurable_ofReal.comp (labelDensity_measurable L ε hε hc)).mul
      (G014actionPolynomial_measurable L ε hε hc F P)).aestronglyMeasurable) ?_
  filter_upwards [G014actionPolynomial_envelope L ε hε hc F P] with E hE
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (labelDensity_nonneg L ε hε hc E)]
  exact mul_le_mul (G014labelDensity_le L ε hε hc E) hE (norm_nonneg _)
    (inv_nonneg.mpr (relativePartition_pos L ε hε hc).le)

/-- Bounded observables need not commute with the charges. -/
theorem G014mixed_integrable
    (A : FockSpace (volume : Measure (AddCircle L)) →L[ℂ]
      FockSpace (volume : Measure (AddCircle L))) :
    Integrable (fun E => (labelDensity L ε hε hc E : ℂ) *
      G014actionPolynomial L ε hε hc F P E * betheDiagonal L ε hε hc A E)
      (fullWeightActionLaw hc L) := by
  refine ((G014weightedPolynomial_integrable L ε hε hc F P).norm.mul_const ‖A‖).mono'
    (((Complex.measurable_ofReal.comp (labelDensity_measurable L ε hε hc)).mul
      (G014actionPolynomial_measurable L ε hε hc F P)).mul
      ((measurable_configDiagonal L ε hε A).comp
        (occupationConfig_measurable L ε hε hc))).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun E => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_configDiagonal_le L ε hε A _) (norm_nonneg _)

/-- Supporting integrability assertion for arbitrary complex finite charge polynomials
and the source Weyl operator. This is not the full G-014 trace-class theorem. -/
theorem LLFPG014_integrability_support
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Integrable (fun E => labelDensity L ε hε hc E *
      ‖G014actionPolynomial L ε hε hc F P E‖) (fullWeightActionLaw hc L) ∧
    Integrable (fun E => (labelDensity L ε hε hc E : ℂ) *
      G014actionPolynomial L ε hε hc F P E *
      betheDiagonal L ε hε hc (exponentialWeyl (volume : Measure (AddCircle L)) ε f) E)
      (fullWeightActionLaw hc L) := by
  refine ⟨?_, G014mixed_integrable L ε hε hc F P _⟩
  simpa only [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (labelDensity_nonneg L ε hε hc _)] using
    (G014weightedPolynomial_integrable L ε hε hc F P).norm

end LiebLiniger.FixedPeriod.Conditional
