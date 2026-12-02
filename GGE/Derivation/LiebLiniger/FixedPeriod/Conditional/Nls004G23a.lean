import LiebLiniger.FixedPeriod.Conditional.Nls004G01
import LiebLiniger.FixedPeriod.Atomic.NLS.LLFP_NLS_001
import NlsGge.Measure.CountableSupport

/-!
# G23a: the literal admissible action set and its geometric product law

Support only. The Tonelli calculation is transported through the accepted exact
Gaussian action law, not through an abstract distribution hypothesis. Mathlib
`ProbabilityTheory.expMeasure a = gammaMeasure 1 a` has density
`a * exp (-a*x)` on `0 ≤ x`. Its mean is `1/a`, here inherited from the
checked Gaussian square-norm moment and the exact action pushforward.

Search provenance: pinned Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612,
Apache-2.0, Probability/Distributions/Exponential.lean and Analysis/PSeries.lean;
imported NLS closure at 5f82a1b1c9ff8f6569756bbc4e8d9dca0a573775.
`CountableSupport.summable_japaneseBracket_rpow_neg` uses
`Real.summable_abs_int_rpow`; zero is retained in the actual series.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory NlsGge.Pilot NlsGge.Measure
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

/-- The source's literal admissibility predicate on all raw real actions. -/
def admissibleSet {lo up : ℝ} (b : ℝ) (d : BoundedCoefficients lo up) :
    Set (ℤ → ℝ) :=
  {E | (∀ m, 0 ≤ E m) ∧
    Summable (fun m => rate b d.val m * E m * jn m ^ (-(3 / 2 : ℝ)))}

/-- The actual product exponential action law, with rate rather than scale. -/
def PW {lo up : ℝ} (b : ℝ) (d : BoundedCoefficients lo up) : Measure (ℤ → ℝ) :=
  Measure.infinitePi (fun n : ℤ => expMeasure (rate b d.val n))

/-- Extended nonnegative energy, kept extended until finiteness is proved. -/
def admissibleEnergy {lo up : ℝ} (b : ℝ) (d : BoundedCoefficients lo up)
    (E : ℤ → ℝ) : ℝ≥0∞ :=
  ∑' m : ℤ, ENNReal.ofReal (rate b d.val m * E m * jn m ^ (-(3 / 2 : ℝ)))

private theorem rate_positive {lo up : ℝ} (b : ℝ) (d : BoundedCoefficients lo up)
    (n : ℤ) : 0 < rate b d.val n :=
  V_pos lo up b d.property.1 d.property.2.1 d (2 * Real.pi * (n : ℝ))

private theorem decay_nonnegative (n : ℤ) : 0 ≤ jn n ^ (-(3 / 2 : ℝ)) :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

private theorem energy_measurable {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) : Measurable (admissibleEnergy b d) := by
  unfold admissibleEnergy
  exact Measurable.tsum (fun n => by fun_prop)

private theorem energy_finite_iff {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m) :
    admissibleEnergy b d E ≠ ⊤ ↔
      Summable (fun m => rate b d.val m * E m * jn m ^ (-(3 / 2 : ℝ))) := by
  constructor
  · intro h
    have hs := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp
      (show (∑' m : ℤ, ((rate b d.val m * E m *
        jn m ^ (-(3 / 2 : ℝ))).toNNReal : ℝ≥0∞)) ≠ ⊤ from h)
    exact hs.congr (fun m => Real.coe_toNNReal _
      (mul_nonneg (mul_nonneg (rate_positive b d m).le (hE m)) (decay_nonnegative m)))
  · exact fun h => h.tsum_ofReal_ne_top

private theorem nonnegative_measurable :
    MeasurableSet {E : ℤ → ℝ | ∀ m : ℤ, 0 ≤ E m} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun m : ℤ =>
    (show MeasurableSet {E : ℤ → ℝ | 0 ≤ E m} from
      measurableSet_le measurable_const (measurable_pi_apply m)))

/-- Borel measurability for the product sigma algebra on raw action sequences. -/
theorem measurableSet_admissibleSet {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) : MeasurableSet (admissibleSet b d) := by
  have heq : admissibleSet b d = {E : ℤ → ℝ | ∀ m, 0 ≤ E m} ∩
      {E | admissibleEnergy b d E ≠ ⊤} := by
    ext E
    exact and_congr_right (fun hE => (energy_finite_iff b d E hE).symm)
  rw [heq]
  apply MeasurableSet.inter
  · exact nonnegative_measurable
  · exact (energy_measurable b d) (measurableSet_singleton (⊤ : ℝ≥0∞)).compl

instance PW_probability {lo up : ℝ} (b : ℝ) (d : BoundedCoefficients lo up) :
    IsProbabilityMeasure (PW b d) := by
  have : ∀ n : ℤ, IsProbabilityMeasure (expMeasure (rate b d.val n)) :=
    fun n => isProbabilityMeasure_expMeasure (rate_positive b d n)
  unfold PW
  infer_instance

private theorem decay_summable :
    Summable (fun n : ℤ => jn n ^ (-(3 / 2 : ℝ))) :=
  summable_japaneseBracket_rpow_neg (3 / 2) (by norm_num)

private theorem energy_actions {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) (z : ℤ → ℂ) :
    admissibleEnergy b d (fun m => ‖z m‖ ^ 2) =
      sequenceEnergy (fun m => rate b d.val m * jn m ^ (-(3 / 2 : ℝ))) z := by
  unfold admissibleEnergy sequenceEnergy
  apply tsum_congr
  intro m
  congr 1
  ring

/-- Tonelli and the exact exponential means cancel every geometric rate. -/
theorem lintegral_admissibleEnergy {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) :
    (∫⁻ E, admissibleEnergy b d E ∂PW b d) =
      ∑' m : ℤ, ENNReal.ofReal (jn m ^ (-(3 / 2 : ℝ))) := by
  change (∫⁻ E, admissibleEnergy b d E ∂Measure.infinitePi
    (fun m : ℤ => expMeasure (rate b d.val m))) = _
  rw [← LiebLiniger.FixedPeriod.GaussianPolar.countableComplexGaussian_actions
    (rate b d.val) (rate_positive b d)]
  rw [lintegral_map (energy_measurable b d) (by fun_prop)]
  simp_rw [energy_actions]
  rw [lintegral_sequenceEnergy (rate b d.val)
    (fun m => rate b d.val m * jn m ^ (-(3 / 2 : ℝ)))
    (rate_positive b d)
    (fun m => mul_nonneg (rate_positive b d m).le (decay_nonnegative m))]
  apply tsum_congr
  intro m
  congr 1
  exact mul_div_cancel_left₀ _ (ne_of_gt (rate_positive b d m))

/-- The literal admissible action set has full product-exponential probability. -/
theorem ae_mem_admissibleSet {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) : ∀ᵐ E ∂PW b d, E ∈ admissibleSet b d := by
  have hfin : ∀ᵐ E ∂PW b d, admissibleEnergy b d E < ⊤ := by
    apply ae_lt_top (energy_measurable b d)
    rw [lintegral_admissibleEnergy]
    exact decay_summable.tsum_ofReal_ne_top
  have hnonneg : ∀ᵐ E ∂PW b d, ∀ m, 0 ≤ E m := by
    change ∀ᵐ E ∂Measure.infinitePi (fun m : ℤ => expMeasure (rate b d.val m)), _
    rw [← LiebLiniger.FixedPeriod.GaussianPolar.countableComplexGaussian_actions
      (rate b d.val) (rate_positive b d)]
    have hm : Measurable (fun z : ℤ → ℂ => fun n : ℤ => ‖z n‖ ^ 2) := by fun_prop
    apply (ae_map_iff hm.aemeasurable nonnegative_measurable).2
    exact Filter.Eventually.of_forall (fun z m => sq_nonneg ‖z m‖)
  filter_upwards [hnonneg, hfin] with E hE hfinE
  exact ⟨hE, (energy_finite_iff b d E hE).1 hfinE.ne⟩

end LiebLiniger.FixedPeriod.Conditional.Nls004
