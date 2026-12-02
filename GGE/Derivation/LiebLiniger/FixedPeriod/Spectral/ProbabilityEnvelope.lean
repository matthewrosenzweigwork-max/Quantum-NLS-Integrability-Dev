import LiebLiniger.FixedPeriod.Spectral.ProbabilityMoments
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Small exponential moments and all finite moments under the actual full-weight
product law. Real sums below represent the nonnegative sums on the almost-sure
summability set proved before using their moments. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Spectral

open NlsGge NlsGge.Weights MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {c : ℕ → ℝ}

def realWeightedActionSum (d : ℤ → ℝ≥0) (E : ℤ → ℝ) : ℝ :=
  ∑' m : ℤ, (d m : ℝ) * E m

lemma realWeightedActionSum_measurable (d : ℤ → ℝ≥0) :
    Measurable (realWeightedActionSum d) :=
  Measurable.tsum (fun m => by fun_prop)

lemma realWeightedActionSum_nonnegative_ae (b : CoefficientBounds c) (L : ℝ)
    (d : ℤ → ℝ≥0) :
    ∀ᵐ E ∂fullWeightActionLaw b L, 0 ≤ realWeightedActionSum d E := by
  filter_upwards [fullWeightActionLaw_nonnegative_ae b L] with E hE
  exact tsum_nonneg (fun m => mul_nonneg (d m).coe_nonneg (hE m))

/-- A summable nonnegative rate ratio always admits a strictly positive
parameter satisfying the uniform half-unit condition of the source. -/
theorem weighted_actions_small_exponential_moment (b : CoefficientBounds c) (L : ℝ)
    (d : ℤ → ℝ≥0)
    (hd : Summable (fun m : ℤ =>
      (d m : ℝ) / weight c (2 * Real.pi * (m : ℝ) / L))) :
    ∃ η : ℝ≥0, 0 < η ∧
      Integrable (fun E : ℤ → ℝ => Real.exp ((η : ℝ) * realWeightedActionSum d E))
        (fullWeightActionLaw b L) := by
  let q : ℤ → ℝ := fun m => (d m : ℝ) / weight c (2 * Real.pi * (m : ℝ) / L)
  have hq (m : ℤ) : 0 ≤ q m := div_nonneg (d m).coe_nonneg
    (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _).le
  let S : ℝ := ∑' m : ℤ, q m
  have hS : 0 ≤ S := tsum_nonneg hq
  let η : ℝ≥0 := ⟨(2 * (1 + S))⁻¹, by positivity⟩
  have hη : 0 < η := by change 0 < (2 * (1 + S))⁻¹; positivity
  refine ⟨η, hη, (weighted_actions_countable_mgf b L d η hd ?_).1⟩
  intro m
  have hm : q m ≤ S := by
    have hh := hd.sum_le_tsum ({m} : Finset ℤ) (fun n hn => hq n)
    simpa only [Finset.sum_singleton] using hh
  change (2 * (1 + S))⁻¹ * (d m : ℝ) /
    weight c (2 * Real.pi * (m : ℝ) / L) ≤ 1 / 2
  rw [mul_div_assoc]
  change (2 * (1 + S))⁻¹ * q m ≤ 1 / 2
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + S))).2
  linarith only [hm]

/-- Every nonnegative real moment of a summable weighted action sum is finite.
The negative exponential is bounded by one on the already identified
almost-sure nonnegative representative. -/
theorem weighted_actions_all_moments (b : CoefficientBounds c) (L : ℝ)
    (d : ℤ → ℝ≥0)
    (hd : Summable (fun m : ℤ =>
      (d m : ℝ) / weight c (2 * Real.pi * (m : ℝ) / L)))
    (p : ℝ) (hp : 0 ≤ p) :
    Integrable (fun E : ℤ → ℝ => (realWeightedActionSum d E) ^ p)
      (fullWeightActionLaw b L) := by
  obtain ⟨η, hη, hi⟩ := weighted_actions_small_exponential_moment b L d hd
  have hηR : 0 < (η : ℝ) := hη
  have hm := realWeightedActionSum_measurable d
  have hneg : Integrable
      (fun E : ℤ → ℝ => Real.exp (-(η : ℝ) * realWeightedActionSum d E))
      (fullWeightActionLaw b L) := by
    apply (integrable_const (1 : ℝ)).mono' (hm.const_mul (-(η : ℝ))).exp.aestronglyMeasurable
    filter_upwards [realWeightedActionSum_nonnegative_ae b L d] with E hE
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr η.coe_nonneg) hE
  exact integrable_rpow_of_integrable_exp_mul hηR.ne' hi hneg hp

theorem weighted_actions_memLp (b : CoefficientBounds c) (L : ℝ)
    (d : ℤ → ℝ≥0)
    (hd : Summable (fun m : ℤ =>
      (d m : ℝ) / weight c (2 * Real.pi * (m : ℝ) / L)))
    (p : ℝ) (hp : 0 < p) :
    MemLp (realWeightedActionSum d) (ENNReal.ofReal p) (fullWeightActionLaw b L) := by
  apply (integrable_norm_rpow_iff (realWeightedActionSum_measurable d).aestronglyMeasurable
    (by simpa only [ne_eq, ENNReal.ofReal_eq_zero] using not_le.mpr hp)
    ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal hp.le]
  apply (weighted_actions_all_moments b L d hd p hp.le).congr
  filter_upwards [realWeightedActionSum_nonnegative_ae b L d] with E hE
  rw [Real.norm_eq_abs, abs_of_nonneg hE]

def polynomialActionCoefficients (L s : ℝ) (m : ℤ) : ℝ≥0 :=
  ⟨(1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s, Real.rpow_nonneg (by positivity) _⟩

def massActionCoefficients : ℤ → ℝ≥0 := fun _ => 1

def energyActionCoefficients (L : ℝ) (m : ℤ) : ℝ≥0 :=
  ⟨(2 * Real.pi * (m : ℝ) / L) ^ 2, sq_nonneg _⟩

def fullWeightActionCoefficients (b : CoefficientBounds c) (L : ℝ) (m : ℤ) : ℝ≥0 :=
  ⟨weight c (2 * Real.pi * (m : ℝ) / L) /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ),
    div_nonneg (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _).le
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)⟩

lemma polynomial_action_ratio_summable (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (s : ℝ) : Summable (fun m : ℤ => (polynomialActionCoefficients L s m : ℝ) /
      weight c (2 * Real.pi * (m : ℝ) / L)) :=
  weight_polynomial_reciprocal_summable b L hL s

lemma mass_action_ratio_summable (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L) :
    Summable (fun m : ℤ => (massActionCoefficients m : ℝ) /
      weight c (2 * Real.pi * (m : ℝ) / L)) := by
  change Summable (fun m : ℤ => 1 / weight c (2 * Real.pi * (m : ℝ) / L))
  simpa only [Real.rpow_zero] using weight_polynomial_reciprocal_summable b L hL 0

lemma energy_action_ratio_summable (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L) :
    Summable (fun m : ℤ => (energyActionCoefficients L m : ℝ) /
      weight c (2 * Real.pi * (m : ℝ) / L)) := by
  apply (polynomial_action_ratio_summable b L hL 1).of_nonneg_of_le
    (fun m => div_nonneg (sq_nonneg _)
      (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _).le)
  intro m
  change (2 * Real.pi * (m : ℝ) / L) ^ 2 / _ ≤
    (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ (1 : ℝ) / _
  rw [Real.rpow_one]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _).le

lemma fullWeight_action_ratio_summable (b : CoefficientBounds c) (L : ℝ) :
    Summable (fun m : ℤ => (fullWeightActionCoefficients b L m : ℝ) /
      weight c (2 * Real.pi * (m : ℝ) / L)) := by
  apply japaneseBracket_reciprocal_summable.congr
  intro m
  change 1 / (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) =
    (weight c (2 * Real.pi * (m : ℝ) / L) /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) /
        weight c (2 * Real.pi * (m : ℝ) / L)
  field_simp [(weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _).ne']

/-- S4-020: polynomial sums, M, H and the unchanged S_W have a small
positive exponential moment, and every finite nonnegative real moment. -/
theorem source_action_sum_moments (b : CoefficientBounds c) (L : ℝ) (_hL : 0 < L)
    (d : ℤ → ℝ≥0)
    (hd : Summable (fun m : ℤ => (d m : ℝ) / weight c (2 * Real.pi * (m : ℝ) / L))) :
    (∀ᵐ E ∂fullWeightActionLaw b L, Summable (fun m : ℤ => (d m : ℝ) * E m)) ∧
    (∃ η : ℝ≥0, 0 < η ∧ Integrable
      (fun E : ℤ → ℝ => Real.exp ((η : ℝ) * realWeightedActionSum d E))
      (fullWeightActionLaw b L)) ∧
    ∀ p : ℝ, 0 ≤ p → Integrable
      (fun E : ℤ → ℝ => (realWeightedActionSum d E) ^ p) (fullWeightActionLaw b L) :=
  ⟨weighted_actions_summable_ae b L d hd,
    weighted_actions_small_exponential_moment b L d hd,
    weighted_actions_all_moments b L d hd⟩

theorem polynomial_actions_small_exponential_moment (b : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (s : ℝ) :
    ∃ η : ℝ≥0, 0 < η ∧ Integrable (fun E : ℤ → ℝ => Real.exp
      ((η : ℝ) * realWeightedActionSum (polynomialActionCoefficients L s) E))
      (fullWeightActionLaw b L) :=
  weighted_actions_small_exponential_moment b L _ (polynomial_action_ratio_summable b L hL s)

theorem polynomial_actions_all_moments (b : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (s p : ℝ) (hp : 0 ≤ p) :
    Integrable (fun E : ℤ → ℝ =>
      (realWeightedActionSum (polynomialActionCoefficients L s) E) ^ p)
      (fullWeightActionLaw b L) :=
  weighted_actions_all_moments b L _ (polynomial_action_ratio_summable b L hL s) p hp

theorem mass_energy_fullWeight_small_exponential_moments (b : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) :
    (∃ η : ℝ≥0, 0 < η ∧ Integrable (fun E : ℤ → ℝ => Real.exp
      ((η : ℝ) * realWeightedActionSum massActionCoefficients E)) (fullWeightActionLaw b L)) ∧
    (∃ η : ℝ≥0, 0 < η ∧ Integrable (fun E : ℤ → ℝ => Real.exp
      ((η : ℝ) * realWeightedActionSum (energyActionCoefficients L) E))
      (fullWeightActionLaw b L)) ∧
    (∃ η : ℝ≥0, 0 < η ∧ Integrable (fun E : ℤ → ℝ => Real.exp
      ((η : ℝ) * realWeightedActionSum (fullWeightActionCoefficients b L) E))
      (fullWeightActionLaw b L)) :=
  ⟨weighted_actions_small_exponential_moment b L _ (mass_action_ratio_summable b L hL),
    weighted_actions_small_exponential_moment b L _ (energy_action_ratio_summable b L hL),
    weighted_actions_small_exponential_moment b L _ (fullWeight_action_ratio_summable b L)⟩

theorem mass_energy_fullWeight_all_moments (b : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (p : ℝ) (hp : 0 ≤ p) :
    Integrable (fun E : ℤ → ℝ => (realWeightedActionSum massActionCoefficients E) ^ p)
      (fullWeightActionLaw b L) ∧
    Integrable (fun E : ℤ → ℝ => (realWeightedActionSum (energyActionCoefficients L) E) ^ p)
      (fullWeightActionLaw b L) ∧
    Integrable (fun E : ℤ → ℝ => (realWeightedActionSum (fullWeightActionCoefficients b L) E) ^ p)
      (fullWeightActionLaw b L) :=
  ⟨weighted_actions_all_moments b L _ (mass_action_ratio_summable b L hL) p hp,
    weighted_actions_all_moments b L _ (energy_action_ratio_summable b L hL) p hp,
    weighted_actions_all_moments b L _ (fullWeight_action_ratio_summable b L) p hp⟩

/-- The literal real source S_W sum represented by the nonnegative coefficient
sequence used in the moment results. Its summability holds almost surely by
`weighted_actions_summable_ae` and `fullWeight_action_ratio_summable`. -/
lemma realFullWeightActionSum_eq (b : CoefficientBounds c) (L : ℝ) (E : ℤ → ℝ) :
    realWeightedActionSum (fullWeightActionCoefficients b L) E =
      ∑' m : ℤ, weight c (2 * Real.pi * (m : ℝ) / L) * E m /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
  apply tsum_congr
  intro m
  change (weight c (2 * Real.pi * (m : ℝ) / L) /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) * E m =
    weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)
  ring

/-- The source envelope, with arbitrary fixed constants C and κ. Neither
constant depends on the semiclassical parameter. -/
def fullRemainderEnvelope (b : CoefficientBounds c) (L C κ : ℝ) (E : ℤ → ℝ) : ℝ :=
  C * Real.exp (κ * (realWeightedActionSum massActionCoefficients E) ^ (1 / 4 : ℝ)) *
    (1 + realWeightedActionSum massActionCoefficients E +
      Real.sqrt (realWeightedActionSum (energyActionCoefficients L) E)) *
    realWeightedActionSum (fullWeightActionCoefficients b L) E

lemma mass_quarter_exponential_memLp (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (κ : ℝ) (hκ : 0 < κ) (p : ℝ) (hp : 0 < p) :
    MemLp (fun E : ℤ → ℝ => Real.exp
      (κ * (realWeightedActionSum massActionCoefficients E) ^ (1 / 4 : ℝ)))
      (ENNReal.ofReal p) (fullWeightActionLaw b L) := by
  obtain ⟨η, hη, hi⟩ := weighted_actions_small_exponential_moment b L _
    (mass_action_ratio_summable b L hL)
  have hηR : 0 < (η : ℝ) := hη
  obtain ⟨D, hD, hbound⟩ := quarter_power_exponential_bound (mul_pos hp hκ) hηR
  have hm := realWeightedActionSum_measurable massActionCoefficients
  have hf : AEStronglyMeasurable (fun E : ℤ → ℝ => Real.exp
      (κ * (realWeightedActionSum massActionCoefficients E) ^ (1 / 4 : ℝ)))
      (fullWeightActionLaw b L) :=
    ((hm.pow_const (1 / 4 : ℝ)).const_mul κ).exp.aestronglyMeasurable
  apply (integrable_norm_rpow_iff hf
    (by simpa only [ne_eq, ENNReal.ofReal_eq_zero] using not_le.mpr hp)
    ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal hp.le]
  apply (hi.const_mul D).mono' (hf.norm.aemeasurable.pow_const p).aestronglyMeasurable
  filter_upwards [realWeightedActionSum_nonnegative_ae b L massActionCoefficients] with E hE
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
  convert hbound (realWeightedActionSum massActionCoefficients E) hE using 1 <;> ring

lemma mass_energy_factor_memLp (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (p : ℝ) (hp : 0 < p) :
    MemLp (fun E : ℤ → ℝ => 1 + realWeightedActionSum massActionCoefficients E +
      Real.sqrt (realWeightedActionSum (energyActionCoefficients L) E))
      (ENNReal.ofReal p) (fullWeightActionLaw b L) := by
  have hM := weighted_actions_memLp b L _ (mass_action_ratio_summable b L hL) p hp
  have hH := weighted_actions_memLp b L _ (energy_action_ratio_summable b L hL) p hp
  have hupper : MemLp (fun E : ℤ → ℝ => 2 + realWeightedActionSum massActionCoefficients E +
      realWeightedActionSum (energyActionCoefficients L) E)
      (ENNReal.ofReal p) (fullWeightActionLaw b L) :=
    ((memLp_const (2 : ℝ)).add hM).add hH
  have hm := realWeightedActionSum_measurable massActionCoefficients
  have hh := realWeightedActionSum_measurable (energyActionCoefficients L)
  apply hupper.mono' (by fun_prop)
  filter_upwards [realWeightedActionSum_nonnegative_ae b L massActionCoefficients,
    realWeightedActionSum_nonnegative_ae b L (energyActionCoefficients L)] with E hME hHE
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hs : Real.sqrt (realWeightedActionSum (energyActionCoefficients L) E) ≤
      1 + realWeightedActionSum (energyActionCoefficients L) E := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith only [hHE, sq_nonneg (realWeightedActionSum (energyActionCoefficients L) E)]
  linarith only [hs]

/-- S4-022: every finite L^p moment of the unchanged full spectral remainder
envelope. This proves the envelope's integrability; the spectral domination
and convergence statements are separate obligations. -/
theorem remainder_envelope_memLp (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (C κ : ℝ) (hκ : 0 < κ) (p : ℝ) (hp : 1 ≤ p) :
    MemLp (fullRemainderEnvelope b L C κ) (ENNReal.ofReal p) (fullWeightActionLaw b L) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hholder (q : ℝ) (hq : 0 < q) :
      ENNReal.HolderTriple (ENNReal.ofReal (2 * q)) (ENNReal.ofReal (2 * q))
        (ENNReal.ofReal q) := by
    apply Real.HolderTriple.ennrealOfReal
    refine ⟨?_, by positivity, by positivity⟩
    field_simp
    <;> ring
  have hmiddle := mass_energy_factor_memLp b L hL (4 * p) (by positivity)
  have hS := weighted_actions_memLp b L _ (fullWeight_action_ratio_summable b L)
    (4 * p) (by positivity)
  letI : ENNReal.HolderTriple (ENNReal.ofReal (4 * p)) (ENNReal.ofReal (4 * p))
      (ENNReal.ofReal (2 * p)) := by
    convert hholder (2 * p) (by positivity) using 1 <;> ring
  have hMS : MemLp (fun E : ℤ → ℝ =>
      (1 + realWeightedActionSum massActionCoefficients E +
        Real.sqrt (realWeightedActionSum (energyActionCoefficients L) E)) *
      realWeightedActionSum (fullWeightActionCoefficients b L) E)
      (ENNReal.ofReal (2 * p)) (fullWeightActionLaw b L) := hmiddle.fun_mul hS
  have hExp := mass_quarter_exponential_memLp b L hL κ hκ (2 * p) (by positivity)
  letI : ENNReal.HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal (2 * p))
      (ENNReal.ofReal p) := hholder p hp0
  have hprod : MemLp (fun E : ℤ → ℝ => C *
      (Real.exp (κ * (realWeightedActionSum massActionCoefficients E) ^ (1 / 4 : ℝ)) *
        ((1 + realWeightedActionSum massActionCoefficients E +
          Real.sqrt (realWeightedActionSum (energyActionCoefficients L) E)) *
          realWeightedActionSum (fullWeightActionCoefficients b L) E)))
      (ENNReal.ofReal p) (fullWeightActionLaw b L) := (hExp.fun_mul hMS).const_mul C
  convert hprod using 1
  ext E
  dsimp [fullRemainderEnvelope]
  ring

end LiebLiniger.FixedPeriod.Spectral
