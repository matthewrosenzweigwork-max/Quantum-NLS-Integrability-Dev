import LiebLiniger.FixedPeriod.Spectral.GGEWeights
import LiebLiniger.FixedPeriod.Spectral.OccupationConfiguration
import LiebLiniger.FixedPeriod.Spectral.FreePartition
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Function.Floor

/-! LLFP-S5-004 on the actual full-weight action product. The scalar geometric
law is obtained from the genuine exponential CDF on an earned floor-cell event.
All integer modes are retained. No occupation-law, independence, finite-support,
or partition-law conclusion is assumed. UNCOMPILED author candidate. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology
namespace LiebLiniger.FixedPeriod.Spectral
open NlsGge NlsGge.Weights

/-- Success probability for the source floor variable; this is strictly between
zero and one for every positive rate and positive epsilon. -/
def exponentialFloorSuccess (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) : unitInterval :=
  ⟨1 - Real.exp (-ε * a),
    ⟨(sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hε) ha))).le,
      sub_le_self 1 (Real.exp_pos _).le⟩⟩

lemma exponentialFloorSuccess_pos (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    0 < (exponentialFloorSuccess a ε ha hε : ℝ) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hε) ha))

lemma exponentialFloorSuccess_ne_zero (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    exponentialFloorSuccess a ε ha hε ≠ 0 := by
  intro h
  exact (exponentialFloorSuccess_pos a ε ha hε).ne'
    (congrArg (fun p : unitInterval => (p : ℝ)) h)

/-- One actual exponential coordinate gives the exact geometric mass, including
n=0. Nat.floor on negative reals is not silently identified with a positive cell:
the exponential nonnegative-a.e. theorem is used before that replacement. -/
theorem exponential_floor_singleton (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) (n : ℕ) :
    expMeasure a {x : ℝ | ⌊x / ε⌋₊ = n} =
      ENNReal.ofReal ((1 - Real.exp (-ε * a)) * Real.exp (-ε * a * (n : ℝ))) := by
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  letI : NullSingletonClass (expMeasure a) := by
    unfold expMeasure gammaMeasure
    infer_instance
  have hcell : {x : ℝ | ⌊x / ε⌋₊ = n} =ᵐ[expMeasure a]
      Ico (ε * (n : ℝ)) (ε * ((n : ℝ) + 1)) := by
    filter_upwards [exponential_nonnegative_ae a] with x hx
    simp only [Set.mem_setOf_eq, Set.mem_Ico]
    rw [Nat.floor_eq_iff (div_nonneg hx hε.le)]
    apply propext
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨by simpa only [mul_comm] using (le_div_iff₀ hε).mp hl,
        by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hu⟩
    · rintro ⟨hl, hu⟩
      exact ⟨(le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hl),
        (div_lt_iff₀ hε).mpr (by simpa only [mul_comm] using hu)⟩
  have hI : expMeasure a (Ico (ε * (n : ℝ)) (ε * ((n : ℝ) + 1))) =
      ENNReal.ofReal (cdf (expMeasure a) (ε * ((n : ℝ) + 1)) -
        cdf (expMeasure a) (ε * (n : ℝ))) := by
    calc
      _ = expMeasure a (Ioc (ε * (n : ℝ)) (ε * ((n : ℝ) + 1))) :=
        measure_congr Ico_ae_eq_Ioc
      _ = (cdf (expMeasure a)).measure
          (Ioc (ε * (n : ℝ)) (ε * ((n : ℝ) + 1))) :=
        congrArg (fun μ : Measure ℝ => μ
          (Ioc (ε * (n : ℝ)) (ε * ((n : ℝ) + 1)))) (measure_cdf (expMeasure a)).symm
      _ = _ := (cdf (expMeasure a)).measure_Ioc _ _
  rw [measure_congr hcell, hI, cdf_expMeasure_eq ha, cdf_expMeasure_eq ha,
    if_pos (by positivity : 0 ≤ ε * ((n : ℝ) + 1)),
    if_pos (by positivity : 0 ≤ ε * (n : ℝ))]
  congr 1
  have hlow : Real.exp (-(a * (ε * (n : ℝ)))) = Real.exp (-ε * a * (n : ℝ)) := by
    congr 1
    ring
  have hhigh : Real.exp (-(a * (ε * ((n : ℝ) + 1)))) =
      Real.exp (-ε * a * (n : ℝ)) * Real.exp (-ε * a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hlow, hhigh]
  ring

/-- Full one-coordinate pushforward equality with Mathlib's normalized geometric
measure; its parameter is success probability p=1-exp(-epsilon*a). -/
theorem exponential_floor_map (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    (expMeasure a).map (fun x : ℝ => ⌊x / ε⌋₊) =
      geometricMeasure (exponentialFloorSuccess a ε ha hε) := by
  apply Measure.ext_of_singleton
  intro n
  have hfloor : Measurable (fun x : ℝ => ⌊x / ε⌋₊) := by
    simpa only [id_eq] using
      ((measurable_id : Measurable (id : ℝ → ℝ)).div_const ε).nat_floor
  rw [Measure.map_apply hfloor (measurableSet_singleton n),
    geometricMeasure_singleton (exponentialFloorSuccess_ne_zero a ε ha hε)]
  change expMeasure a {x : ℝ | ⌊x / ε⌋₊ = n} = _
  rw [exponential_floor_singleton a ε ha hε n]
  congr 1
  change (1 - Real.exp (-ε * a)) * Real.exp (-ε * a * (n : ℝ)) =
    (1 - (1 - Real.exp (-ε * a))) ^ n * (1 - Real.exp (-ε * a))
  have hexp : Real.exp (-ε * a * (n : ℝ)) = (Real.exp (-ε * a)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp, sub_sub_cancel]
  exact mul_comm _ _

variable {c : ℕ → ℝ}

/-- The actual source mode rate is the full hierarchy at 2*pi*m/L. -/
def fullWeightGeometricSuccess (b : CoefficientBounds c) (L ε : ℝ) (hε : 0 < ε)
    (m : ℤ) : unitInterval :=
  exponentialFloorSuccess (weight c (2 * Real.pi * (m : ℝ) / L)) ε
    (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _) hε

/-- The literal entire countable occupation law, before any finite-support
restriction. No finite mode cutoff or conditioning occurs in this definition. -/
def fullWeightGeometricLaw (b : CoefficientBounds c) (L ε : ℝ) (hε : 0 < ε) :
    Measure (ℤ → ℕ) :=
  Measure.infinitePi (fun m : ℤ => geometricMeasure (fullWeightGeometricSuccess b L ε hε m))

/-- Measurability of the actual all-mode floor map. -/
theorem occupation_map_measurable (ε : ℝ) :
    Measurable (fun E : ℤ → ℝ => occupation ε E) := by
  apply measurable_pi_iff.mpr
  intro m
  exact ((measurable_pi_apply m : Measurable (fun E : ℤ → ℝ => E m)).div_const ε).nat_floor

/-- Actual coordinatewise floors of the literal exponential product have the
full countable geometric product law. This is a pushforward equality of the
specified physical action measure, not an assumed distribution record. -/
theorem fullWeightActionLaw_map_occupation (b : CoefficientBounds c)
    (L ε : ℝ) (hε : 0 < ε) :
    (fullWeightActionLaw b L).map (fun E => occupation ε E) =
      fullWeightGeometricLaw b L ε hε := by
  letI (m : ℤ) : IsProbabilityMeasure
      (expMeasure (weight c (2 * Real.pi * (m : ℝ) / L))) :=
    isProbabilityMeasure_expMeasure
      (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _)
  unfold fullWeightActionLaw fullWeightGeometricLaw
  change (Measure.infinitePi
      (fun m : ℤ => expMeasure (weight c (2 * Real.pi * (m : ℝ) / L)))).map
      (fun E m => ⌊E m / ε⌋₊) = _
  have hfloor : Measurable (fun x : ℝ => ⌊x / ε⌋₊) := by
    simpa only [id_eq] using
      ((measurable_id : Measurable (id : ℝ → ℝ)).div_const ε).nat_floor
  rw [Measure.infinitePi_map_pi _ (fun _ => hfloor)]
  congr 1
  funext m
  exact exponential_floor_map _ ε _ hε

/-- Independence holds for the whole integer-indexed family, hence for every
finite set of coordinates, directly from the actual source product measure. -/
theorem occupation_iIndepFun (b : CoefficientBounds c) (L ε : ℝ) :
    iIndepFun (fun m : ℤ => fun E : ℤ → ℝ => occupation ε E m)
      (fullWeightActionLaw b L) := by
  letI (m : ℤ) : IsProbabilityMeasure
      (expMeasure (weight c (2 * Real.pi * (m : ℝ) / L))) :=
    isProbabilityMeasure_expMeasure
      (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _)
  exact iIndepFun_infinitePi (X := fun _ : ℤ => fun x : ℝ => ⌊x / ε⌋₊)
    (fun _ => (measurable_id.div_const ε).nat_floor)

/-- Exact marginal mass in the source's exponential notation, including m=0
and n=0. All rates use the same full weight at the physical period L. -/
theorem occupation_geometric_singleton (b : CoefficientBounds c) (L ε : ℝ)
    (hε : 0 < ε) (m : ℤ) (n : ℕ) :
    fullWeightActionLaw b L {E : ℤ → ℝ | occupation ε E m = n} =
      ENNReal.ofReal ((1 - freeModeRatio c L ε m) * (freeModeRatio c L ε m) ^ n) := by
  have h := exponential_floor_singleton (weight c (2 * Real.pi * (m : ℝ) / L)) ε
    (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _) hε n
  rw [← fullWeightActionLaw_map_eval b L m,
    Measure.map_apply (measurable_pi_apply m) (by measurability)] at h
  change fullWeightActionLaw b L {E : ℤ → ℝ | occupation ε E m = n} = _ at h
  have hexp : Real.exp (-ε * weight c (2 * Real.pi * (m : ℝ) / L) * (n : ℝ)) =
      (Real.exp (-ε * weight c (2 * Real.pi * (m : ℝ) / L))) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simpa only [freeModeRatio, hexp] using h

/-- Genuine mass summability is earned from the source a.e. admissibility
before the finite-support floor theorem is invoked. -/
theorem occupation_finite_support_ae (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (ε : ℝ) :
    ∀ᵐ E ∂fullWeightActionLaw b L, (Function.support (occupation ε E)).Finite := by
  filter_upwards [fullWeightActionLaw_nonnegative_ae b L,
    exponential_actions_polynomial_moments_ae b L hL] with E hE hpoly
  have hmass : Summable E := by
    simpa only [Real.rpow_zero, one_mul] using hpoly 0
  exact occupation_finite_support_all E hE hmass ε

/-- Whole bounded S5-004 endpoint: actual pushforward law, independence of the
whole family, each exact source probability, and a.e. finite support. -/
theorem exponential_floors_independent_geometric (b : CoefficientBounds c)
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    (fullWeightActionLaw b L).map (fun E => occupation ε E) =
      fullWeightGeometricLaw b L ε hε ∧
    iIndepFun (fun m : ℤ => fun E : ℤ → ℝ => occupation ε E m)
      (fullWeightActionLaw b L) ∧
    (∀ m : ℤ, ∀ n : ℕ, fullWeightActionLaw b L {E : ℤ → ℝ | occupation ε E m = n} =
      ENNReal.ofReal ((1 - freeModeRatio c L ε m) * (freeModeRatio c L ε m) ^ n)) ∧
    (∀ᵐ E ∂fullWeightActionLaw b L, (Function.support (occupation ε E)).Finite) :=
  ⟨fullWeightActionLaw_map_occupation b L ε hε, occupation_iIndepFun b L ε,
    occupation_geometric_singleton b L ε hε, occupation_finite_support_ae b L hL ε⟩

/-- Direct finite-cylinder partition-law consumer: the probability is the
finite free Boltzmann product times the actual geometric normalization factors.
This includes the empty cylinder and retains every integer mode as selectable. -/
theorem occupation_finite_cylinder_probability (b : CoefficientBounds c) (L ε : ℝ)
    (hε : 0 < ε) (s : Finset ℤ) (n : ℤ → ℕ) :
    fullWeightActionLaw b L {E : ℤ → ℝ | ∀ m ∈ s, occupation ε E m = n m} =
      ∏ m ∈ s, ENNReal.ofReal ((1 - freeModeRatio c L ε m) *
        (freeModeRatio c L ε m) ^ n m) := by
  have h := (occupation_iIndepFun b L ε).measure_inter_preimage_eq_mul s
    (sets := fun m => {n m}) (fun _ _ => measurableSet_singleton _)
  have hset : {E : ℤ → ℝ | ∀ m ∈ s, occupation ε E m = n m} =
      ⋂ m ∈ s, (fun E : ℤ → ℝ => occupation ε E m) ⁻¹' {n m} := by
    ext E
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  rw [hset, h]
  exact Finset.prod_congr rfl (fun m _ => occupation_geometric_singleton b L ε hε m (n m))
end LiebLiniger.FixedPeriod.Spectral
