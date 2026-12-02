import LiebLiniger.FixedPeriod.Spectral.OccupationConfiguration
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Spectral.GGEWeights
import Mathlib.MeasureTheory.Function.Floor

/-! The literal finite-configuration quantum remainders and their measurable
extensions from admissible nonnegative actions. Canonical roots are supplied
by the proved Bethe existence theorem, with no root-limit prerequisite. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Spectral

open NlsGge NlsGge.Weights MeasureTheory
open scoped ENNReal BigOperators

variable {c : ℕ → ℝ}

/-- The source admissible action set, using the nonnegative extended full
weight sum before identifying a finite real series. -/
def admissibleActionSet (c : ℕ → ℝ) (L : ℝ) : Set (ℤ → ℝ) :=
  {E | (∀ m : ℤ, 0 ≤ E m) ∧ fullWeightActionSum c L E < ⊤}

lemma admissibleActionSet_measurable (c : ℕ → ℝ) (L : ℝ) :
    MeasurableSet (admissibleActionSet c L) := by
  have hn : MeasurableSet {E : ℤ → ℝ | ∀ m : ℤ, 0 ≤ E m} := by
    have heq : {E : ℤ → ℝ | ∀ m : ℤ, 0 ≤ E m} =
        ⋂ m : ℤ, {E : ℤ → ℝ | 0 ≤ E m} := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    exact MeasurableSet.iInter (fun m => measurableSet_le measurable_const (measurable_pi_apply m))
  exact hn.inter (measurableSet_lt (fullWeightActionSum_measurable c L) measurable_const)

lemma admissibleActionSet_mass_energy_summable (b : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) :
    Summable E ∧ Summable (fun m : ℤ => (2 * Real.pi * (m : ℝ) / L) ^ 2 * E m) :=
  admissible_mass_energy_summable b L hL E hE.1
    ((fullWeightActionSum_ne_top_iff b L E hE.1).1 hE.2.ne)

lemma admissibleActionSet_ae (b : CoefficientBounds c) (L : ℝ) :
    ∀ᵐ E ∂fullWeightActionLaw b L, E ∈ admissibleActionSet c L := by
  filter_upwards [fullWeightActionLaw_nonnegative_ae b L,
    exponential_actions_admissible_ae b L] with E hE hS
  exact ⟨hE, hS⟩

/-- The source floor configuration on the admissible set and the vacuum on
its complement, as required for the measurable quantum extensions. -/
def admissibleOccupationConfiguration (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (ε : ℝ) (E : ℤ → ℝ) : ℤ →₀ ℕ := by
  classical
  exact if h : E ∈ admissibleActionSet c L then
      occupationConfiguration E h.1 (admissibleActionSet_mass_energy_summable b L hL E h).1 ε
    else 0

lemma admissibleOccupationConfiguration_apply (b : CoefficientBounds c) (L : ℝ)
    (hL : 0 < L) (ε : ℝ) (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) (m : ℤ) :
    admissibleOccupationConfiguration b L hL ε E m = occupation ε E m := by
  simp only [admissibleOccupationConfiguration, dite_eq_left hE, occupationConfiguration_apply]

lemma admissibleOccupationConfiguration_eq_zero (b : CoefficientBounds c) (L : ℝ)
    (hL : 0 < L) (ε : ℝ) (E : ℤ → ℝ) (hE : E ∉ admissibleActionSet c L) :
    admissibleOccupationConfiguration b L hL ε E = 0 := by
  simp only [admissibleOccupationConfiguration, dite_eq_right hE]

/-- The countable finite configuration carrier has its discrete sigma algebra.
This local instance is used only to prove measurability of real observables. -/
local instance : MeasurableSpace (ℤ →₀ ℕ) := ⊤

lemma occupation_coordinate_measurable (ε : ℝ) (m : ℤ) :
    Measurable (fun E : ℤ → ℝ => occupation ε E m) := by
  change Measurable (fun E : ℤ → ℝ => ⌊E m / ε⌋₊)
  exact ((measurable_pi_apply m : Measurable (fun E : ℤ → ℝ => E m)).div_const ε).nat_floor

theorem admissibleOccupationConfiguration_measurable (b : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (ε : ℝ) :
    Measurable (admissibleOccupationConfiguration b L hL ε) := by
  classical
  have hcoord (m : ℤ) : Measurable
      (fun E : ℤ → ℝ => admissibleOccupationConfiguration b L hL ε E m) := by
    have hh : Measurable (fun E : ℤ → ℝ =>
        if E ∈ admissibleActionSet c L then occupation ε E m else 0) :=
      Measurable.ite (admissibleActionSet_measurable c L)
        (occupation_coordinate_measurable ε m) measurable_const
    convert hh using 1
    ext E
    by_cases hE : E ∈ admissibleActionSet c L
    · simp only [admissibleOccupationConfiguration, dite_eq_left hE, ite_eq_left hE,
        occupationConfiguration_apply]
    · simp only [admissibleOccupationConfiguration, dite_eq_right hE, ite_eq_right hE, Finsupp.zero_apply]
  apply measurable_to_countable'
  intro n
  have heq : admissibleOccupationConfiguration b L hL ε ⁻¹' {n} =
      ⋂ m : ℤ, {E : ℤ → ℝ | admissibleOccupationConfiguration b L hL ε E m = n m} := by
    ext E
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h m => congrArg (fun f : ℤ →₀ ℕ => f m) h, fun h => Finsupp.ext h⟩
  rw [heq]
  exact MeasurableSet.iInter (fun m => measurableSet_eq_fun (hcoord m) measurable_const)

/-- The exact source per-label finite Bethe remainder for one occupation
configuration. The root choice is the already characterized canonical root. -/
def configurationLabelRemainder (c : ℕ → ℝ) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (n : ℤ →₀ ℕ) (m : ℤ) : ℝ :=
  ε * ∑ a ∈ Finset.univ.filter (fun a : Fin (configurationSize n) => configurationMode n a = m),
    (weight c (auxiliaryRoots L ε hL hε (configurationLabels L n)
      (configurationLabels_monotone L hL n) a) - weight c (2 * Real.pi * (m : ℝ) / L))

lemma configurationLabelRemainder_eq_zero (c : ℕ → ℝ) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (n : ℤ →₀ ℕ) (m : ℤ) (hm : m ∉ n.support) :
    configurationLabelRemainder c L ε hL hε n m = 0 := by
  have he : Finset.univ.filter
      (fun a : Fin (configurationSize n) => configurationMode n a = m) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have heq := (Finset.mem_filter.mp ha).2
    exact hm (heq ▸ configurationMode_mem_support n a)
  simp only [configurationLabelRemainder, he, Finset.sum_empty, mul_zero]

theorem configurationLabelRemainder_summable (c : ℕ → ℝ) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (n : ℤ →₀ ℕ) :
    Summable (configurationLabelRemainder c L ε hL hε n) := by
  apply summable_of_hasFiniteSupport
  apply n.support.finite_toSet.subset
  intro m hm
  by_contra hn
  exact hm (configurationLabelRemainder_eq_zero c L ε hL hε n m hn)

def configurationRemainder (c : ℕ → ℝ) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (n : ℤ →₀ ℕ) : ℝ :=
  ∑ m ∈ n.support, configurationLabelRemainder c L ε hL hε n m

lemma configurationRemainder_eq_tsum (c : ℕ → ℝ) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (n : ℤ →₀ ℕ) :
    configurationRemainder c L ε hL hε n =
      ∑' m : ℤ, configurationLabelRemainder c L ε hL hε n m := by
  symm
  exact tsum_eq_sum (fun m hm => configurationLabelRemainder_eq_zero c L ε hL hε n m hm)

def quantumLabelRemainderExtended (b : CoefficientBounds c) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (m : ℤ) (E : ℤ → ℝ) : ℝ :=
  configurationLabelRemainder c L ε hL hε (admissibleOccupationConfiguration b L hL ε E) m

def quantumRemainderExtended (b : CoefficientBounds c) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (E : ℤ → ℝ) : ℝ :=
  configurationRemainder c L ε hL hε (admissibleOccupationConfiguration b L hL ε E)

/-- S4-017: every exact per-label quantum remainder is measurable, independently
of any semiclassical limit or classical spectral identification. -/
theorem quantumLabelRemainderExtended_measurable (b : CoefficientBounds c) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (m : ℤ) :
    Measurable (quantumLabelRemainderExtended b L ε hL hε m) :=
  (measurable_of_countable (fun n : ℤ →₀ ℕ => configurationLabelRemainder c L ε hL hε n m)).comp
    (admissibleOccupationConfiguration_measurable b L hL ε)

theorem quantumRemainderExtended_measurable (b : CoefficientBounds c) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) : Measurable (quantumRemainderExtended b L ε hL hε) :=
  (measurable_of_countable (configurationRemainder c L ε hL hε)).comp
    (admissibleOccupationConfiguration_measurable b L hL ε)

theorem quantumRemainderExtended_eq_tsum (b : CoefficientBounds c) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (E : ℤ → ℝ) :
    Summable (fun m : ℤ => quantumLabelRemainderExtended b L ε hL hε m E) ∧
      quantumRemainderExtended b L ε hL hε E =
        ∑' m : ℤ, quantumLabelRemainderExtended b L ε hL hε m E :=
  ⟨configurationLabelRemainder_summable c L ε hL hε _,
    configurationRemainder_eq_tsum c L ε hL hε _⟩

lemma quantumLabelRemainderExtended_eq_zero (b : CoefficientBounds c) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (m : ℤ) (E : ℤ → ℝ)
    (hE : E ∉ admissibleActionSet c L) :
    quantumLabelRemainderExtended b L ε hL hε m E = 0 := by
  rw [quantumLabelRemainderExtended, admissibleOccupationConfiguration_eq_zero b L hL ε E hE]
  exact configurationLabelRemainder_eq_zero c L ε hL hε 0 m (by simp)

lemma quantumRemainderExtended_eq_zero (b : CoefficientBounds c) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (E : ℤ → ℝ) (hE : E ∉ admissibleActionSet c L) :
    quantumRemainderExtended b L ε hL hε E = 0 := by
  rw [quantumRemainderExtended, admissibleOccupationConfiguration_eq_zero b L hL ε E hE]
  simp only [configurationRemainder, Finsupp.support_zero, Finset.sum_empty]

end LiebLiniger.FixedPeriod.Spectral
