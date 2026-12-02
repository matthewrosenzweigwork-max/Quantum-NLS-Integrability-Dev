import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_005
import LiebLiniger.FixedPeriod.Discharged.S4023Discharged
import LiebLiniger.FixedPeriod.Conditional.Nls004NodeGibbs

/-! Concrete representative identifications for provisional S5-007/008 support.
No new physical objects or provider assumptions. Source: frozen LLFP TeX 727-755.
S4-023 and S5-006 ledger qualifications remain conditional. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LiebLiniger.FixedPeriod.S5Density
open Spectral Conditional Conditional.Nls004 Conditional.Nls004Node

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- The existing quantum remainder family, exponentiated. -/
def quantumWeight (ε : ℝ) (E : ℤ → ℝ) : ℝ :=
  Real.exp (-S4023.quantumRemainderFn hc L Fact.out ε E)

/-- The exponential of the retained Gibbs remainder. -/
def classicalWeight (E : ℤ → ℝ) : ℝ := Real.exp (-g30Remainder L c E)

/-- The expectation of the existing quantum weight. Its equality to the exact
partition ratio is proved below, on the entire positive parameter domain. -/
def quantumNormalizer (ε : ℝ) : ℝ :=
  ∫ E, quantumWeight L hc ε E ∂fullWeightActionLaw hc L

/-- Full-carrier identification, including the off-admissible zero extension. -/
theorem classical_remainder_eq (E : ℤ → ℝ) :
    g30Remainder L c E =
      S4024.classicalRemainderExt Phi_actual hc L Fact.out (fun _ => 0) E := by
  rw [(gibbs_node_statement L c hc).2.2.1 E, Rphysical,
    NlsTwo.source_remainder_extensions_eq]

/-- Positive-epsilon identification with the exact finite Bethe remainder. -/
theorem quantum_remainder_eq (ε : ℝ) (hε : 0 < ε) (E : ℤ → ℝ) :
    S4023.quantumRemainderFn hc L Fact.out ε E = S5005.remainder L ε hε hc E :=
  S4023.quantumRemainderFn_of_pos hc L Fact.out hε E

theorem quantumWeight_eq (ε : ℝ) (hε : 0 < ε) (E : ℤ → ℝ) :
    quantumWeight L hc ε E = Real.exp (-S5005.remainder L ε hε hc E) := by
  rw [quantumWeight, quantum_remainder_eq L hc ε hε]

theorem quantumWeight_measurable (ε : ℝ) : Measurable (quantumWeight L hc ε) := by
  classical
  by_cases hε : 0 < ε
  · have heq : quantumWeight L hc ε = fun E => Real.exp (-S5005.remainder L ε hε hc E) :=
      funext (quantumWeight_eq L hc ε hε)
    rw [heq]
    exact (S5005.remainder_measurable L ε hε hc).neg.exp
  · have heq : quantumWeight L hc ε = fun _ => (1 : ℝ) := by
      funext E
      simp only [quantumWeight, S4023.quantumRemainderFn, dite_eq_right hε,
        neg_zero, Real.exp_zero]
    rw [heq]
    exact measurable_const

theorem quantumWeight_bounds (ε : ℝ) (E : ℤ → ℝ) :
    0 ≤ quantumWeight L hc ε E ∧ quantumWeight L hc ε E ≤ 1 := by
  classical
  refine ⟨(Real.exp_pos _).le, ?_⟩
  by_cases hε : 0 < ε
  · rw [quantumWeight_eq L hc ε hε]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (S5005.remainder_nonneg L ε hε hc E))
  · simp only [quantumWeight, S4023.quantumRemainderFn, dite_eq_right hε, neg_zero, Real.exp_zero, le_refl]

include hc in
theorem classicalWeight_measurable : Measurable (classicalWeight L (c := c)) :=
  (gibbs_node_statement L c hc).2.1.neg.exp

include hc in
theorem classicalWeight_bounds (E : ℤ → ℝ) :
    0 ≤ classicalWeight L (c := c) E ∧ classicalWeight L (c := c) E ≤ 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  rw [(gibbs_node_statement L c hc).2.2.1 E]
  exact (LLFPS5006_conditional_ae Phi_actual llfp_extBirkhoffContract_of_actual
    hc L Fact.out (fun _ => 0)).1 E

theorem quantumWeight_memLp (ε : ℝ) (p : ℝ≥0∞) :
    MemLp (quantumWeight L hc ε) p (fullWeightActionLaw hc L) := by
  apply (memLp_const (1 : ℝ)).of_le (quantumWeight_measurable L hc ε).aestronglyMeasurable
  exact Eventually.of_forall fun E => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (quantumWeight_bounds L hc ε E).1,
      abs_one] using (quantumWeight_bounds L hc ε E).2

theorem classicalWeight_memLp (p : ℝ≥0∞) :
    MemLp (classicalWeight L (c := c)) p (fullWeightActionLaw hc L) := by
  apply (memLp_const (1 : ℝ)).of_le (classicalWeight_measurable L hc).aestronglyMeasurable
  exact Eventually.of_forall fun E => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (classicalWeight_bounds L hc E).1,
      abs_one] using (classicalWeight_bounds L hc E).2

theorem quantumWeight_integrable (ε : ℝ) :
    Integrable (quantumWeight L hc ε) (fullWeightActionLaw hc L) :=
  memLp_one_iff_integrable.mp (quantumWeight_memLp L hc ε 1)

theorem quantumNormalizer_eq (ε : ℝ) (hε : 0 < ε) :
    quantumNormalizer L hc ε = S5005.relativePartition L ε hε c := by
  unfold quantumNormalizer
  simp_rw [quantumWeight_eq L hc ε hε]
  exact S5005.integral_exp_neg_remainder L ε hε hc

theorem quantumNormalizer_pos (ε : ℝ) (hε : 0 < ε) :
    0 < quantumNormalizer L hc ε := by
  rw [quantumNormalizer_eq L hc ε hε]
  exact S5005.relativePartition_pos L ε hε hc

theorem classicalNormalizer_eq :
    g30TargetNormalizer L c = ∫ E, classicalWeight L (c := c) E ∂fullWeightActionLaw hc L :=
  (gibbs_node_statement L c hc).2.2.2.2.2.1

include hc in
theorem classicalNormalizer_pos : 0 < g30TargetNormalizer L c :=
  (gibbs_node_statement L c hc).2.2.2.2.2.2.1

end LiebLiniger.FixedPeriod.S5Density
