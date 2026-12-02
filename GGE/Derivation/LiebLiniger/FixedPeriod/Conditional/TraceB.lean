import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# TRACEB (M part, steps 1-5): the trace-class space as a quotient of `ℓ¹`

SUPPORT-ONLY.  Nothing here closes an original node.

For a complete complex inner product space `H` put `B = {x : H // ‖x‖ ≤ 1}`, the atom set
`B × B`, the coefficient space `ℓ¹(B × B, ℂ)`, the contractive synthesis
`σ c = ∑' a, c a • |a.1⟩⟨a.2|` into `H →L[ℂ] H`, and the trace-class space
`S₁(H) = ℓ¹ ⧸ ker σ` with its canonical quotient norm.  `J : S₁(H) →L[ℂ] (H →L[ℂ] H)` is the
canonical quotient lift (`Submodule.liftQL`); it is injective by construction.

The names `LLFPB6_*` follow the Pro batch-006 TRACEB specification (pieces 01-05).
No hypothesis is a conclusion in disguise: the only hypotheses are the Hilbert-space instances.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open scoped ENNReal

/-- Closed unit ball of `H` as a subtype. -/
abbrev LLFPB6_UnitBall (H : Type*) [NormedAddCommGroup H] :=
  {x : H // ‖x‖ ≤ 1}

/-- Atoms `(x, y)` of norm at most one; the atom stands for `|x⟩⟨y|`. -/
abbrev LLFPB6_Atom (H : Type*) [NormedAddCommGroup H] :=
  LLFPB6_UnitBall H × LLFPB6_UnitBall H

/-- Coefficient space `ℓ¹(atoms, ℂ)`. -/
abbrev LLFPB6_Coefficients (H : Type*) [NormedAddCommGroup H] :=
  lp (fun _ : LLFPB6_Atom H => ℂ) 1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `ℓ¹` norm as an unconditional sum. -/
theorem LLFPCond_aux_TB_hasSum_norm (c : LLFPB6_Coefficients H) :
    HasSum (fun a : LLFPB6_Atom H => ‖c a‖) ‖c‖ := by
  simpa using lp.hasSum_norm (p := (1 : ℝ≥0∞)) (by simp) c

theorem LLFPCond_aux_TB_term_norm_le (c : LLFPB6_Coefficients H) (a : LLFPB6_Atom H) :
    ‖c a • InnerProductSpace.rankOne ℂ (a.1 : H) (a.2 : H)‖ ≤ ‖c a‖ := by
  rw [norm_smul, InnerProductSpace.norm_rankOne]
  have h1 : ‖(a.1 : H)‖ ≤ 1 := a.1.2
  have h2 : ‖(a.2 : H)‖ ≤ 1 := a.2.2
  have h3 : ‖(a.1 : H)‖ * ‖(a.2 : H)‖ ≤ 1 :=
    (mul_le_one₀ h1 (norm_nonneg _) h2)
  calc ‖c a‖ * (‖(a.1 : H)‖ * ‖(a.2 : H)‖) ≤ ‖c a‖ * 1 :=
        mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = ‖c a‖ := mul_one _

/-- TRACEB-01. -/
theorem LLFPB6_atom_synthesis_summable (c : LLFPB6_Coefficients H) :
    Summable (fun a : LLFPB6_Atom H =>
      ‖c a • InnerProductSpace.rankOne ℂ (a.1 : H) (a.2 : H)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (LLFPCond_aux_TB_term_norm_le c) (LLFPCond_aux_TB_hasSum_norm c).summable

theorem LLFPCond_aux_TB_summable (c : LLFPB6_Coefficients H) :
    Summable (fun a : LLFPB6_Atom H =>
      c a • InnerProductSpace.rankOne ℂ (a.1 : H) (a.2 : H)) :=
  Summable.of_norm (LLFPB6_atom_synthesis_summable c)

/-- The literal synthesis sum. -/
def LLFPB6_synthesisFun (c : LLFPB6_Coefficients H) : H →L[ℂ] H :=
  ∑' a : LLFPB6_Atom H, c a • InnerProductSpace.rankOne ℂ (a.1 : H) (a.2 : H)

theorem LLFPCond_aux_TB_synthesisFun_norm_le (c : LLFPB6_Coefficients H) :
    ‖LLFPB6_synthesisFun c‖ ≤ ‖c‖ := by
  unfold LLFPB6_synthesisFun
  calc ‖∑' a : LLFPB6_Atom H, c a • InnerProductSpace.rankOne ℂ (a.1 : H) (a.2 : H)‖
      ≤ ∑' a : LLFPB6_Atom H,
          ‖c a • InnerProductSpace.rankOne ℂ (a.1 : H) (a.2 : H)‖ :=
        norm_tsum_le_tsum_norm (LLFPB6_atom_synthesis_summable c)
    _ ≤ ∑' a : LLFPB6_Atom H, ‖c a‖ :=
        Summable.tsum_le_tsum (LLFPCond_aux_TB_term_norm_le c)
          (LLFPB6_atom_synthesis_summable c) (LLFPCond_aux_TB_hasSum_norm c).summable
    _ = ‖c‖ := (LLFPCond_aux_TB_hasSum_norm c).tsum_eq

/-- The synthesis as a linear map. -/
def LLFPCond_aux_TB_synthesisLinear :
    LLFPB6_Coefficients H →ₗ[ℂ] (H →L[ℂ] H) where
  toFun := LLFPB6_synthesisFun
  map_add' c d := by
    unfold LLFPB6_synthesisFun
    rw [← (LLFPCond_aux_TB_summable c).tsum_add (LLFPCond_aux_TB_summable d)]
    congr 1
    ext1 a
    simp [add_smul]
  map_smul' r c := by
    unfold LLFPB6_synthesisFun
    simp only [RingHom.id_apply]
    rw [← tsum_const_smul'' r]
    congr 1
    ext1 a
    simp [smul_smul]

/-- TRACEB-02. -/
theorem LLFPB6_synthesis_exists :
    ∃ S : LLFPB6_Coefficients H →L[ℂ] (H →L[ℂ] H),
      (∀ c, S c = ∑' a : LLFPB6_Atom H,
        c a • InnerProductSpace.rankOne ℂ (a.1 : H) (a.2 : H)) ∧
      ‖S‖ ≤ 1 := by
  have hb : ∀ c : LLFPB6_Coefficients H,
      ‖(LLFPCond_aux_TB_synthesisLinear (H := H)) c‖ ≤ 1 * ‖c‖ := fun c => by
    rw [one_mul]
    exact LLFPCond_aux_TB_synthesisFun_norm_le c
  exact ⟨(LLFPCond_aux_TB_synthesisLinear (H := H)).mkContinuous 1 hb, fun c => rfl,
    LinearMap.mkContinuous_norm_le _ zero_le_one hb⟩

def LLFPB6_synthesis : LLFPB6_Coefficients H →L[ℂ] (H →L[ℂ] H) :=
  Classical.choose (LLFPB6_synthesis_exists (H := H))

theorem LLFPB6_synthesis_apply (c : LLFPB6_Coefficients H) :
    LLFPB6_synthesis c = ∑' a : LLFPB6_Atom H,
      c a • InnerProductSpace.rankOne ℂ (a.1 : H) (a.2 : H) :=
  (Classical.choose_spec (LLFPB6_synthesis_exists (H := H))).1 c

theorem LLFPB6_synthesis_norm_le : ‖(LLFPB6_synthesis : LLFPB6_Coefficients H →L[ℂ] (H →L[ℂ] H))‖ ≤ 1 :=
  (Classical.choose_spec (LLFPB6_synthesis_exists (H := H))).2

/-- TRACEB-03. -/
theorem LLFPB6_synthesis_kernel_closed :
    IsClosed ((LinearMap.ker (LLFPB6_synthesis (H := H)).toLinearMap :
        Submodule ℂ (LLFPB6_Coefficients H)) : Set (LLFPB6_Coefficients H)) :=
  ContinuousLinearMap.isClosed_ker _

instance LLFPB6_kernel_isClosed :
    IsClosed ((LinearMap.ker (LLFPB6_synthesis (H := H)).toLinearMap :
        Submodule ℂ (LLFPB6_Coefficients H)) : Set (LLFPB6_Coefficients H)) :=
  LLFPB6_synthesis_kernel_closed

/-- The trace-class space: the quotient of `ℓ¹` by the kernel of the synthesis. -/
abbrev LLFPB6_TraceClass (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :=
  LLFPB6_Coefficients H ⧸ LinearMap.ker (LLFPB6_synthesis (H := H)).toLinearMap

example : NormedAddCommGroup (LLFPB6_TraceClass H) := inferInstance
example : NormedSpace ℂ (LLFPB6_TraceClass H) := inferInstance
example : NormedSpace ℝ (LLFPB6_TraceClass H) := inferInstance
example : IsScalarTower ℝ ℂ (LLFPB6_TraceClass H) := inferInstance
example : CompleteSpace (LLFPB6_TraceClass H) := inferInstance

/-- Quotient map. -/
abbrev LLFPB6_mk (c : LLFPB6_Coefficients H) : LLFPB6_TraceClass H :=
  Submodule.Quotient.mk c

theorem LLFPB6_quotient_norm_mk_le (c : LLFPB6_Coefficients H) :
    ‖(LLFPB6_mk c : LLFPB6_TraceClass H)‖ ≤ ‖c‖ :=
  Submodule.Quotient.norm_mk_le _ c

/-- TRACEB-05: the canonical continuous quotient lift. -/
def LLFPB6_toOperator : LLFPB6_TraceClass H →L[ℂ] (H →L[ℂ] H) :=
  (LinearMap.ker (LLFPB6_synthesis (H := H)).toLinearMap).liftQL
    LLFPB6_synthesis (by intro c hc; exact hc)

theorem LLFPB6_toOperator_mk (c : LLFPB6_Coefficients H) :
    LLFPB6_toOperator (LLFPB6_mk c) = LLFPB6_synthesis c := by
  simp [LLFPB6_toOperator, LLFPB6_mk, Submodule.liftQL_apply]

theorem LLFPB6_toOperator_injective :
    Function.Injective (LLFPB6_toOperator (H := H)) := by
  intro s t hst
  induction s using Submodule.Quotient.induction_on with | _ c => ?_
  induction t using Submodule.Quotient.induction_on with | _ d => ?_
  rw [LLFPB6_toOperator_mk, LLFPB6_toOperator_mk] at hst
  exact (Submodule.Quotient.eq _).mpr (by simpa [LinearMap.mem_ker, sub_eq_zero] using hst)

theorem LLFPB6_toOperator_norm_le : ‖(LLFPB6_toOperator : LLFPB6_TraceClass H →L[ℂ] (H →L[ℂ] H))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t => ?_)
  rw [one_mul]
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  obtain ⟨c, hc, hcn⟩ := Submodule.Quotient.norm_mk_lt t hε
  have h1 : ‖LLFPB6_toOperator t‖ ≤ ‖c‖ := by
    rw [← hc]
    change ‖LLFPB6_toOperator (LLFPB6_mk c)‖ ≤ ‖c‖
    rw [LLFPB6_toOperator_mk]
    exact (LLFPB6_synthesis (H := H)).le_of_opNorm_le_of_le
      (by simpa using LLFPB6_synthesis_norm_le (H := H)) le_rfl |>.trans (by simp) 
  linarith

theorem LLFPB6_toOperator_properties :
    (∀ c : LLFPB6_Coefficients H,
      LLFPB6_toOperator (Submodule.Quotient.mk c) = LLFPB6_synthesis c) ∧
    Function.Injective (LLFPB6_toOperator (H := H)) ∧
    ‖(LLFPB6_toOperator : LLFPB6_TraceClass H →L[ℂ] (H →L[ℂ] H))‖ ≤ 1 :=
  ⟨LLFPB6_toOperator_mk, LLFPB6_toOperator_injective, LLFPB6_toOperator_norm_le⟩

end LiebLiniger.FixedPeriod.Conditional
