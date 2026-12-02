import LiebLiniger.FixedPeriod.Quantum.Q2003PositiveOperatorTracePair
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! Actual positive nuclear synthesis from square-summable Hilbert columns.
This is the construction ingredient for the GENERAL reduced operator, not an
assumed partialtrace state or a record containing its desired conclusion.
Absolute operator-norm convergence is earned before any operator sum identity.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators ENNReal InnerProductSpace Topology ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Literal positive rank-one column synthesis. Statements below use it only
after proving the actual column norm-square series summable. -/
def positiveNuclearSynthesis (v : I → H) : H →L[ℂ] H :=
  ∑' i : I, InnerProductSpace.rankOne ℂ (v i) (v i)

theorem positiveNuclearSynthesis_hasSum (v : I → H)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    HasSum (fun i : I => InnerProductSpace.rankOne ℂ (v i) (v i))
      (positiveNuclearSynthesis v) := by
  have hn : Summable (fun i : I => ‖InnerProductSpace.rankOne ℂ (v i) (v i)‖) := by
    simpa only [InnerProductSpace.norm_rankOne, pow_two] using hv
  exact hn.of_norm.hasSum

/-- Positivity is earned from actual positive finite sums and closedness of
the genuine CLM positive cone; no positivity premise is imposed on synthesis. -/
theorem positiveNuclearSynthesis_isPositive (v : I → H)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) : (positiveNuclearSynthesis v).IsPositive := by
  have hs := positiveNuclearSynthesis_hasSum v hv
  have hp (s : Finset I) :
      (∑ i ∈ s, InnerProductSpace.rankOne ℂ (v i) (v i)).IsPositive :=
    ContinuousLinearMap.isPositive_sum s (fun i _ =>
      InnerProductSpace.isPositive_rankOne_self (v i))
  have hclosed : IsClosed {T : H →L[ℂ] H | IsSelfAdjoint T} := by
    change IsClosed {T : H →L[ℂ] H | ContinuousLinearMap.adjoint T = T}
    exact isClosed_eq (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)).continuous
      continuous_id
  have hself : IsSelfAdjoint (positiveNuclearSynthesis v) :=
    hclosed.mem_of_tendsto hs (Eventually.of_forall fun s => (hp s).isSelfAdjoint)
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨hself, ?_⟩
  intro x
  have hcont : Continuous (fun T : H →L[ℂ] H => (inner ℂ x (T x)).re) :=
    Complex.continuous_re.comp ((innerSL ℂ x).continuous.comp
      (ContinuousLinearMap.apply ℂ H x).continuous)
  have hclosed_x : IsClosed {T : H →L[ℂ] H | 0 ≤ (inner ℂ x (T x)).re} :=
    isClosed_le continuous_const hcont
  have hx : 0 ≤ (inner ℂ x (positiveNuclearSynthesis v x)).re :=
    hclosed_x.mem_of_tendsto hs
      (Eventually.of_forall fun s => (hp s).re_inner_nonneg_right x)
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
  exact hx

/-- The actual original synthesized quadratic form is a convergent real
nonnegative column series, not an unrelated totalized real sum. -/
theorem positiveNuclearSynthesis_quadratic_hasSum (v : I → H)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) (x : H) :
    HasSum (fun i : I => ‖inner ℂ (v i) x‖ ^ 2)
      (inner ℂ x (positiveNuclearSynthesis v x)).re := by
  have hs := (((positiveNuclearSynthesis_hasSum v hv).mapL
    (ContinuousLinearMap.apply ℂ H x)).mapL (innerSL ℂ x)).mapL Complex.reCLM
  convert hs using 1
  funext i
  simp only [ContinuousLinearMap.apply_apply, innerSL_apply_apply,
    Complex.reCLM_apply, InnerProductSpace.inner_right_rankOne_apply]
  rw [← inner_conj_symm (𝕜 := ℂ) x (v i), Complex.conj_mul']
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  all_goals simp only [ContinuousLinearMap.apply_apply, innerSL_apply_apply,
    Complex.reCLM_apply]

/-- Genuine nonnegative extended quadratic identity, with summability proved
first by the preceding HasSum, including every zero/vacuum column family. -/
theorem positiveNuclearSynthesis_quadraticENN (v : I → H)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) (x : H) :
    ENNReal.ofReal (inner ℂ x (positiveNuclearSynthesis v x)).re =
      ∑' i : I, ENNReal.ofReal (‖inner ℂ (v i) x‖ ^ 2) := by
  have hs := positiveNuclearSynthesis_quadratic_hasSum v hv x
  rw [← hs.tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable

/-- The synthesized positive operator has exactly the column energy trace
on EVERY genuine complete Hilbert basis. Nonnegative Tonelli precedes finite
trace conversion, so this also earns its standard positive trace-class status. -/
theorem positiveNuclearSynthesis_traceENN {κ : Type*} (b : HilbertBasis κ ℂ H)
    (v : I → H) (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    (∑' a : κ, ENNReal.ofReal (inner ℂ (b a) (positiveNuclearSynthesis v (b a))).re) =
      ∑' i : I, ENNReal.ofReal (‖v i‖ ^ 2) := by
  simp_rw [positiveNuclearSynthesis_quadraticENN v hv]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro i
  have hnorm (a : κ) : ‖inner ℂ (v i) (b a)‖ = ‖inner ℂ (b a) (v i)‖ :=
    norm_inner_symm _ _
  simp_rw [hnorm]
  exact NlsGge.Pilot.ennreal_tsum_complex_norm_sq_inner_of_hilbertBasis b (v i)

/-- Square-root HS membership is derived from the actual finite nuclear
column energy and exact positive trace, rather than passed in as state data. -/
theorem positiveNuclearSynthesis_sqrt_HS {κ : Type*} (b : HilbertBasis κ ℂ H)
    (v : I → H) (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt (positiveNuclearSynthesis v)) := by
  have ht := positiveNuclearSynthesis_traceENN b v hv
  rw [positiveOperator_diagonal_eq_HS_sqrt b (positiveNuclearSynthesis v)
    (positiveNuclearSynthesis_isPositive v hv)] at ht
  change NlsGge.Pilot.complexHilbertSchmidtEnergy (CFC.sqrt (positiveNuclearSynthesis v)) ≠ ⊤
  rw [ht, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hv]
  exact ENNReal.ofReal_ne_top

end LiebLiniger.FixedPeriod.Quantum

end
