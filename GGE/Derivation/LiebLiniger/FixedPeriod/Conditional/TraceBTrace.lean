import LiebLiniger.FixedPeriod.Conditional.TraceBRankOne
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# TRACEB (L part, steps 14-18): the descended complex trace on the quotient trace-class space

SUPPORT-ONLY.  The coefficient trace `τ₀(c) = ∑' a, c a * ⟪y_a, x_a⟫` is a contractive complex linear
functional on `ℓ¹`.  For EVERY Hilbert basis `b` the basis diagonal of `σ c` is summable (as an
unordered sum) with sum `τ₀(c)`; hence `τ₀` vanishes on `ker σ`, and it descends to
`LLFPB6_trace : LLFPB6_TraceClass H →L[ℂ] ℂ` of norm at most one, with
`LLFPB6_trace (tcRankOne x y) = ⟪y, x⟫`.  No decomposition-independence of the trace is assumed: it is
derived from Parseval and an absolutely convergent double series.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open InnerProductSpace
open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Trace weight of an atom `(x, y)`: `⟪y, x⟫`. -/
def LLFPCond_aux_TB_w (a : LLFPB6_Atom H) : ℂ := inner ℂ (a.2 : H) (a.1 : H)

theorem LLFPCond_aux_TB_w_norm_le (a : LLFPB6_Atom H) : ‖LLFPCond_aux_TB_w a‖ ≤ 1 := by
  unfold LLFPCond_aux_TB_w
  have h1 : ‖(a.1 : H)‖ ≤ 1 := a.1.2
  have h2 : ‖(a.2 : H)‖ ≤ 1 := a.2.2
  calc ‖inner ℂ (a.2 : H) (a.1 : H)‖ ≤ ‖(a.2 : H)‖ * ‖(a.1 : H)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem LLFPCond_aux_TB_trace_summable (c : LLFPB6_Coefficients H) :
    Summable (fun a : LLFPB6_Atom H => c a * LLFPCond_aux_TB_w a) := by
  refine Summable.of_norm_bounded (LLFPCond_aux_TB_hasSum_norm c).summable (fun a => ?_)
  rw [norm_mul]
  calc ‖c a‖ * ‖LLFPCond_aux_TB_w a‖ ≤ ‖c a‖ * 1 :=
        mul_le_mul_of_nonneg_left (LLFPCond_aux_TB_w_norm_le a) (norm_nonneg _)
    _ = ‖c a‖ := mul_one _

/-- The coefficient trace as a linear map. -/
def LLFPCond_aux_TB_traceLinear : LLFPB6_Coefficients H →ₗ[ℂ] ℂ where
  toFun c := ∑' a, c a * LLFPCond_aux_TB_w a
  map_add' c d := by
    rw [← (LLFPCond_aux_TB_trace_summable c).tsum_add (LLFPCond_aux_TB_trace_summable d)]
    congr 1
    ext1 a
    simp [add_mul]
  map_smul' r c := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← tsum_mul_left]
    congr 1
    ext1 a
    simp [mul_assoc]

theorem LLFPCond_aux_TB_traceLinear_norm_le (c : LLFPB6_Coefficients H) :
    ‖(LLFPCond_aux_TB_traceLinear (H := H)) c‖ ≤ 1 * ‖c‖ := by
  rw [one_mul]
  change ‖∑' a, c a * LLFPCond_aux_TB_w a‖ ≤ ‖c‖
  calc ‖∑' a, c a * LLFPCond_aux_TB_w a‖ ≤ ∑' a, ‖c a * LLFPCond_aux_TB_w a‖ :=
        norm_tsum_le_tsum_norm (LLFPCond_aux_TB_trace_summable c).norm
    _ ≤ ∑' a, ‖c a‖ := by
        refine Summable.tsum_le_tsum (fun a => ?_) (LLFPCond_aux_TB_trace_summable c).norm
          (LLFPCond_aux_TB_hasSum_norm c).summable
        rw [norm_mul]
        calc ‖c a‖ * ‖LLFPCond_aux_TB_w a‖ ≤ ‖c a‖ * 1 :=
              mul_le_mul_of_nonneg_left (LLFPCond_aux_TB_w_norm_le a) (norm_nonneg _)
          _ = ‖c a‖ := mul_one _
    _ = ‖c‖ := (LLFPCond_aux_TB_hasSum_norm c).tsum_eq

/-- The coefficient trace, a contractive continuous linear functional on `ℓ¹`. -/
def LLFPB6_coeffTrace : LLFPB6_Coefficients H →L[ℂ] ℂ :=
  (LLFPCond_aux_TB_traceLinear (H := H)).mkContinuous 1 LLFPCond_aux_TB_traceLinear_norm_le

theorem LLFPB6_coeffTrace_apply (c : LLFPB6_Coefficients H) :
    LLFPB6_coeffTrace c = ∑' a, c a * LLFPCond_aux_TB_w a := rfl

/-! ### The basis diagonal -/

section Diagonal

variable {ι : Type*} (b : HilbertBasis ι ℂ H)

theorem LLFPCond_aux_TB_sq_hasSum (x : H) :
    HasSum (fun i => ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := (2 : ENNReal)) (by norm_num) (b.repr x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [LinearIsometryEquiv.norm_map] at h
  simpa only [HilbertBasis.repr_apply_apply] using h

/-- Absolute convergence of the basis diagonal of a rank-one operator, with the bound 1 for atoms. -/
theorem LLFPCond_aux_TB_pair_summable (a : LLFPB6_Atom H) :
    Summable (fun i => ‖inner ℂ (a.2 : H) (b i) * inner ℂ (b i) (a.1 : H)‖) := by
  have hx := (LLFPCond_aux_TB_sq_hasSum b (a.1 : H)).summable
  have hy := (LLFPCond_aux_TB_sq_hasSum b (a.2 : H)).summable
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_)
    ((hy.add hx).div_const 2)
  rw [norm_mul, norm_inner_symm (a.2 : H) (b i)]
  nlinarith [sq_nonneg (‖inner ℂ (b i) (a.2 : H)‖ - ‖inner ℂ (b i) (a.1 : H)‖)]

theorem LLFPCond_aux_TB_pair_tsum_le (a : LLFPB6_Atom H) :
    ∑' i, ‖inner ℂ (a.2 : H) (b i) * inner ℂ (b i) (a.1 : H)‖ ≤ 1 := by
  have hx := LLFPCond_aux_TB_sq_hasSum b (a.1 : H)
  have hy := LLFPCond_aux_TB_sq_hasSum b (a.2 : H)
  have h1 : ‖(a.1 : H)‖ ≤ 1 := a.1.2
  have h2 : ‖(a.2 : H)‖ ≤ 1 := a.2.2
  have hle : ∑' i, ‖inner ℂ (a.2 : H) (b i) * inner ℂ (b i) (a.1 : H)‖ ≤
      ∑' i, (‖inner ℂ (b i) (a.2 : H)‖ ^ 2 + ‖inner ℂ (b i) (a.1 : H)‖ ^ 2) / 2 := by
    refine Summable.tsum_le_tsum (fun i => ?_) (LLFPCond_aux_TB_pair_summable b a)
      ((hy.summable.add hx.summable).div_const 2)
    rw [norm_mul, norm_inner_symm (a.2 : H) (b i)]
    nlinarith [sq_nonneg (‖inner ℂ (b i) (a.2 : H)‖ - ‖inner ℂ (b i) (a.1 : H)‖)]
  have heq : ∑' i, (‖inner ℂ (b i) (a.2 : H)‖ ^ 2 + ‖inner ℂ (b i) (a.1 : H)‖ ^ 2) / 2 =
      (‖(a.2 : H)‖ ^ 2 + ‖(a.1 : H)‖ ^ 2) / 2 :=
    ((hy.add hx).div_const 2).tsum_eq
  rw [heq] at hle
  refine hle.trans ?_
  nlinarith [norm_nonneg (a.1 : H), norm_nonneg (a.2 : H)]

/-- The summand family on `atoms × basis`. -/
def LLFPCond_aux_TB_F (c : LLFPB6_Coefficients H) (p : LLFPB6_Atom H × ι) : ℂ :=
  c p.1 * (inner ℂ (p.1.2 : H) (b p.2) * inner ℂ (b p.2) (p.1.1 : H))

theorem LLFPCond_aux_TB_F_summable (c : LLFPB6_Coefficients H) :
    Summable (LLFPCond_aux_TB_F b c) := by
  refine Summable.of_norm ?_
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨fun a => ?_, ?_⟩
  · refine ((LLFPCond_aux_TB_pair_summable b a).mul_left ‖c a‖).congr (fun i => ?_)
    unfold LLFPCond_aux_TB_F
    exact (norm_mul _ _).symm
  · refine Summable.of_nonneg_of_le (fun a => tsum_nonneg (fun _ => norm_nonneg _))
      (fun a => ?_) (LLFPCond_aux_TB_hasSum_norm c).summable
    have key : ∀ i, ‖LLFPCond_aux_TB_F b c (a, i)‖ =
        ‖c a‖ * ‖inner ℂ (a.2 : H) (b i) * inner ℂ (b i) (a.1 : H)‖ := fun i => by
      unfold LLFPCond_aux_TB_F
      exact norm_mul _ _
    rw [tsum_congr key, tsum_mul_left]
    calc ‖c a‖ * ∑' i, ‖inner ℂ (a.2 : H) (b i) * inner ℂ (b i) (a.1 : H)‖
        ≤ ‖c a‖ * 1 := mul_le_mul_of_nonneg_left (LLFPCond_aux_TB_pair_tsum_le b a) (norm_nonneg _)
      _ = ‖c a‖ := mul_one _

/-- TRACEB-15: the basis diagonal of `σ c` has unconditional sum `τ₀(c)`. -/
theorem LLFPB6_diagonal_hasSum (c : LLFPB6_Coefficients H) :
    HasSum (fun i => inner ℂ (b i) (LLFPB6_synthesis c (b i))) (LLFPB6_coeffTrace c) := by
  have hF := (LLFPCond_aux_TB_F_summable b c).hasSum
  -- fibres over the atom
  have hA : HasSum (fun a : LLFPB6_Atom H => c a * LLFPCond_aux_TB_w a)
      (∑' p, LLFPCond_aux_TB_F b c p) := by
    refine hF.prod_fiberwise (fun a => ?_)
    have := (b.hasSum_inner_mul_inner (a.2 : H) (a.1 : H)).mul_left (c a)
    exact this
  -- fibres over the basis index
  have hI : HasSum (fun i => inner ℂ (b i) (LLFPB6_synthesis c (b i)))
      (∑' p, LLFPCond_aux_TB_F b c p) := by
    have hswap : HasSum (fun q : ι × LLFPB6_Atom H => LLFPCond_aux_TB_F b c q.swap)
        (∑' p, LLFPCond_aux_TB_F b c p) :=
      (Equiv.prodComm ι (LLFPB6_Atom H)).hasSum_iff.2 hF
    refine hswap.prod_fiberwise (fun i => ?_)
    have hs := (LLFPCond_aux_TB_summable c).hasSum
    rw [← LLFPB6_synthesis_apply] at hs
    have hm := hs.mapL ((innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ H (b i)))
    convert hm using 1
    · ext a
      simp [LLFPCond_aux_TB_F, inner_smul_right]
    · simp
  have : LLFPB6_coeffTrace c = ∑' p, LLFPCond_aux_TB_F b c p := by
    rw [LLFPB6_coeffTrace_apply]
    exact hA.tsum_eq
  rw [this]
  exact hI

end Diagonal

/-- TRACEB-17: the coefficient trace vanishes on the synthesis kernel. -/
theorem LLFPB6_coeffTrace_ker (c : LLFPB6_Coefficients H)
    (hc : c ∈ LinearMap.ker (LLFPB6_synthesis (H := H)).toLinearMap) : LLFPB6_coeffTrace c = 0 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have h := LLFPB6_diagonal_hasSum b c
  have h0 : LLFPB6_synthesis c = 0 := hc
  simp only [h0, zero_apply, inner_zero_right] at h
  exact h.unique hasSum_zero

/-- TRACEB-18: the descended trace. -/
def LLFPB6_trace : LLFPB6_TraceClass H →L[ℂ] ℂ :=
  (LinearMap.ker (LLFPB6_synthesis (H := H)).toLinearMap).liftQL LLFPB6_coeffTrace
    (fun c hc => LLFPB6_coeffTrace_ker c hc)

theorem LLFPB6_trace_mk (c : LLFPB6_Coefficients H) :
    LLFPB6_trace (LLFPB6_mk c) = LLFPB6_coeffTrace c := by
  show Submodule.liftQ _ _ _ (Submodule.Quotient.mk c) = _
  rfl

theorem LLFPB6_trace_norm_le : ‖(LLFPB6_trace : LLFPB6_TraceClass H →L[ℂ] ℂ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t => ?_)
  rw [one_mul]
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  obtain ⟨c, hc, hcn⟩ := Submodule.Quotient.norm_mk_lt t hε
  have h1 : ‖LLFPB6_trace t‖ ≤ ‖c‖ := by
    rw [← hc]
    change ‖LLFPB6_trace (LLFPB6_mk c)‖ ≤ ‖c‖
    rw [LLFPB6_trace_mk]
    exact (LLFPB6_coeffTrace (H := H)).le_opNorm c |>.trans
      (mul_le_of_le_one_left (norm_nonneg _) (by
        have := LLFPCond_aux_TB_traceLinear_norm_le (H := H)
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one this))
  linarith

/-- TRACEB-18, rank-one formula: `τ (|x⟩⟨y|) = ⟪y, x⟫`. -/
theorem LLFPB6_trace_tcRankOne (x y : H) :
    LLFPB6_trace (LLFPB6_tcRankOne x y) = inner ℂ y x := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hspec := Classical.choose_spec (LLFPB6_rankOne_coefficients_exists x y)
  have hc : LLFPB6_tcRankOne x y =
      LLFPB6_mk (Classical.choose (LLFPB6_rankOne_coefficients_exists x y)) := rfl
  rw [hc, LLFPB6_trace_mk]
  have h := LLFPB6_diagonal_hasSum b (Classical.choose (LLFPB6_rankOne_coefficients_exists x y))
  rw [hspec.1] at h
  have h2 := b.hasSum_inner_mul_inner y x
  refine h.unique ?_
  convert h2 using 1
  ext i
  simp [InnerProductSpace.rankOne_apply, inner_smul_right]

end LiebLiniger.FixedPeriod.Conditional
