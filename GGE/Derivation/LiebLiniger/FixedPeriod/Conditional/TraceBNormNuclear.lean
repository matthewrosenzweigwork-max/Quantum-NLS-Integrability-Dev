import LiebLiniger.FixedPeriod.Conditional.TraceBTrace
import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_010Polar
import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_012

/-!
# TRACEB-NORM, part (a): nuclear norm dominates the CFC trace norm

SUPPORT-ONLY.  Nothing here closes an original node.

For every Hilbert basis `b` of `H` and every `c : ℓ¹(B × B, ℂ)`, the repository's extended CFC
trace norm `TraceCompression.traceNormENN b (σ c)` (the trace of the positive operator absolute value
`CFC.abs (σ c)` in the basis `b`) is at most `ofReal ‖c‖`.  Consequently, for every
`T : LLFPB6_TraceClass H`, `traceNormENN b (J T) ≤ ofReal ‖T‖` (quotient norm), `J T` is trace class
and `traceNorm b (J T) ≤ ‖T‖`.

Proof: the polar contraction `U` with `U ∘ A = |A|` (accepted `exists_contraction_comp_eq_abs`) turns
the trace of `|A|` into the basis diagonal of `U ∘ A`; for `A = σ c` this diagonal is an unconditional
sum `∑' a, c a * ⟪y_a, U x_a⟫` (the argument of `LLFPB6_diagonal_hasSum` with `U` inserted), bounded
by `‖c‖` since `‖U x_a‖ ≤ ‖x_a‖ ≤ 1`.  No triangle inequality for the trace norm is needed.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open InnerProductSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The contracted basis diagonal -/

section Contracted

variable {ι : Type*} (b : HilbertBasis ι ℂ H) (D : H →L[ℂ] H)

/-- The atom `(D x, y)` for the atom `(x, y)`; again of norm at most one. -/
def LLFPCond_aux_TBN_atom (hD : ∀ x : H, ‖D x‖ ≤ ‖x‖) (a : LLFPB6_Atom H) : LLFPB6_Atom H :=
  (⟨D (a.1 : H), (hD _).trans a.1.2⟩, a.2)

/-- Summand family on `atoms × basis` for the trace of `D ∘ σ c`. -/
def LLFPCond_aux_TBN_F (c : LLFPB6_Coefficients H) (p : LLFPB6_Atom H × ι) : ℂ :=
  c p.1 * (inner ℂ (p.1.2 : H) (b p.2) * inner ℂ (b p.2) (D (p.1.1 : H)))

theorem LLFPCond_aux_TBN_F_summable (hD : ∀ x : H, ‖D x‖ ≤ ‖x‖) (c : LLFPB6_Coefficients H) :
    Summable (LLFPCond_aux_TBN_F b D c) := by
  refine Summable.of_norm ?_
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨fun a => ?_, ?_⟩
  · refine ((LLFPCond_aux_TB_pair_summable b
      (LLFPCond_aux_TBN_atom D hD a)).mul_left ‖c a‖).congr (fun i => ?_)
    unfold LLFPCond_aux_TBN_F
    exact (norm_mul _ _).symm
  · refine Summable.of_nonneg_of_le (fun a => tsum_nonneg (fun _ => norm_nonneg _))
      (fun a => ?_) (LLFPCond_aux_TB_hasSum_norm c).summable
    have key : ∀ i, ‖LLFPCond_aux_TBN_F b D c (a, i)‖ =
        ‖c a‖ * ‖inner ℂ ((LLFPCond_aux_TBN_atom D hD a).2 : H) (b i) *
          inner ℂ (b i) ((LLFPCond_aux_TBN_atom D hD a).1 : H)‖ := fun i => by
      unfold LLFPCond_aux_TBN_F
      exact norm_mul _ _
    rw [tsum_congr key, tsum_mul_left]
    calc ‖c a‖ * ∑' i, ‖inner ℂ ((LLFPCond_aux_TBN_atom D hD a).2 : H) (b i) *
            inner ℂ (b i) ((LLFPCond_aux_TBN_atom D hD a).1 : H)‖
        ≤ ‖c a‖ * 1 := mul_le_mul_of_nonneg_left
          (LLFPCond_aux_TB_pair_tsum_le b (LLFPCond_aux_TBN_atom D hD a)) (norm_nonneg _)
      _ = ‖c a‖ := mul_one _

/-- The basis diagonal of `D ∘ σ c` has unconditional sum `∑' a, c a * ⟪y_a, D x_a⟫`. -/
theorem LLFPB6_contracted_diagonal_hasSum (hD : ∀ x : H, ‖D x‖ ≤ ‖x‖)
    (c : LLFPB6_Coefficients H) :
    HasSum (fun i => inner ℂ (b i) (D (LLFPB6_synthesis c (b i))))
      (∑' a : LLFPB6_Atom H, c a * inner ℂ (a.2 : H) (D (a.1 : H))) := by
  have hF := (LLFPCond_aux_TBN_F_summable b D hD c).hasSum
  have hA : HasSum (fun a : LLFPB6_Atom H => c a * inner ℂ (a.2 : H) (D (a.1 : H)))
      (∑' p, LLFPCond_aux_TBN_F b D c p) := by
    refine hF.prod_fiberwise (fun a => ?_)
    exact (b.hasSum_inner_mul_inner (a.2 : H) (D (a.1 : H))).mul_left (c a)
  have hI : HasSum (fun i => inner ℂ (b i) (D (LLFPB6_synthesis c (b i))))
      (∑' p, LLFPCond_aux_TBN_F b D c p) := by
    have hswap : HasSum (fun q : ι × LLFPB6_Atom H => LLFPCond_aux_TBN_F b D c q.swap)
        (∑' p, LLFPCond_aux_TBN_F b D c p) :=
      (Equiv.prodComm ι (LLFPB6_Atom H)).hasSum_iff.2 hF
    refine hswap.prod_fiberwise (fun i => ?_)
    have hs := (LLFPCond_aux_TB_summable c).hasSum
    rw [← LLFPB6_synthesis_apply] at hs
    have hm := hs.mapL ((innerSL ℂ (b i)).comp (D.comp (ContinuousLinearMap.apply ℂ H (b i))))
    convert hm using 1
    · ext a
      simp [LLFPCond_aux_TBN_F]
    · simp
  rw [hA.tsum_eq]
  exact hI

end Contracted

/-- A coefficient functional with weights of modulus at most one is bounded by the `ℓ¹` norm. -/
theorem LLFPCond_aux_TBN_weighted_norm_le (c : LLFPB6_Coefficients H) (w : LLFPB6_Atom H → ℂ)
    (hw : ∀ a, ‖w a‖ ≤ 1) : ‖∑' a, c a * w a‖ ≤ ‖c‖ := by
  have hsum : Summable (fun a : LLFPB6_Atom H => ‖c a * w a‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
      (LLFPCond_aux_TB_hasSum_norm c).summable
    rw [norm_mul]
    calc ‖c a‖ * ‖w a‖ ≤ ‖c a‖ * 1 := mul_le_mul_of_nonneg_left (hw a) (norm_nonneg _)
      _ = ‖c a‖ := mul_one _
  calc ‖∑' a, c a * w a‖ ≤ ∑' a, ‖c a * w a‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' a, ‖c a‖ := by
        refine Summable.tsum_le_tsum (fun a => ?_) hsum (LLFPCond_aux_TB_hasSum_norm c).summable
        rw [norm_mul]
        calc ‖c a‖ * ‖w a‖ ≤ ‖c a‖ * 1 := mul_le_mul_of_nonneg_left (hw a) (norm_nonneg _)
          _ = ‖c a‖ := mul_one _
    _ = ‖c‖ := (LLFPCond_aux_TB_hasSum_norm c).tsum_eq

/-- TRACEB-NORM (a), coefficient form: `Tr |σ c| ≤ ‖c‖_{ℓ¹}` for every Hilbert basis. -/
theorem LLFPB6_traceNormENN_synthesis_le {ι : Type*} (b : HilbertBasis ι ℂ H)
    (c : LLFPB6_Coefficients H) :
    TraceCompression.traceNormENN b (LLFPB6_synthesis c) ≤ ENNReal.ofReal ‖c‖ := by
  obtain ⟨U, hU, hUA⟩ := TraceCompression.exists_contraction_comp_eq_abs
    (LLFPB6_synthesis c)
  have h := LLFPB6_contracted_diagonal_hasSum b U hU c
  have hp : (CFC.abs (LLFPB6_synthesis c)).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg _)
  have hterm : ∀ i, inner ℂ (b i) (U (LLFPB6_synthesis c (b i))) =
      inner ℂ (b i) (CFC.abs (LLFPB6_synthesis c) (b i)) := fun i => by
    rw [← hUA]; rfl
  simp only [hterm] at h
  have hre := h.mapL Complex.reCLM
  have hnn : ∀ i, 0 ≤ (inner ℂ (b i) (CFC.abs (LLFPB6_synthesis c) (b i))).re :=
    fun i => hp.re_inner_nonneg_right (b i)
  unfold TraceCompression.traceNormENN
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn (by simpa using hre.summable)]
  apply ENNReal.ofReal_le_ofReal
  have hv : (∑' i, (inner ℂ (b i) (CFC.abs (LLFPB6_synthesis c) (b i))).re) =
      (∑' a : LLFPB6_Atom H, c a * inner ℂ (a.2 : H) (U (a.1 : H))).re := by
    simpa using hre.tsum_eq
  rw [hv]
  refine (Complex.re_le_norm _).trans (LLFPCond_aux_TBN_weighted_norm_le c _ (fun a => ?_))
  calc ‖inner ℂ (a.2 : H) (U (a.1 : H))‖ ≤ ‖(a.2 : H)‖ * ‖U (a.1 : H)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul a.2.2 ((hU _).trans a.1.2) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- TRACEB-NORM (a): `Tr |J T| ≤ ‖T‖` for the quotient norm, for every Hilbert basis. -/
theorem LLFPB6_traceNormENN_toOperator_le {ι : Type*} (b : HilbertBasis ι ℂ H)
    (T : LLFPB6_TraceClass H) :
    TraceCompression.traceNormENN b (LLFPB6_toOperator T) ≤ ENNReal.ofReal ‖T‖ := by
  refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
  obtain ⟨c, hc, hcn⟩ := Submodule.Quotient.norm_mk_lt T (ε := (ε : ℝ)) (by exact_mod_cast hε)
  have h1 := LLFPB6_traceNormENN_synthesis_le b c
  rw [← LLFPB6_toOperator_mk] at h1
  have hc' : (LLFPB6_mk c : LLFPB6_TraceClass H) = T := hc
  rw [hc'] at h1
  refine h1.trans ((ENNReal.ofReal_le_ofReal hcn.le).trans (le_of_eq ?_))
  exact (ENNReal.ofReal_add (norm_nonneg T) ε.coe_nonneg).trans
    (congrArg _ ENNReal.ofReal_coe_nnreal)

/-- The image of every trace-class element has finite CFC trace norm (every Hilbert basis). -/
theorem LLFPB6_toOperator_isTraceClass {ι : Type*} (b : HilbertBasis ι ℂ H)
    (T : LLFPB6_TraceClass H) :
    TraceCompression.IsTraceClass b (LLFPB6_toOperator T) :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (LLFPB6_traceNormENN_toOperator_le b T)

/-- TRACEB-NORM (a), real form: `traceNorm b (J T) ≤ ‖T‖`. -/
theorem LLFPB6_traceNorm_toOperator_le {ι : Type*} (b : HilbertBasis ι ℂ H)
    (T : LLFPB6_TraceClass H) :
    TraceCompression.traceNorm b (LLFPB6_toOperator T) ≤ ‖T‖ := by
  unfold TraceCompression.traceNorm
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (LLFPB6_traceNormENN_toOperator_le b T)

end LiebLiniger.FixedPeriod.Conditional
