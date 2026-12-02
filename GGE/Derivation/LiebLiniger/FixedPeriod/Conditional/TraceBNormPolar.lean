import LiebLiniger.FixedPeriod.Conditional.TraceBNormNuclear
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# TRACEB-NORM, part (b): the CFC trace norm dominates the nuclear norm

SUPPORT-ONLY.  Nothing here closes an original node.

For every Hilbert basis `b` and every `A : H →L[ℂ] H` with `IsTraceClass b A` (finite
`traceNormENN b A`, the trace of the actual positive operator `CFC.abs A`), there is
`S : LLFPB6_TraceClass H` with `J S = A` and `‖S‖ ≤ traceNorm b A` (quotient norm).

Proof (polar decomposition / singular value expansion without singular values):
* `P = |A| = CFC.abs A`, `s = CFC.sqrt P`; `s` is positive, `s ∘ s = P`, so the column norms satisfy
  `‖s b_i‖² = ⟪b_i, P b_i⟫` and `traceNorm b A = ∑ ‖s b_i‖²` (finite by assumption);
* the polar contraction `U` with `U ∘ P = A` (`‖A x‖ = ‖P x‖`, extension of the isometry
  `P x ↦ A x` from the closure of the range; the proof of the accepted `exists_contraction_comp_eq_abs`
  with the roles of the two operators generalised);
* `A z = U s (s z) = ∑_i ⟪s b_i, z⟫ • U s b_i = ∑_i |U s b_i⟩⟨s b_i| z`;
* `S = ∑_i tcRankOne (U s b_i) (s b_i)` converges absolutely in the quotient norm because
  `‖tcRankOne x y‖ = ‖x‖‖y‖` and `‖U s b_i‖ ‖s b_i‖ ≤ ‖s b_i‖²`; `J` is continuous and injective.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open InnerProductSpace
open scoped ENNReal InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Douglas-type factorisation: if `‖B x‖ ≤ ‖A x‖` for all `x`, then `B = U ∘ A` for a contraction `U`.
Same proof as the accepted `TraceCompression.exists_contraction_comp_eq_abs` (there `B = |A|`). -/
theorem LLFPCond_aux_TBN_exists_contraction_comp_eq (A B : H →L[ℂ] H)
    (hAB : ∀ x : H, ‖B x‖ ≤ ‖A x‖) :
    ∃ U : H →L[ℂ] H, (∀ x : H, ‖U x‖ ≤ ‖x‖) ∧ U ∘L A = B := by
  let K : Submodule ℂ H := A.toLinearMap.range.topologicalClosure
  let e : H →ₗ[ℂ] K := A.toLinearMap.codRestrict K
    (fun x => A.toLinearMap.range.le_topologicalClosure (LinearMap.mem_range_self _ x))
  have hd : DenseRange e := by
    intro x
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hx : (x : H) ∈ closure (Set.range A) := x.property
    obtain ⟨y, ⟨z, hz⟩, hy⟩ := Metric.mem_closure_iff.mp hx ε hε
    refine ⟨e z, ⟨z, rfl⟩, ?_⟩
    change dist (x : H) (A z) < ε
    simpa only [hz] using hy
  have he (x : H) : ‖B x‖ ≤ 1 * ‖e x‖ := by
    change ‖B x‖ ≤ 1 * ‖A x‖
    rw [one_mul]
    exact hAB x
  let V : K →L[ℂ] H := B.toLinearMap.extendOfNorm e
  have hV (x : K) : ‖V x‖ ≤ ‖x‖ := by
    simpa only [one_mul] using
      (LinearMap.norm_extendOfNorm_apply_le (f := B.toLinearMap) (e := e) hd 1 he x)
  have hVe (x : H) : V (e x) = B x :=
    LinearMap.extendOfNorm_eq hd ⟨1, he⟩ x
  let U : H →L[ℂ] H := V ∘L K.orthogonalProjectionOnto
  refine ⟨U, ?_, ?_⟩
  · intro x
    exact (hV (K.orthogonalProjectionOnto x)).trans (K.norm_orthogonalProjectionOnto_apply_le x)
  · ext x
    change V (K.orthogonalProjectionOnto (A x)) = B x
    have hproj : K.orthogonalProjectionOnto (A x) = e x :=
      K.orthogonalProjectionOnto_mem_subspace_eq_self (e x)
    rw [hproj, hVe]

/-- The polar contraction `U` with `U ∘ |A| = A`. -/
theorem LLFPCond_aux_TBN_polar (A : H →L[ℂ] H) :
    ∃ U : H →L[ℂ] H, (∀ x : H, ‖U x‖ ≤ ‖x‖) ∧ U ∘L CFC.abs A = A :=
  LLFPCond_aux_TBN_exists_contraction_comp_eq (CFC.abs A) A
    (fun x => (TraceCompression.norm_abs_apply_eq A x).ge)

/-- TRACEB-NORM (b), operator form: every operator with finite CFC trace norm is the image under `J`
of a trace-class element of quotient norm at most `traceNorm b A`. -/
theorem LLFPB6_exists_preimage_of_isTraceClass {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (hA : TraceCompression.IsTraceClass b A) :
    ∃ S : LLFPB6_TraceClass H, LLFPB6_toOperator S = A ∧
      ‖S‖ ≤ TraceCompression.traceNorm b A := by
  obtain ⟨U, hU, hUP⟩ := LLFPCond_aux_TBN_polar A
  have hPnn : 0 ≤ CFC.abs A := CFC.abs_nonneg A
  have hP : (CFC.abs A).IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hPnn
  have hs : (CFC.sqrt (CFC.abs A)).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
  have hss : ∀ x : H, CFC.sqrt (CFC.abs A) (CFC.sqrt (CFC.abs A) x) = CFC.abs A x := fun x =>
    congrArg (fun T : H →L[ℂ] H => T x) (CFC.sqrt_mul_sqrt_self (CFC.abs A) hPnn)
  set s : H →L[ℂ] H := CFC.sqrt (CFC.abs A) with hs_def
  -- column identity
  have hcol : ∀ i, (inner ℂ (b i) (CFC.abs A (b i))).re = ‖s (b i)‖ ^ 2 := by
    intro i
    rw [← hss, ← hs.inner_left_eq_inner_right (b i) (s (b i))]
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (s (b i))
  have hE : TraceCompression.traceNormENN b A = ∑' i, ENNReal.ofReal (‖s (b i)‖ ^ 2) := by
    unfold TraceCompression.traceNormENN
    exact tsum_congr (fun i => by rw [hcol i])
  have hsum : Summable (fun i => ‖s (b i)‖ ^ 2) := by
    have h := ENNReal.summable_toReal (f := fun i => ENNReal.ofReal (‖s (b i)‖ ^ 2))
      (by rw [← hE]; exact hA)
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have hnorm : TraceCompression.traceNorm b A = ∑' i, ‖s (b i)‖ ^ 2 := by
    unfold TraceCompression.traceNorm
    rw [hE, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))]
  -- the trace-class series
  have hterm : Summable (fun i => ‖LLFPB6_tcRankOne (U (s (b i))) (s (b i))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hsum
    rw [LLFPB6_tcRankOne_norm]
    calc ‖U (s (b i))‖ * ‖s (b i)‖ ≤ ‖s (b i)‖ * ‖s (b i)‖ :=
          mul_le_mul_of_nonneg_right (hU _) (norm_nonneg _)
      _ = ‖s (b i)‖ ^ 2 := (sq _).symm
  have hSsum : Summable (fun i => LLFPB6_tcRankOne (U (s (b i))) (s (b i))) :=
    Summable.of_norm hterm
  refine ⟨∑' i, LLFPB6_tcRankOne (U (s (b i))) (s (b i)), ?_, ?_⟩
  · have h1 := hSsum.hasSum.mapL (LLFPB6_toOperator : LLFPB6_TraceClass H →L[ℂ] (H →L[ℂ] H))
    ext z
    have h2 := h1.mapL (ContinuousLinearMap.apply ℂ H z)
    simp only [ContinuousLinearMap.apply_apply, LLFPB6_tcRankOne_toOperator, rankOne_apply] at h2
    have h3 := (b.hasSum_repr (s z)).mapL (U.comp s)
    refine h2.unique ?_
    convert h3 using 1
    · ext1 i
      simp only [HilbertBasis.repr_apply_apply, ContinuousLinearMap.comp_apply, map_smul]
      rw [hs.inner_left_eq_inner_right (b i) z |>.symm]
    · simp only [ContinuousLinearMap.comp_apply]
      rw [hss z, ← ContinuousLinearMap.comp_apply U, hUP]
  · calc ‖∑' i, LLFPB6_tcRankOne (U (s (b i))) (s (b i))‖
        ≤ ∑' i, ‖LLFPB6_tcRankOne (U (s (b i))) (s (b i))‖ := norm_tsum_le_tsum_norm hterm
      _ ≤ ∑' i, ‖s (b i)‖ ^ 2 := by
          refine Summable.tsum_le_tsum (fun i => ?_) hterm hsum
          rw [LLFPB6_tcRankOne_norm]
          calc ‖U (s (b i))‖ * ‖s (b i)‖ ≤ ‖s (b i)‖ * ‖s (b i)‖ :=
                mul_le_mul_of_nonneg_right (hU _) (norm_nonneg _)
            _ = ‖s (b i)‖ ^ 2 := (sq _).symm
      _ = TraceCompression.traceNorm b A := hnorm.symm

/-- TRACEB-NORM (b): `‖T‖ ≤ traceNorm b (J T)` for the quotient norm, for every Hilbert basis. -/
theorem LLFPB6_norm_le_traceNorm_toOperator {ι : Type*} (b : HilbertBasis ι ℂ H)
    (T : LLFPB6_TraceClass H) :
    ‖T‖ ≤ TraceCompression.traceNorm b (LLFPB6_toOperator T) := by
  obtain ⟨S, hSJ, hSn⟩ := LLFPB6_exists_preimage_of_isTraceClass b (LLFPB6_toOperator T)
    (LLFPB6_toOperator_isTraceClass b T)
  have hST : S = T := LLFPB6_toOperator_injective hSJ
  rw [← hST]
  exact hSn.trans (by rw [hST])

end LiebLiniger.FixedPeriod.Conditional
