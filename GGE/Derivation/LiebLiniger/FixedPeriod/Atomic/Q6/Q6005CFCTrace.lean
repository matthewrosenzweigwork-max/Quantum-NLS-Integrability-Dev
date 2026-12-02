import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_010Polar
import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_012

/-! Rank-one estimates for the actual CFC absolute-value trace. The
compression argument's polar contraction is used only to prove the exact
two-term triangle estimate needed below; no nuclear representation or
unproved trace-class ideal interface is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace Topology ENNReal
namespace LiebLiniger.FixedPeriod.RankOneTensor
open TraceCompression
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem rankOne_diagonal_summable (b : HilbertBasis ι ℂ H) (x y : H) :
    Summable (fun i => inner ℂ (b i) (InnerProductSpace.rankOne ℂ x y (b i))) := by
  have h := diagonalTrace_rankOne_comp_summable_norm b
    (ContinuousLinearMap.id ℂ H) x y
  simpa only [ContinuousLinearMap.comp_id] using h.of_norm

theorem rankOne_diagonalTrace (b : HilbertBasis ι ℂ H) (x y : H) :
    diagonalTrace b (InnerProductSpace.rankOne ℂ x y) = inner ℂ y x := by
  simpa only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_apply] using
    diagonalTrace_rankOne_comp b (ContinuousLinearMap.id ℂ H) x y

theorem traceNormENN_of_abs_summable (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H)
    (hs : Summable (fun i => inner ℂ (b i) (CFC.abs A (b i)))) :
    traceNormENN b A = ENNReal.ofReal (diagonalTrace b (CFC.abs A)).re := by
  have hp : (CFC.abs A).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg A)
  have hr := hs.hasSum.mapL Complex.reCLM
  have hn (i : ι) : 0 ≤ (inner ℂ (b i) (CFC.abs A (b i))).re := by
    exact hp.re_inner_nonneg_right (b i)
  have hsre : Summable (fun i => (inner ℂ (b i) (CFC.abs A (b i))).re) := hr.summable
  change (∑' i, ENNReal.ofReal (inner ℂ (b i) (CFC.abs A (b i))).re) = _
  exact (ENNReal.ofReal_tsum_of_nonneg hn hsre).symm.trans
    (congrArg ENNReal.ofReal hr.tsum_eq)

theorem rankOne_self_trace (b : HilbertBasis ι ℂ H) (x : H) :
    (InnerProductSpace.rankOne ℂ x x).IsPositive ∧
      IsTraceClass b (InnerProductSpace.rankOne ℂ x x) ∧
      diagonalTrace b (InnerProductSpace.rankOne ℂ x x) = ((‖x‖ ^ 2 : ℝ) : ℂ) ∧
      traceNormENN b (InnerProductSpace.rankOne ℂ x x) = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hp := InnerProductSpace.isPositive_rankOne_self (𝕜 := ℂ) x
  have ha : CFC.abs (InnerProductSpace.rankOne ℂ x x) =
      InnerProductSpace.rankOne ℂ x x := CFC.abs_of_nonneg _
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr hp)
  have hs := rankOne_diagonal_summable b x x
  have ht : diagonalTrace b (InnerProductSpace.rankOne ℂ x x) =
      ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [rankOne_diagonalTrace, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hn : traceNormENN b (InnerProductSpace.rankOne ℂ x x) =
      ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [traceNormENN_of_abs_summable b _ (by simpa only [ha] using hs),
      ha, ht, Complex.ofReal_re]
  refine ⟨hp, ?_, ht, hn⟩
  unfold IsTraceClass
  rw [hn]
  exact ENNReal.ofReal_ne_top

/-- Exact rank-one difference estimate in the original ambient Schatten-one
norm. In particular, finiteness is proved before the real trace norm is used. -/
theorem rankOne_self_traceNorm_difference (b : HilbertBasis ι ℂ H) (x y : H) :
    IsTraceClass b (InnerProductSpace.rankOne ℂ x x - InnerProductSpace.rankOne ℂ y y) ∧
      traceNorm b (InnerProductSpace.rankOne ℂ x x - InnerProductSpace.rankOne ℂ y y) ≤
        (‖x‖ + ‖y‖) * ‖x - y‖ := by
  let D : H →L[ℂ] H :=
    InnerProductSpace.rankOne ℂ x x - InnerProductSpace.rankOne ℂ y y
  obtain ⟨U, hU, hpolar⟩ := exists_contraction_comp_eq_abs D
  have ha : CFC.abs D =
      InnerProductSpace.rankOne ℂ (U (x - y)) x +
        InnerProductSpace.rankOne ℂ (U y) (x - y) := by
    rw [← hpolar]
    ext z
    simp only [D, ContinuousLinearMap.comp_apply, sub_apply,
      add_apply, InnerProductSpace.rankOne_apply,
      map_sub, map_smul]
    abel
  have h1 := rankOne_diagonal_summable b (U (x-y)) x
  have h2 := rankOne_diagonal_summable b (U y) (x-y)
  have hs : Summable (fun i => inner ℂ (b i) (CFC.abs D (b i))) := by
    simpa only [ha, add_apply, inner_add_right] using h1.add h2
  have ht : diagonalTrace b (CFC.abs D) =
      inner ℂ x (U (x-y)) + inner ℂ (x-y) (U y) := by
    rw [ha, diagonalTrace]
    simp only [add_apply, inner_add_right]
    rw [h1.tsum_add h2]
    change diagonalTrace b (InnerProductSpace.rankOne ℂ (U (x-y)) x) +
      diagonalTrace b (InnerProductSpace.rankOne ℂ (U y) (x-y)) = _
    rw [rankOne_diagonalTrace, rankOne_diagonalTrace]
  have hreal : (diagonalTrace b (CFC.abs D)).re ≤ (‖x‖ + ‖y‖) * ‖x-y‖ := by
    rw [ht, Complex.add_re]
    calc
      _ ≤ ‖x‖ * ‖U (x-y)‖ + ‖x-y‖ * ‖U y‖ :=
        add_le_add ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
          ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
      _ ≤ ‖x‖ * ‖x-y‖ + ‖x-y‖ * ‖y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hU (x-y)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hU y) (norm_nonneg _))
      _ = _ := by ring
  have hbound : traceNormENN b D ≤ ENNReal.ofReal ((‖x‖ + ‖y‖) * ‖x-y‖) := by
    rw [traceNormENN_of_abs_summable b D hs]
    exact ENNReal.ofReal_le_ofReal hreal
  have hf : IsTraceClass b D := ne_of_lt (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top)
  refine ⟨hf, ?_⟩
  change (traceNormENN b D).toReal ≤ _
  simpa only [ENNReal.toReal_ofReal
    (mul_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y)) (norm_nonneg _))] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

end LiebLiniger.FixedPeriod.RankOneTensor
end
