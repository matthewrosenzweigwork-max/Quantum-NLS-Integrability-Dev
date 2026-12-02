import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_014FiniteBasis

/-!
A quantitative trace-norm estimate for the difference of two genuine positive
trace-class operators. The proof does not assume the infinite-dimensional
Schatten-one triangle inequality: the actual polar contraction of the difference
is tested against each positive operator's Hilbert--Schmidt factorization.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped InnerProductSpace Topology BigOperators ENNReal Classical
namespace LiebLiniger.FixedPeriod.TraceCompression
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positive_traceClass_difference_finiteBasis_bound
    (b : HilbertBasis ι ℂ H) (S T : H →L[ℂ] H)
    (hS : S.IsPositive) (hT : T.IsPositive)
    (hs : IsTraceClass b S) (ht : IsTraceClass b T)
    (s : Finset ι) :
    let P := Quantum.hilbertBasisFiniteProjection b s
    let Q := 1 - P
    let δS := (diagonalTrace b (Q ∘L S)).re
    let δT := (diagonalTrace b (Q ∘L T)).re
    traceNorm b (S - T) ≤
      (∑ i ∈ s, ∑ j ∈ s, ‖inner ℂ (b j) ((S - T) (b i))‖) +
      (δS + 2 * Real.sqrt ((diagonalTrace b S).re * δS)) +
      (δT + 2 * Real.sqrt ((diagonalTrace b T).re * δT)) := by
  let P : H →L[ℂ] H := Quantum.hilbertBasisFiniteProjection b s
  let Q : H →L[ℂ] H := 1 - P
  let D : H →L[ℂ] H := S - T
  let δS : ℝ := (diagonalTrace b (Q ∘L S)).re
  let δT : ℝ := (diagonalTrace b (Q ∘L T)).re
  have hP : IsStarProjection P := finiteBasisProjection_isStarProjection b s
  have hδS : 0 ≤ δS :=
    (positive_traceClass_complementary_product_trace b S P hS hs hP).2.2.2
  have hδT : 0 ≤ δT :=
    (positive_traceClass_complementary_product_trace b T P hT ht hP).2.2.2
  obtain ⟨U, hU, hpolar⟩ := exists_contraction_comp_eq_abs D
  have hnegU (x : H) : ‖(-U) x‖ ≤ ‖x‖ := by
    simpa only [neg_apply, norm_neg] using hU x
  have htailS (t : Finset ι) :
      (∑ i ∈ t, (inner ℂ (b i) (U ((S - P ∘L S ∘L P) (b i)))).re) ≤
        δS + 2 * Real.sqrt ((diagonalTrace b S).re * δS) := by
    simpa only [P, Q, δS] using
      positive_tail_finite_contraction_test_bound b S P U hS hs hP hU t
  have htailT (t : Finset ι) :
      (∑ i ∈ t, (inner ℂ (b i) ((-U) ((T - P ∘L T ∘L P) (b i)))).re) ≤
        δT + 2 * Real.sqrt ((diagonalTrace b T).re * δT) := by
    simpa only [P, Q, δT] using
      positive_tail_finite_contraction_test_bound b T P (-U) hT ht hP hnegU t
  have hfinite (t : Finset ι) :
      (∑ i ∈ t, (inner ℂ (b i) (U ((P ∘L D ∘L P) (b i)))).re) ≤
        ∑ i ∈ s, ∑ j ∈ s, ‖inner ℂ (b j) (D (b i))‖ := by
    simpa only [P, D] using
      finiteBasis_compression_test_bound b s t D U hU
  have hdecomp : D =
      (S - P ∘L S ∘L P) - (T - P ∘L T ∘L P) + P ∘L D ∘L P := by
    change S - T = (S - P * S * P) - (T - P * T * P) + P * (S - T) * P
    noncomm_ring
  have hpoint (i : ι) :
      (inner ℂ (b i) ((CFC.abs D) (b i))).re =
      (inner ℂ (b i) (U ((S - P ∘L S ∘L P) (b i)))).re +
      (inner ℂ (b i) ((-U) ((T - P ∘L T ∘L P) (b i)))).re +
      (inner ℂ (b i) (U ((P ∘L D ∘L P) (b i)))).re := by
    have hv : U (D (b i)) =
        U ((S - P ∘L S ∘L P) (b i)) +
        (-U) ((T - P ∘L T ∘L P) (b i)) +
        U ((P ∘L D ∘L P) (b i)) := by
      have hh := congrArg (fun V : H →L[ℂ] H => U (V (b i))) hdecomp
      calc
        U (D (b i)) =
            U (((S - P ∘L S ∘L P) - (T - P ∘L T ∘L P) +
              P ∘L D ∘L P) (b i)) := hh
        _ = _ := by
          simp only [add_apply, sub_apply, map_add, map_sub, neg_apply]
          abel
    rw [← hpolar]
    change (inner ℂ (b i) (U (D (b i)))).re = _
    rw [hv]
    simp only [inner_add_right, Complex.add_re]
  have hp : (CFC.abs D).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg D)
  let rhs : ℝ :=
    (∑ i ∈ s, ∑ j ∈ s, ‖inner ℂ (b j) (D (b i))‖) +
      (δS + 2 * Real.sqrt ((diagonalTrace b S).re * δS)) +
      (δT + 2 * Real.sqrt ((diagonalTrace b T).re * δT))
  have hrhs : 0 ≤ rhs := by
    dsimp only [rhs]
    have hm : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, ‖inner ℂ (b j) (D (b i))‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsqrt1 := Real.sqrt_nonneg ((diagonalTrace b S).re * δS)
    have hsqrt2 := Real.sqrt_nonneg ((diagonalTrace b T).re * δT)
    linarith
  have hsum (t : Finset ι) :
      (∑ i ∈ t, (inner ℂ (b i) ((CFC.abs D) (b i))).re) ≤ rhs := by
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 := htailS t
    have h2 := htailT t
    have h3 := hfinite t
    dsimp only [rhs]
    linarith
  have hENN : traceNormENN b D ≤ ENNReal.ofReal rhs := by
    unfold traceNormENN
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro t
    rw [← ENNReal.ofReal_sum_of_nonneg
      (s := t) (f := fun i => (inner ℂ (b i) ((CFC.abs D) (b i))).re)
      (fun i _ => hp.re_inner_nonneg_right (b i))]
    exact ENNReal.ofReal_le_ofReal (hsum t)
  have hreal : (traceNormENN b D).toReal ≤ rhs := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
    simpa only [ENNReal.toReal_ofReal hrhs] using this
  exact hreal

end LiebLiniger.FixedPeriod.TraceCompression
end
