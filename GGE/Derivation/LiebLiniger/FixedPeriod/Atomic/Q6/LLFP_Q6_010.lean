import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_010Holder

/-! Q6-010 block estimates: actual positive trace-class complementary and
off-diagonal blocks for every orthogonal projection on the original Hilbert
space. LLFP_Q6_010Whole additionally binds the required product-trace bridge. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace Topology BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.TraceCompression
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adjoint_column_sum (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2)) :
    Summable (fun i => ‖A.adjoint (b i)‖ ^ 2) ∧
      (∑' i, ‖A.adjoint (b i)‖ ^ 2) = ∑' i, ‖A (b i)‖ ^ 2 := by
  have hhs : NlsGge.Pilot.IsComplexHilbertSchmidt A.adjoint := by
    unfold NlsGge.Pilot.IsComplexHilbertSchmidt
    rw [NlsGge.Pilot.complexHilbertSchmidtEnergy_eq_basis A.adjoint b,
      ← NlsGge.Pilot.complex_ennreal_basis_energy_eq_adjoint_basis A b b]
    exact hA.tsum_ofReal_ne_top
  have hadj := NlsGge.Pilot.summable_basis_of_isComplexHilbertSchmidt b hhs
  refine ⟨hadj, ?_⟩
  apply (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg (fun _ => sq_nonneg _)) (tsum_nonneg (fun _ => sq_nonneg _))).mp
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hadj,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hA]
  exact (NlsGge.Pilot.complex_ennreal_basis_energy_eq_adjoint_basis A b b).symm

theorem gram_trace_eq_column_sum (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2)) :
    (A ∘L A.adjoint).IsPositive ∧
      Summable (fun i => ‖inner ℂ (b i) ((A ∘L A.adjoint) (b i))‖) ∧
      diagonalTrace b (A ∘L A.adjoint) = ((∑' i, ‖A (b i)‖ ^ 2 : ℝ) : ℂ) ∧
      traceNormENN b (A ∘L A.adjoint) = ENNReal.ofReal (∑' i, ‖A (b i)‖ ^ 2) := by
  obtain ⟨hadj, heq⟩ := adjoint_column_sum b A hA
  have hp : (A ∘L A.adjoint).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (mul_star_self_nonneg A)
  have hterm (i : ι) : inner ℂ (b i) ((A ∘L A.adjoint) (b i)) =
      (‖A.adjoint (b i)‖ ^ 2 : ℝ) := by
    rw [ContinuousLinearMap.comp_apply, ← A.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have hn : Summable (fun i => ‖inner ℂ (b i) ((A ∘L A.adjoint) (b i))‖) := by
    apply hadj.congr
    intro i
    rw [hterm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine ⟨hp, hn, ?_, ?_⟩
  · unfold diagonalTrace
    simp_rw [hterm]
    rw [← heq]
    exact (hadj.hasSum.mapL Complex.ofRealCLM).tsum_eq
  · unfold traceNormENN
    rw [CFC.abs_of_nonneg _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr hp)]
    simp_rw [hterm, Complex.ofReal_re]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hadj, heq]

/-- The symmetric-block estimates in original Q6-010. The projection is arbitrary, not finite-rank;
the trace and trace norm are the original diagonal trace and Tr sqrt(A†A).
Their finiteness and the summability of the positive diagonal are conclusions.
The whole-node endpoint in LLFP_Q6_010Whole also includes the cyclic trace bridge. -/
theorem positive_traceClass_offDiagonal_blocks
    (b : HilbertBasis ι ℂ H) (S P : H →L[ℂ] H)
    (hS : S.IsPositive) (htrace : IsTraceClass b S) (hP : IsStarProjection P) :
    let Q := 1 - P
    let δ := (diagonalTrace b (Q ∘L S ∘L Q)).re
    (Q ∘L S ∘L Q).IsPositive ∧
      Summable (fun i => ‖inner ℂ (b i) (S (b i))‖) ∧
      Summable (fun i => ‖inner ℂ (b i) ((Q ∘L S ∘L Q) (b i))‖) ∧
      0 ≤ δ ∧
      IsTraceClass b (Q ∘L S ∘L Q) ∧
      (traceNormENN b (Q ∘L S ∘L Q)).toReal = δ ∧
      IsTraceClass b (P ∘L S ∘L Q) ∧
      IsTraceClass b (Q ∘L S ∘L P) ∧
      (traceNormENN b (P ∘L S ∘L Q)).toReal ≤
        Real.sqrt ((diagonalTrace b S).re * δ) ∧
      (traceNormENN b (Q ∘L S ∘L P)).toReal ≤
        Real.sqrt ((diagonalTrace b S).re * δ) := by
  let Q : H →L[ℂ] H := 1 - P
  let R : H →L[ℂ] H := CFC.sqrt S
  let A : H →L[ℂ] H := P ∘L R
  let B : H →L[ℂ] H := Q ∘L R
  have hQ : IsStarProjection Q := hP.one_sub
  have hPa : P.adjoint = P := hP.isSelfAdjoint.adjoint_eq
  have hQa : Q.adjoint = Q := hQ.isSelfAdjoint.adjoint_eq
  have hR : R.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg S)
  have hRa : R.adjoint = R := hR.isSelfAdjoint.adjoint_eq
  have hsquare : R ∘L R = S :=
    CFC.sqrt_mul_sqrt_self S (ContinuousLinearMap.nonneg_iff_isPositive.mpr hS)
  have hRfinite : NlsGge.Pilot.IsComplexHilbertSchmidt R := by
    change traceNormENN b S ≠ ∞ at htrace
    unfold traceNormENN at htrace
    rw [CFC.abs_of_nonneg S (ContinuousLinearMap.nonneg_iff_isPositive.mpr hS),
      Quantum.positiveOperator_diagonal_eq_HS_sqrt b S hS] at htrace
    exact htrace
  have hRs := NlsGge.Pilot.summable_basis_of_isComplexHilbertSchmidt b hRfinite
  have hPnorm (x : H) : ‖P x‖ ≤ ‖x‖ :=
    (P.le_opNorm x).trans (by nlinarith [IsStarProjection.norm_le P hP, norm_nonneg x])
  have hQnorm (x : H) : ‖Q x‖ ≤ ‖x‖ :=
    (Q.le_opNorm x).trans (by nlinarith [IsStarProjection.norm_le Q hQ, norm_nonneg x])
  have hAs : Summable (fun i => ‖A (b i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (hPnorm (R (b i))) 2) hRs
  have hBs : Summable (fun i => ‖B (b i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (hQnorm (R (b i))) 2) hRs
  have hAsum : (∑' i, ‖A (b i)‖ ^ 2) ≤ ∑' i, ‖R (b i)‖ ^ 2 :=
    hAs.tsum_le_tsum
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (hPnorm (R (b i))) 2) hRs
  have hAB : A ∘L B.adjoint = P ∘L S ∘L Q := by
    simp only [A, B, ContinuousLinearMap.adjoint_comp, hRa, hQa]
    rw [ContinuousLinearMap.comp_assoc P R,
      ← ContinuousLinearMap.comp_assoc R R Q, hsquare]
  have hBA : B ∘L A.adjoint = Q ∘L S ∘L P := by
    simp only [A, B, ContinuousLinearMap.adjoint_comp, hRa, hPa]
    rw [ContinuousLinearMap.comp_assoc Q R,
      ← ContinuousLinearMap.comp_assoc R R P, hsquare]
  have hBB : B ∘L B.adjoint = Q ∘L S ∘L Q := by
    simp only [B, ContinuousLinearMap.adjoint_comp, hRa, hQa]
    rw [ContinuousLinearMap.comp_assoc Q R,
      ← ContinuousLinearMap.comp_assoc R R Q, hsquare]
  have hRR : R ∘L R.adjoint = S := by rw [hRa, hsquare]
  obtain ⟨_, hSsum, hStrace, _⟩ := gram_trace_eq_column_sum b R hRs
  rw [hRR] at hSsum hStrace
  obtain ⟨hBpos, hBsum, hBtrace, hBnorm⟩ := gram_trace_eq_column_sum b B hBs
  rw [hBB] at hBpos hBsum hBtrace hBnorm
  have hδ : (diagonalTrace b (Q ∘L S ∘L Q)).re = ∑' i, ‖B (b i)‖ ^ 2 := by
    rw [hBtrace, Complex.ofReal_re]
  have hτ : (diagonalTrace b S).re = ∑' i, ‖R (b i)‖ ^ 2 := by
    rw [hStrace, Complex.ofReal_re]
  have hABle := traceNormENN_comp_adjoint_le b A B hAs hBs
  have hBALe := traceNormENN_comp_adjoint_le b B A hBs hAs
  rw [hAB] at hABle
  rw [hBA, mul_comm (∑' i, ‖B (b i)‖ ^ 2)] at hBALe
  have hfinal : Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) * (∑' i, ‖B (b i)‖ ^ 2)) ≤
      Real.sqrt ((diagonalTrace b S).re * (diagonalTrace b (Q ∘L S ∘L Q)).re) := by
    rw [hτ, hδ]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hAsum
      (tsum_nonneg (fun _ => sq_nonneg _)))
  have hABfinite : IsTraceClass b (P ∘L S ∘L Q) :=
    ne_of_lt (lt_of_le_of_lt hABle ENNReal.ofReal_lt_top)
  have hBAfinite : IsTraceClass b (Q ∘L S ∘L P) :=
    ne_of_lt (lt_of_le_of_lt hBALe ENNReal.ofReal_lt_top)
  refine ⟨hBpos, hSsum, hBsum, ?_, ?_, ?_, hABfinite, hBAfinite, ?_, ?_⟩
  · rw [hδ]
    exact tsum_nonneg (fun _ => sq_nonneg _)
  · change traceNormENN b (Q ∘L S ∘L Q) ≠ ∞
    rw [hBnorm]
    exact ENNReal.ofReal_ne_top
  · rw [hBnorm, hδ, ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))]
  · have hreal : (traceNormENN b (P ∘L S ∘L Q)).toReal ≤
        Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) * (∑' i, ‖B (b i)‖ ^ 2)) := by
      simpa only [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hABle
    exact hreal.trans hfinal
  · have hreal : (traceNormENN b (Q ∘L S ∘L P)).toReal ≤
        Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) * (∑' i, ‖B (b i)‖ ^ 2)) := by
      simpa only [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hBALe
    exact hreal.trans hfinal

end LiebLiniger.FixedPeriod.TraceCompression
end
