import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_010

/-! Actual diagonal trace of a product of two Hilbert--Schmidt maps.
Polarization of the already proved Gram trace establishes cyclicity without
assuming an unproved nuclear-norm or trace-pair identification. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace Topology BigOperators ENNReal ComplexConjugate
namespace LiebLiniger.FixedPeriod.TraceCompression
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem traceProduct_columns_add (b : HilbertBasis ι ℂ H) (A B : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2))
    (hB : Summable (fun i => ‖B (b i)‖ ^ 2)) :
    Summable (fun i => ‖(A + B) (b i)‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    ((hA.mul_left 2).add (hB.mul_left 2))
  · intro i
    have hn := norm_add_le (A (b i)) (B (b i))
    have h0 := norm_nonneg (A (b i) + B (b i))
    have h1 := norm_nonneg (A (b i))
    have h2 := norm_nonneg (B (b i))
    have hd := sq_nonneg (‖A (b i)‖ - ‖B (b i)‖)
    change ‖A (b i) + B (b i)‖ ^ 2 ≤ _
    nlinarith

omit [CompleteSpace H] in
theorem traceProduct_columns_smul (b : HilbertBasis ι ℂ H) (z : ℂ) (A : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2)) :
    Summable (fun i => ‖(z • A) (b i)‖ ^ 2) := by
  simpa only [smul_apply, norm_smul, mul_pow] using
    hA.mul_left (‖z‖ ^ 2)

omit [CompleteSpace H] in
theorem traceProduct_columns_sub (b : HilbertBasis ι ℂ H) (A B : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2))
    (hB : Summable (fun i => ‖B (b i)‖ ^ 2)) :
    Summable (fun i => ‖(A - B) (b i)‖ ^ 2) := by
  have hneg : Summable (fun i => ‖(-B) (b i)‖ ^ 2) := by
    simpa only [neg_apply, norm_neg] using hB
  simpa only [sub_eq_add_neg] using traceProduct_columns_add b A (-B) hA hneg

omit [CompleteSpace H] in
theorem traceProduct_inner_polarization (x y : H) :
    inner ℂ y x =
      (((‖x + y‖ ^ 2 : ℝ) : ℂ) - ((‖x - y‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖x + Complex.I • y‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖x - Complex.I • y‖ ^ 2 : ℝ) : ℂ)) / 4 := by
  convert inner_map_polarization (LinearMap.id : H →ₗ[ℂ] H) x y using 1
  simp only [LinearMap.id_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

omit [CompleteSpace H] in
theorem traceProduct_inner_polarization' (x y : H) :
    inner ℂ x y =
      (((‖x + y‖ ^ 2 : ℝ) : ℂ) - ((‖x - y‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖x + Complex.I • y‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖x - Complex.I • y‖ ^ 2 : ℝ) : ℂ)) / 4 := by
  convert inner_map_polarization' (LinearMap.id : H →ₗ[ℂ] H) x y using 1
  simp only [LinearMap.id_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem diagonalTrace_comp_adjoint (b : HilbertBasis ι ℂ H) (A B : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2))
    (hB : Summable (fun i => ‖B (b i)‖ ^ 2)) :
    Summable (fun i => ‖inner ℂ (b i) ((A ∘L B.adjoint) (b i))‖) ∧
      diagonalTrace b (A ∘L B.adjoint) = ∑' i, inner ℂ (B (b i)) (A (b i)) := by
  let C := A + B
  let D := A - B
  let E := A + Complex.I • B
  let F := A - Complex.I • B
  have hC := traceProduct_columns_add b A B hA hB
  have hD := traceProduct_columns_sub b A B hA hB
  have hE := traceProduct_columns_add b A (Complex.I • B) hA (traceProduct_columns_smul b _ B hB)
  have hF := traceProduct_columns_sub b A (Complex.I • B) hA (traceProduct_columns_smul b _ B hB)
  have has_columns (T : H →L[ℂ] H) (hT : Summable (fun i => ‖T (b i)‖ ^ 2)) :
      HasSum (fun i => ((‖T (b i)‖ ^ 2 : ℝ) : ℂ))
        ((∑' i, ‖T (b i)‖ ^ 2 : ℝ) : ℂ) := hT.hasSum.mapL Complex.ofRealCLM
  have has_adjoint (T : H →L[ℂ] H) (hT : Summable (fun i => ‖T (b i)‖ ^ 2)) :
      HasSum (fun i => ((‖T.adjoint (b i)‖ ^ 2 : ℝ) : ℂ))
        ((∑' i, ‖T (b i)‖ ^ 2 : ℝ) : ℂ) := by
    obtain ⟨ht, he⟩ := adjoint_column_sum b T hT
    rw [← he]
    exact ht.hasSum.mapL Complex.ofRealCLM
  let z : ℂ := (((∑' i, ‖C (b i)‖ ^ 2 : ℝ) : ℂ) -
    ((∑' i, ‖D (b i)‖ ^ 2 : ℝ) : ℂ) +
    Complex.I * (((∑' i, ‖E (b i)‖ ^ 2 : ℝ) : ℂ) -
      ((∑' i, ‖F (b i)‖ ^ 2 : ℝ) : ℂ))) / 4
  have hs_column : HasSum (fun i => inner ℂ (B (b i)) (A (b i))) z := by
    have hs := (((has_columns C hC).sub (has_columns D hD)).add
      (((has_columns E hE).sub (has_columns F hF)).mul_left Complex.I)).div_const 4
    convert hs using 1
    funext i
    rw [traceProduct_inner_polarization]
    simp only [C, D, E, F, add_apply, sub_apply, smul_apply]
    ring
  have hs_adjoint : HasSum
      (fun i => inner ℂ (A.adjoint (b i)) (B.adjoint (b i))) z := by
    have hs := (((has_adjoint C hC).sub (has_adjoint D hD)).add
      (((has_adjoint E hE).sub (has_adjoint F hF)).mul_left Complex.I)).div_const 4
    convert hs using 1
    funext i
    rw [traceProduct_inner_polarization']
    simp only [C, D, E, F, map_add, map_sub, map_smulₛₗ,
      add_apply, sub_apply, smul_apply,
      Complex.conj_I, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  have hdiag : HasSum (fun i => inner ℂ (b i) ((A ∘L B.adjoint) (b i))) z := by
    simpa only [ContinuousLinearMap.comp_apply, ← A.adjoint_inner_left] using hs_adjoint
  exact ⟨hdiag.summable.norm, hdiag.tsum_eq.trans hs_column.tsum_eq.symm⟩


/-- The required cyclic bridge for the actual source product trace. It is
proved for every orthogonal projection, without a finite-rank assumption. -/
theorem positive_traceClass_complementary_product_trace
    (b : HilbertBasis ι ℂ H) (S P : H →L[ℂ] H)
    (hS : S.IsPositive) (htrace : IsTraceClass b S) (hP : IsStarProjection P) :
    let Q := 1 - P
    Summable (fun i => ‖inner ℂ (b i) ((Q ∘L S) (b i))‖) ∧
      diagonalTrace b (Q ∘L S) = diagonalTrace b (Q ∘L S ∘L Q) ∧
      (diagonalTrace b (Q ∘L S)).im = 0 ∧
      0 ≤ (diagonalTrace b (Q ∘L S)).re := by
  let Q : H →L[ℂ] H := 1 - P
  let R : H →L[ℂ] H := CFC.sqrt S
  let B : H →L[ℂ] H := Q ∘L R
  have hQ : IsStarProjection Q := hP.one_sub
  have hQa : Q.adjoint = Q := hQ.isSelfAdjoint.adjoint_eq
  have hQsq : Q ∘L Q = Q := hQ.isIdempotentElem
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
  have hQnorm (x : H) : ‖Q x‖ ≤ ‖x‖ :=
    (Q.le_opNorm x).trans (by nlinarith [IsStarProjection.norm_le Q hQ, norm_nonneg x])
  have hBs : Summable (fun i => ‖B (b i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (hQnorm (R (b i))) 2) hRs
  have hBB : B ∘L B.adjoint = Q ∘L S ∘L Q := by
    simp only [B, ContinuousLinearMap.adjoint_comp, hRa, hQa]
    rw [ContinuousLinearMap.comp_assoc Q R,
      ← ContinuousLinearMap.comp_assoc R R Q, hsquare]
  have hBR : B ∘L R.adjoint = Q ∘L S := by
    simp only [B, hRa]
    rw [ContinuousLinearMap.comp_assoc, hsquare]
  obtain ⟨hQSsum, hQStrace⟩ := diagonalTrace_comp_adjoint b B R hBs hRs
  rw [hBR] at hQSsum hQStrace
  have hterm (i : ι) : inner ℂ (R (b i)) (B (b i)) =
      ((‖B (b i)‖ ^ 2 : ℝ) : ℂ) := by
    have he : Q (Q (R (b i))) = Q (R (b i)) :=
      congrArg (fun T : H →L[ℂ] H => T (R (b i))) hQsq
    change inner ℂ (R (b i)) (Q (R (b i))) = _
    calc
      _ = inner ℂ (R (b i)) (Q (Q (R (b i)))) := by rw [he]
      _ = inner ℂ (Q.adjoint (R (b i))) (Q (R (b i))) :=
        (Q.adjoint_inner_left (Q (R (b i))) (R (b i))).symm
      _ = _ := by
        rw [hQa, inner_self_eq_norm_sq_to_K]
        norm_cast
  have hδtrace : diagonalTrace b (Q ∘L S) =
      ((∑' i, ‖B (b i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hQStrace]
    simp_rw [hterm]
    exact (hBs.hasSum.mapL Complex.ofRealCLM).tsum_eq
  obtain ⟨_, _, hBtrace, _⟩ := gram_trace_eq_column_sum b B hBs
  rw [hBB] at hBtrace
  refine ⟨hQSsum, hδtrace.trans hBtrace.symm, ?_, ?_⟩
  · rw [hδtrace, Complex.ofReal_im]
  · rw [hδtrace, Complex.ofReal_re]
    exact tsum_nonneg (fun _ => sq_nonneg _)

end LiebLiniger.FixedPeriod.TraceCompression
end

