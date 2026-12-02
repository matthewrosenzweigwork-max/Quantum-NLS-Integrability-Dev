import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_010Whole

/-! The actual absolute-value trace bound for the three compression blocks.
The finite diagonal sums are estimated before any extended trace is converted
to a real number. This proves the triangle step for exactly these blocks. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace Topology BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.TraceCompression
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem finite_contraction_comp_adjoint_re_le (b : HilbertBasis ι ℂ H)
    (U A B : H →L[ℂ] H) (hU : ∀ x, ‖U x‖ ≤ ‖x‖)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2))
    (hB : Summable (fun i => ‖B (b i)‖ ^ 2)) (s : Finset ι) :
    (∑ i ∈ s, (inner ℂ (b i) ((U ∘L A ∘L B.adjoint) (b i))).re) ≤
      Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) * (∑' i, ‖B (b i)‖ ^ 2)) := by
  have hUA : Summable (fun i => ‖(U ∘L A) (b i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (hU (A (b i))) 2) hA
  have hUAsum : (∑' i, ‖(U ∘L A) (b i)‖ ^ 2) ≤ ∑' i, ‖A (b i)‖ ^ 2 :=
    hUA.tsum_le_tsum (fun i =>
      pow_le_pow_left₀ (norm_nonneg _) (hU (A (b i))) 2) hA
  let a : ι → ℝ := fun i => ‖(U ∘L A).adjoint (b i)‖
  let c : ι → ℝ := fun i => ‖B.adjoint (b i)‖
  have hdiag (i : ι) :
      (inner ℂ (b i) ((U ∘L A ∘L B.adjoint) (b i))).re ≤ a i * c i := by
    change (inner ℂ (b i) ((U ∘L A) (B.adjoint (b i)))).re ≤ _
    rw [← (U ∘L A).adjoint_inner_left]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsum : (∑ i ∈ s, a i * c i) ^ 2 ≤
      (∑' i, ‖A (b i)‖ ^ 2) * (∑' i, ‖B (b i)‖ ^ 2) := by
    exact (Finset.sum_mul_sq_le_sq_mul_sq s a c).trans
      (mul_le_mul ((finite_adjoint_energy_le b (U ∘L A) hUA s).trans hUAsum)
        (finite_adjoint_energy_le b B hB s)
        (Finset.sum_nonneg (fun i _ => sq_nonneg _))
        (tsum_nonneg (fun i => sq_nonneg _)))
  have hr : (Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) *
      (∑' i, ‖B (b i)‖ ^ 2))) ^ 2 =
      (∑' i, ‖A (b i)‖ ^ 2) * (∑' i, ‖B (b i)‖ ^ 2) :=
    Real.sq_sqrt (mul_nonneg
      (tsum_nonneg (fun i => sq_nonneg ‖A (b i)‖))
      (tsum_nonneg (fun i => sq_nonneg ‖B (b i)‖)))
  have hroot := Real.sqrt_nonneg ((∑' i, ‖A (b i)‖ ^ 2) *
    (∑' i, ‖B (b i)‖ ^ 2))
  calc
    _ ≤ ∑ i ∈ s, a i * c i := Finset.sum_le_sum (fun i _ => hdiag i)
    _ ≤ _ := by nlinarith

theorem traceNormENN_crossBlock_sum_le (b : HilbertBasis ι ℂ H)
    (A B : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2))
    (hB : Summable (fun i => ‖B (b i)‖ ^ 2)) :
    traceNormENN b ((A ∘L B.adjoint) + (B ∘L A.adjoint) + (B ∘L B.adjoint)) ≤
      ENNReal.ofReal ((∑' i, ‖B (b i)‖ ^ 2) +
        2 * Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) * (∑' i, ‖B (b i)‖ ^ 2))) := by
  let Z := (A ∘L B.adjoint) + (B ∘L A.adjoint) + (B ∘L B.adjoint)
  obtain ⟨U, hU, hpolar⟩ := exists_contraction_comp_eq_abs Z
  have hp : (CFC.abs Z).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg _)
  change traceNormENN b Z ≤ _
  unfold traceNormENN
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  have hnonneg (i : ι) : 0 ≤ (inner ℂ (b i) (CFC.abs Z (b i))).re :=
    hp.re_inner_nonneg_right (b i)
  rw [← ENNReal.ofReal_sum_of_nonneg
    (f := fun i => (inner ℂ (b i) (CFC.abs Z (b i))).re)
    (s := s) (fun i _ => hnonneg i)]
  apply ENNReal.ofReal_le_ofReal
  have hdecomp (i : ι) : (inner ℂ (b i) (CFC.abs Z (b i))).re =
      (inner ℂ (b i) ((U ∘L A ∘L B.adjoint) (b i))).re +
      (inner ℂ (b i) ((U ∘L B ∘L A.adjoint) (b i))).re +
      (inner ℂ (b i) ((U ∘L B ∘L B.adjoint) (b i))).re := by
    rw [← hpolar]
    simp only [Z, ContinuousLinearMap.comp_apply, add_apply,
      map_add, inner_add_right, Complex.add_re]
  simp_rw [hdecomp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hab := finite_contraction_comp_adjoint_re_le b U A B hU hA hB s
  have hba := finite_contraction_comp_adjoint_re_le b U B A hU hB hA s
  have hbb := finite_contraction_comp_adjoint_re_le b U B B hU hB hB s
  have hb0 : 0 ≤ ∑' i, ‖B (b i)‖ ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  rw [mul_comm (∑' i, ‖B (b i)‖ ^ 2) (∑' i, ‖A (b i)‖ ^ 2)] at hba
  rw [← pow_two, Real.sqrt_sq hb0] at hbb
  linarith

end LiebLiniger.FixedPeriod.TraceCompression
end
