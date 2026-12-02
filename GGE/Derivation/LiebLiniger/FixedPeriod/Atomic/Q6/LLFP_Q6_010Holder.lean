import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_010Polar
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The Schatten Holder inequality for the literal CFC absolute-value trace,
proved from a polar contraction and finite-sum Cauchy--Schwarz. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace Topology BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.TraceCompression
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem finite_adjoint_energy_le (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2)) (s : Finset ι) :
    ∑ i ∈ s, ‖A.adjoint (b i)‖ ^ 2 ≤ ∑' i, ‖A (b i)‖ ^ 2 := by
  have he : (∑' i, ENNReal.ofReal (‖A.adjoint (b i)‖ ^ 2)) =
      ENNReal.ofReal (∑' i, ‖A (b i)‖ ^ 2) := by
    rw [← NlsGge.Pilot.complex_ennreal_basis_energy_eq_adjoint_basis A b b]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hA).symm
  have hle : ENNReal.ofReal (∑ i ∈ s, ‖A.adjoint (b i)‖ ^ 2) ≤
      ENNReal.ofReal (∑' i, ‖A (b i)‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _), ← he]
    exact ENNReal.sum_le_tsum s
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (fun _ => sq_nonneg _))).mp hle

/-- The literal extended trace of |A B†| is bounded by the product of the
two Hilbert--Schmidt norms. Actual square summability is proved before any
real infinite sum or conversion of the extended trace is used. -/
theorem traceNormENN_comp_adjoint_le (b : HilbertBasis ι ℂ H)
    (A B : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖ ^ 2))
    (hB : Summable (fun i => ‖B (b i)‖ ^ 2)) :
    traceNormENN b (A ∘L B.adjoint) ≤
      ENNReal.ofReal (Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) *
        (∑' i, ‖B (b i)‖ ^ 2))) := by
  obtain ⟨U, hU, hpolar⟩ := exists_contraction_comp_eq_abs (A ∘L B.adjoint)
  have hUA : Summable (fun i => ‖(U ∘L A) (b i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (hU (A (b i))) 2) hA
  have hUAsum : (∑' i, ‖(U ∘L A) (b i)‖ ^ 2) ≤ ∑' i, ‖A (b i)‖ ^ 2 :=
    hUA.tsum_le_tsum (fun i =>
      pow_le_pow_left₀ (norm_nonneg _) (hU (A (b i))) 2) hA
  have hp : (CFC.abs (A ∘L B.adjoint)).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg _)
  unfold traceNormENN
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  have hnonneg (i : ι) :
      0 ≤ (inner ℂ (b i) (CFC.abs (A ∘L B.adjoint) (b i))).re :=
    hp.re_inner_nonneg_right (b i)
  rw [← ENNReal.ofReal_sum_of_nonneg
    (f := fun i => (inner ℂ (b i) (CFC.abs (A ∘L B.adjoint) (b i))).re)
    (s := s) (fun i _ => hnonneg i)]
  apply ENNReal.ofReal_le_ofReal
  let a : ι → ℝ := fun i => ‖(U ∘L A).adjoint (b i)‖
  let c : ι → ℝ := fun i => ‖B.adjoint (b i)‖
  have hdiag (i : ι) :
      (inner ℂ (b i) (CFC.abs (A ∘L B.adjoint) (b i))).re ≤ a i * c i := by
    rw [← hpolar]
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

end LiebLiniger.FixedPeriod.TraceCompression
end
