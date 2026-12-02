import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_012Extension

/-! The ambient trace norm of a zero extension is exactly the trace norm
on the original subspace. The proof uses Parseval for the actual positive
square root, so neither the ambient carrier nor the operator is replaced. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace LiebLiniger.FixedPeriod.TraceCompression

variable {H E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem traceNormENN_extendBy {ι κ : Type*}
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ E)
    (J : E →L[ℂ] H)
    (hJ : J.adjoint ∘L J = ContinuousLinearMap.id ℂ E)
    (A : E →L[ℂ] E) :
    traceNormENN b (extendBy J A) = traceNormENN c A := by
  let S : E →L[ℂ] E := CFC.sqrt (CFC.abs A)
  have hp : (CFC.abs A).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg A)
  have hs : S.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
  have hjnorm : ∀ x : E, ‖J x‖ = ‖x‖ :=
    J.norm_map_iff_adjoint_comp_self.mpr hJ
  unfold traceNormENN
  simp only [extendBy_abs J hJ]
  calc
    (∑' i, ENNReal.ofReal (inner ℂ (b i)
        (extendBy J (CFC.abs A) (b i))).re) =
        ∑' i, ENNReal.ofReal (‖S (J.adjoint (b i))‖ ^ 2) := by
      apply tsum_congr
      intro i
      simp only [extendBy, ContinuousLinearMap.comp_apply]
      rw [← J.adjoint_inner_left,
        Quantum.positiveOperator_sqrt_norm_sq (CFC.abs A) hp]
    _ = ∑' k, ENNReal.ofReal (‖J (S (c k))‖ ^ 2) := by
      have h := NlsGge.Pilot.complex_ennreal_basis_energy_eq_adjoint_basis
        (S ∘L J.adjoint) b c
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, hs.isSelfAdjoint.adjoint_eq] using h
    _ = ∑' k, ENNReal.ofReal (‖S (c k)‖ ^ 2) := by
      simp only [hjnorm]
    _ = ∑' k, ENNReal.ofReal (inner ℂ (c k) (CFC.abs A (c k))).re := by
      apply tsum_congr
      intro k
      rw [Quantum.positiveOperator_sqrt_norm_sq (CFC.abs A) hp]

theorem traceNormENN_finite [FiniteDimensional ℂ E] {κ : Type*} [Fintype κ]
    (c : OrthonormalBasis κ ℂ E) (A : E →L[ℂ] E) :
    traceNormENN c.toHilbertBasis A = ENNReal.ofReal (finiteTraceNorm A) := by
  classical
  have hp : (CFC.abs A).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg A)
  have hn : 0 ≤ ∑ k, (inner ℂ (c k) (CFC.abs A (c k))).re :=
    Finset.sum_nonneg fun k _ => hp.re_inner_nonneg_right (c k)
  have ht : (CFC.abs A).toLinearMap.trace ℂ E =
      ((∑ k, (inner ℂ (c k) (CFC.abs A (c k))).re : ℝ) : ℂ) := by
    rw [LinearMap.trace_eq_sum_inner _ c, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact (hp.1.coe_re_inner_self_apply (c k)).symm
  unfold traceNormENN finiteTraceNorm
  rw [tsum_fintype, ht, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  simp only [OrthonormalBasis.coe_toHilbertBasis]
  exact (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
    (f := fun k : κ => (inner ℂ (c k) (CFC.abs A (c k))).re)
    (fun k _ => hp.re_inner_nonneg_right (c k))).symm

theorem traceNormENN_extendBy_finite [FiniteDimensional ℂ E] {ι : Type*}
    (b : HilbertBasis ι ℂ H) (J : E →L[ℂ] H)
    (hJ : J.adjoint ∘L J = ContinuousLinearMap.id ℂ E) (A : E →L[ℂ] E) :
    traceNormENN b (extendBy J A) = ENNReal.ofReal (finiteTraceNorm A) := by
  rw [traceNormENN_extendBy b (stdOrthonormalBasis ℂ E).toHilbertBasis J hJ,
    traceNormENN_finite]

variable (K : Submodule ℂ H) [FiniteDimensional ℂ K]

theorem traceNormENN_extendOperator {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A : K →L[ℂ] K) :
    traceNormENN b (extendOperator K A) = ENNReal.ofReal (finiteTraceNorm A) := by
  exact traceNormENN_extendBy_finite b K.subtypeL (subtype_adjoint_comp K) A

end LiebLiniger.FixedPeriod.TraceCompression
end
