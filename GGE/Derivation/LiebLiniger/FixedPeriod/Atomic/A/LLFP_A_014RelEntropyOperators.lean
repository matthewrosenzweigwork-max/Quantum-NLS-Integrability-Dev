import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_012Trace
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_014RelEntropySeries

/-! Actual Hilbert-space objects supporting A014. No eigenbasis existence or
basis independence of the Lindblad series is assumed by a density definition.
The basis-free positive expectation below is Tr(sqrt(rho) A† A sqrt(rho)). -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal BigOperators InnerProductSpace
namespace LLFP_A_014RelEntropy
open NlsGge.Pilot LiebLiniger.FixedPeriod
variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive trace-one bounded operator. The positive trace is the intrinsic
Hilbert–Schmidt energy of its positive square root. -/
def IsDensity (rho : H →L[ℂ] H) : Prop :=
  rho.IsPositive ∧ complexHilbertSchmidtEnergy (CFC.sqrt rho) = 1

/-- Faithfulness means exactly trivial kernel, with no lower spectral bound. -/
def Faithful (sigma : H →L[ℂ] H) : Prop := Function.Injective sigma

/-- Basis-free positive quadratic expectation. A is a bounded square-root
observable; the extended trace remains meaningful without a finiteness premise. -/
def quadraticExpectation (rho A : H →L[ℂ] H) : ℝ≥0∞ :=
  complexHilbertSchmidtEnergy (A ∘L CFC.sqrt rho)

 theorem density_diagonal_sum (rho : H →L[ℂ] H) (h : IsDensity rho)
    (b : HilbertBasis ι ℂ H) :
    (∑' i, ENNReal.ofReal (inner ℂ (b i) (rho (b i))).re) = 1 := by
  rw [Quantum.positiveOperator_diagonal_eq_HS_sqrt b rho h.1, h.2]

 theorem density_isTraceClass (rho : H →L[ℂ] H) (h : IsDensity rho)
    (b : HilbertBasis ι ℂ H) : TraceCompression.IsTraceClass b rho := by
  unfold TraceCompression.IsTraceClass TraceCompression.traceNormENN
  rw [CFC.abs_of_nonneg rho (ContinuousLinearMap.nonneg_iff_isPositive.mpr h.1),
    density_diagonal_sum rho h b]
  norm_num

omit [CompleteSpace H] in
 theorem overlap_row (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) (i : ι) :
    (∑' j, ENNReal.ofReal (‖inner ℂ (b i) (c j)‖ ^ 2)) = 1 := by
  simp_rw [norm_inner_symm (b i)]
  rw [ennreal_tsum_complex_norm_sq_inner_of_hilbertBasis,
    b.orthonormal.norm_eq_one]
  norm_num

omit [CompleteSpace H] in
 theorem overlap_column (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) (j : κ) :
    (∑' i, ENNReal.ofReal (‖inner ℂ (b i) (c j)‖ ^ 2)) = 1 := by
  rw [ennreal_tsum_complex_norm_sq_inner_of_hilbertBasis,
    c.orthonormal.norm_eq_one]
  norm_num

/-- A bounded self-adjoint observable diagonal in b has its basis-free
quadratic expectation equal to the actual Born-weighted spectral sum. -/
 theorem quadraticExpectation_eq_spectral (rho A : H →L[ℂ] H)
    (hrho : rho.IsPositive) (hA : IsSelfAdjoint A)
    (b : HilbertBasis ι ℂ H) (a : ι → ℂ)
    (heigen : ∀ i, A (b i) = a i • b i) :
    quadraticExpectation rho A =
      ∑' i, ENNReal.ofReal (‖a i‖ ^ 2 * (inner ℂ (b i) (rho (b i))).re) := by
  have hR : (CFC.sqrt rho).adjoint = CFC.sqrt rho :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg rho)).isSelfAdjoint.adjoint_eq
  unfold quadraticExpectation
  rw [complexHilbertSchmidtEnergy_eq_basis _ b,
    complex_ennreal_basis_energy_eq_adjoint_basis _ b b]
  apply tsum_congr
  intro i
  rw [ContinuousLinearMap.adjoint_comp, hR, hA.adjoint_eq,
    ContinuousLinearMap.comp_apply, heigen, map_smul, norm_smul, mul_pow,
    Quantum.positiveOperator_sqrt_norm_sq rho hrho]

omit [CompleteSpace H] in
 theorem eigenvalue_diagonal (rho : H →L[ℂ] H)
    (b : HilbertBasis ι ℂ H) (p : ι → ℝ)
    (heigen : ∀ i, rho (b i) = (p i : ℂ) • b i) (i : ι) :
    (inner ℂ (b i) (rho (b i))).re = p i := by
  rw [heigen, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
  norm_num

 theorem density_eigenvalues (rho : H →L[ℂ] H) (h : IsDensity rho)
    (b : HilbertBasis ι ℂ H) (p : ι → ℝ)
    (heigen : ∀ i, rho (b i) = (p i : ℂ) • b i) :
    (∀ i, 0 ≤ p i) ∧ (∀ i, p i ≤ 1) ∧
      (∑' i, ENNReal.ofReal (p i)) = 1 := by
  have hn : (∑' i, ENNReal.ofReal (p i)) = 1 := by
    simpa only [eigenvalue_diagonal rho b p heigen] using density_diagonal_sum rho h b
  refine ⟨?_, ?_, hn⟩
  · intro i
    rw [← eigenvalue_diagonal rho b p heigen i]
    exact h.1.re_inner_nonneg_right _
  · intro i
    have ht : ENNReal.ofReal (p i) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one, ← hn]
      exact ENNReal.le_tsum (f := fun i => ENNReal.ofReal (p i)) i
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp ht

 theorem faithful_eigenvalues_pos (sigma : H →L[ℂ] H) (h : IsDensity sigma)
    (hf : Faithful sigma) (b : HilbertBasis ι ℂ H) (q : ι → ℝ)
    (heigen : ∀ i, sigma (b i) = (q i : ℂ) • b i) : ∀ i, 0 < q i := by
  intro i
  have hn := (density_eigenvalues sigma h b q heigen).1 i
  refine lt_of_le_of_ne hn ?_
  intro hz
  have he : sigma (b i) = sigma 0 := by rw [heigen, ← hz]; simp
  exact b.orthonormal.ne_zero i (hf he)

omit [CompleteSpace H] in
/-- Operator-derived overlap weights discharge both stochasticity premises
of the scalar extended Lindblad balance. Eigenpopulation identification is
still needed before this can be called an operator relative entropy theorem. -/
 theorem hilbertBasis_relative_add_entropy
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (p : ι → ℝ) (q : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hq : ∀ j, 0 < q j) (hq1 : ∀ j, q j ≤ 1)
    (hpn : (∑' i, ENNReal.ofReal (p i)) = 1)
    (hqn : (∑' j, ENNReal.ofReal (q j)) = 1) :
    relative p q (fun i j => ENNReal.ofReal (‖inner ℂ (b i) (c j)‖ ^ 2)) + entropy p =
      cross p q (fun i j => ENNReal.ofReal (‖inner ℂ (b i) (c j)‖ ^ 2)) :=
  relative_add_entropy p q _ hp hp1 hq hq1 hpn hqn (overlap_row b c) (overlap_column b c)

end LLFP_A_014RelEntropy
