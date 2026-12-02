import LiebLiniger.FixedPeriod.Quantum.Q4001FirstPoissonWick
import LiebLiniger.FixedPeriod.Quantum.Q4001FirstContractionReal

/-! Q4-001 literal first-order Poisson kernel characterization, SOURCE ONLY.
All-degree source contraction pairing is proved below from the actual real
Riesz/Wirtinger provider, with its unavailable zero branches. No real-bracket
identity, gradient pairing, or target theorem is a caller premise. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

local instance q4001CharacterizationFiniteParticleAddCommGroup :
    AddCommGroup (SourceFiniteParticleSpace μ) := by
  unfold SourceFiniteParticleSpace DirectSum
  infer_instance

/-- The literal guarded source kernel equals the true one-particle first
derivative pairing for all grades, including both unavailable zero branches. -/
theorem q4001_first_source_contraction_all {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s)
    (u : Lp ℂ 2 μ) :
    wickKernelPolynomial μ (sourceDerivativeContractionKernel μ A B 1) u =
      inner ℂ (q4001InputGradient μ A u) (q4001OutputGradient μ B u) := by
  by_cases hj : 1 ≤ min p s
  · obtain ⟨a, b, hp, hs⟩ := (contractionDegrees_coverage p s 1).mp hj
    subst p
    subst s
    exact q4001_first_source_contraction_gradient_pairing μ A B u
  · rw [sourceDerivativeContractionKernel_unavailable μ A B 1 hj]
    have hz : p = 0 ∨ s = 0 := by omega
    rcases hz with hp | hs
    · subst p
      rw [q4001_input_gradient_zero]
      simp only [wickKernelPolynomial, ContinuousLinearMap.zero_apply,
        inner_zero_left, inner_zero_right]
    · subst s
      rw [q4001_output_gradient_zero]
      simp only [wickKernelPolynomial, ContinuousLinearMap.zero_apply,
        inner_zero_left, inner_zero_right]

/-- First source Wick contraction difference is the canonical physical real
Poisson bracket, preserving [A,B] order and the exact 1/i convention. -/
theorem q4001_first_source_contraction_eq_real_poisson {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s)
    (u : Lp ℂ 2 μ) :
    (wickKernelPolynomial μ (sourceDerivativeContractionKernel μ A B 1) u -
      wickKernelPolynomial μ (sourceDerivativeContractionKernel μ B A 1) u) / Complex.I =
      q4001CanonicalRealPoisson μ (wickKernelPolynomial μ A)
        (wickKernelPolynomial μ B) u := by
  rw [q4001_real_poisson_eq_wirtinger_pairings,
    q4001_first_source_contraction_all μ A B u,
    q4001_first_source_contraction_all μ B A u]


private theorem q4001_first_cast_polynomial {a b c d : ℕ}
    (hin : a = b) (hout : c = d)
    (T : SymmetricSector μ b →L[ℂ] SymmetricSector μ c) (u : Lp ℂ 2 μ) :
    wickKernelPolynomial μ
      ((symmetricSectorCast μ hout).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        (symmetricSectorCast μ hin).toLinearIsometry.toContinuousLinearMap) u =
      wickKernelPolynomial μ T u := by
  subst b
  subst d
  rfl

private theorem q4001_first_polynomial_smul_sub {a b : ℕ}
    (c : ℂ) (A B : SymmetricSector μ a →L[ℂ] SymmetricSector μ b)
    (u : Lp ℂ 2 μ) :
    wickKernelPolynomial μ (c • (A - B)) u =
      c * (wickKernelPolynomial μ A u - wickKernelPolynomial μ B u) := by
  simp only [wickKernelPolynomial, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply]
  change inner ℂ (pureSymmetricTensor μ b u : ProductL2 μ (Fin b))
    (c • ((A (pureSymmetricTensor μ a u) : ProductL2 μ (Fin b)) -
      (B (pureSymmetricTensor μ a u) : ProductL2 μ (Fin b)))) =
    c * (inner ℂ (pureSymmetricTensor μ b u : ProductL2 μ (Fin b))
        (A (pureSymmetricTensor μ a u) : ProductL2 μ (Fin b)) -
      inner ℂ (pureSymmetricTensor μ b u : ProductL2 μ (Fin b))
        (B (pureSymmetricTensor μ a u) : ProductL2 μ (Fin b)))
  rw [inner_smul_right, inner_sub_right]

/-- Exact characterization of the literal same-grade kernel by the independently
constructed canonical real Poisson bracket, with the source 1/i and A,B order. -/
theorem q4001FirstPoissonKernel_realPoisson {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s)
    (u : Lp ℂ 2 μ) :
    wickKernelPolynomial μ (q4001FirstPoissonKernel μ A B) u =
      q4001CanonicalRealPoisson μ (wickKernelPolynomial μ A)
        (wickKernelPolynomial μ B) u := by
  calc
    wickKernelPolynomial μ (q4001FirstPoissonKernel μ A B) u =
        (wickKernelPolynomial μ (sourceDerivativeContractionKernel μ A B 1) u -
          wickKernelPolynomial μ (sourceDerivativeContractionKernel μ B A 1) u) / Complex.I := by
      rw [q4001FirstPoissonKernel, q4001_first_polynomial_smul_sub,
        q4001_first_cast_polynomial]
      ring
    _ = _ := q4001_first_source_contraction_eq_real_poisson μ A B u

/-- Q4-001 bounded polynomial-kernel contract on the actual finite-particle
operator, retaining literal first kernel and independently realized real bracket. -/
theorem q4001_zeroth_first_wick_and_realPoisson (epsilon : ℝ) (hepsilon : 0 < epsilon)
    {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) :
    (sourceFiniteParticleWick μ epsilon (sourceDerivativeContractionKernel μ A B 0) -
      sourceFiniteParticleWick μ epsilon (sourceDerivativeContractionKernel μ B A 0) = 0) ∧
    (((Complex.I * (epsilon : ℂ))⁻¹) •
      ((epsilon : ℂ) • sourceFiniteParticleWick μ epsilon
          (sourceDerivativeContractionKernel μ A B 1) -
        (epsilon : ℂ) • sourceFiniteParticleWick μ epsilon
          (sourceDerivativeContractionKernel μ B A 1)) =
      sourceFiniteParticleWick μ epsilon (q4001FirstPoissonKernel μ A B)) ∧
    (∀ u : Lp ℂ 2 μ, wickKernelPolynomial μ (q4001FirstPoissonKernel μ A B) u =
      q4001CanonicalRealPoisson μ (wickKernelPolynomial μ A)
        (wickKernelPolynomial μ B) u) := by
  obtain ⟨hzero, hfirst⟩ := q4001_zeroth_and_first_contraction_wick μ epsilon hepsilon A B
  exact ⟨hzero, hfirst, fun u => q4001FirstPoissonKernel_realPoisson μ A B u⟩

end LiebLiniger.FixedPeriod.Quantum
end
