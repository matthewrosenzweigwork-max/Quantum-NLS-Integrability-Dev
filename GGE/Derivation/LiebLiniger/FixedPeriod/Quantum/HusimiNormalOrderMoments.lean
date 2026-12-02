import LiebLiniger.FixedPeriod.Quantum.WickAntiNormalFixedNExpansion
import LiebLiniger.FixedPeriod.Quantum.UnbalancedHusimiMonomials

/-! Actual finite-mode word monomial Husimi moments equal SAME original-psi
Wick expectations plus explicit positive-epsilon lower-degree corrections.
Balanced words use the actual anti-normal identity; unbalanced words use genuine
angular/count selection and actual Fock sector orthogonality. SOURCE ONLY. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace BigOperators Topology
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Actual Q2-014 monomial moment expansion, all independent input/output
word lengths, repeated modes, vacuum and unavailable source sectors included.
The leading normally ordered kernel has coefficient EXACTLY one. -/
theorem fixedNStateHusimiMeasure_word_normalOrderExpansion {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (p q : ℕ) (g : Fin p → Fin d) (h : Fin q → Fin d)
    (N : ℕ) (ψ : SymmetricSector μ N) :
    Integrable (husimiCoordinateMonomial (occupationWordCount g) (occupationWordCount h))
        (fixedNStateHusimiMeasure μ e he ε N ψ) ∧
      (∫ z : Fin d → ℂ,
        husimiCoordinateMonomial (occupationWordCount g) (occupationWordCount h) z
        ∂fixedNStateHusimiMeasure μ e he ε N ψ) =
      fixedNSectorWickExpectation μ ε
        (InnerProductSpace.rankOne ℂ
          (symmetricTensorContinuousMultilinear μ q (fun i => e (h i)))
          (symmetricTensorContinuousMultilinear μ p (fun i => e (g i)))) N ψ +
      ∑ k ∈ Finset.range (min p q), (ε : ℂ) ^ (k + 1) *
        fixedNSectorWickExpectation μ ε
          (husimiNormalOrderKernel μ p q (k + 1) (fun i => e (g i)) (fun i => e (h i))) N ψ := by
  by_cases hpq : p = q
  · subst q
    have hm := fixedNStateHusimiMeasure_balanced_antiNormal_moment μ ε hε e he N ψ g h
    have ho := sourceFixedN_words_normalOrder_expansion μ ε hε p p
      (fun i => e (g i)) (fun i => e (h i)) N ψ
    rw [sourceFixedNFiniteParticleExpectation_balanced_words] at ho
    exact ⟨hm.1, hm.2.trans ho⟩
  · have ht : (∑ j, occupationWordCount g j) ≠ ∑ j, occupationWordCount h j := by
      simpa only [occupationWordCount_sum] using hpq
    have hz := fixedNStateHusimiMeasure_monomial_zero_of_total_ne μ e he ε hε N ψ
      (occupationWordCount g) (occupationWordCount h) ht
    refine ⟨hz.1, ?_⟩
    rw [hz.2, fixedNSectorWickExpectation_eq_zero_of_ne μ ε _ N ψ hpq, zero_add]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hne : p - (k + 1) ≠ q - (k + 1) := by
      have hlt := Finset.mem_range.mp hk
      omega
    rw [fixedNSectorWickExpectation_eq_zero_of_ne μ ε _ N ψ hne, mul_zero]

/-- Direct actual Q2-016 consumer: the Husimi-Wick difference of ANY fixed
physical word monomial vanishes along the original fixed-N states. Its finite
CCR corrections, genuine kernels and eventual scaled-number bound are earned
or explicit source inputs; no moment convergence identity is assumed. -/
theorem fixedNStateHusimi_word_minus_Wick_tendsto {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (p q : ℕ) (g : Fin p → Fin d) (h : Fin q → Fin d)
    (ε : ℕ → ℝ) (N : ℕ → ℕ) (ψ : ∀ ℓ, SymmetricSector μ (N ℓ))
    (hε : ∀ ℓ, 0 < ε ℓ) (hεzero : Tendsto ε atTop (𝓝 0))
    (hψ : ∀ ℓ, ‖ψ ℓ‖ = 1)
    (hscaled : ∃ M : ℝ, ∀ᶠ ℓ in atTop, ε ℓ * (N ℓ : ℝ) ≤ M) :
    Tendsto (fun ℓ =>
      (∫ z : Fin d → ℂ,
        husimiCoordinateMonomial (occupationWordCount g) (occupationWordCount h) z
        ∂fixedNStateHusimiMeasure μ e he (ε ℓ) (N ℓ) (ψ ℓ)) -
      fixedNSectorWickExpectation μ (ε ℓ)
        (InnerProductSpace.rankOne ℂ
          (symmetricTensorContinuousMultilinear μ q (fun i => e (h i)))
          (symmetricTensorContinuousMultilinear μ p (fun i => e (g i)))) (N ℓ) (ψ ℓ))
      atTop (𝓝 0) := by
  have hterm (k : ℕ) : Tendsto (fun ℓ => (ε ℓ : ℂ) ^ (k + 1) *
      fixedNSectorWickExpectation μ (ε ℓ)
        (husimiNormalOrderKernel μ p q (k + 1) (fun i => e (g i)) (fun i => e (h i)))
        (N ℓ) (ψ ℓ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_pow] using
      fixedNSectorWickExpectation_positive_power_tendsto μ
        (husimiNormalOrderKernel μ p q (k + 1) (fun i => e (g i)) (fun i => e (h i)))
        ε N ψ hε hεzero hψ hscaled (k + 1) (by omega)
  have hsum := tendsto_finsetSum (Finset.range (min p q)) (fun k _ => hterm k)
  have heq (ℓ : ℕ) :
      (∫ z : Fin d → ℂ,
        husimiCoordinateMonomial (occupationWordCount g) (occupationWordCount h) z
        ∂fixedNStateHusimiMeasure μ e he (ε ℓ) (N ℓ) (ψ ℓ)) -
      fixedNSectorWickExpectation μ (ε ℓ)
        (InnerProductSpace.rankOne ℂ
          (symmetricTensorContinuousMultilinear μ q (fun i => e (h i)))
          (symmetricTensorContinuousMultilinear μ p (fun i => e (g i)))) (N ℓ) (ψ ℓ) =
      ∑ k ∈ Finset.range (min p q), (ε ℓ : ℂ) ^ (k + 1) *
        fixedNSectorWickExpectation μ (ε ℓ)
          (husimiNormalOrderKernel μ p q (k + 1) (fun i => e (g i)) (fun i => e (h i)))
          (N ℓ) (ψ ℓ) := by
    rw [(fixedNStateHusimiMeasure_word_normalOrderExpansion μ (ε ℓ) (hε ℓ)
      e he p q g h (N ℓ) (ψ ℓ)).2]
    ring
  apply (tendsto_congr' (Filter.Eventually.of_forall heq)).mpr
  simpa only [Finset.sum_const_zero] using hsum

end LiebLiniger.FixedPeriod.Quantum
