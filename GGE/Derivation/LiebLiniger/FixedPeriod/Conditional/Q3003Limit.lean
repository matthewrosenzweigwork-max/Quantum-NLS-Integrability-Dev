import LiebLiniger.FixedPeriod.Conditional.Q3003Pairs
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_018Physical

/-! LLFP-Q3-003 support (contract-free): the Wigner limit of one pair term and of a finite family.

`Q3003WignerLimit` is exactly the conclusion of the accepted Q2-018
(`LLFPQ2018.llfpQ2018_physical`, clause for compact kernels, `p = q`): `b_A` is `ν`-integrable and
`⟨ψ_{φ l}, Wick_{ε_{φ l}}(A) ψ_{φ l}⟩ → ∫ b_A dν` for every compact kernel `A`.
Source: proof of `fld:prop:support` ("For fixed `R`, apply `fld:eq:Wickproduct` to the resulting finite
products. The term with no contraction is the classical product of the symbols. Every
positive-contraction term has a factor `ε` and a compact kernel of fixed degree, so its expectation
tends to zero by `fld:eq:Wicksector`"). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ3003

variable (L : ℝ) [Fact (0 < L)]

/-- The Wigner-limit property of a subsequence `φ` and a law `ν`: every compact number-preserving
kernel has `ν`-integrable symbol and Wick expectation along `φ` tending to `∫ b_A dν`
(the compact-kernel clause of the accepted Q2-018). -/
def WignerLimit (ε : ℕ → ℝ) (N : ℕ → ℕ)
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (φ : ℕ → ℕ)
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) : Prop :=
  ∀ (r : ℕ) (A : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) r), IsCompactOperator A →
    Integrable (wickKernelPolynomial (volume : Measure (AddCircle L)) A) ν ∧
      Tendsto (fun l => fixedNSectorWickExpectation (volume : Measure (AddCircle L))
          (ε (φ l)) A (N (φ l)) (ψ (φ l))) atTop
        (𝓝 (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) A u ∂ν))

/-- The `j = 0` contraction is the ordinary product of the symbols, and the left symbol is
conjugated by the adjoint: `b_{C_0(A^*, B)} = conj b_A · b_B`. -/
theorem wickKernelPolynomial_contraction_zero {r s : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) r)
    (B : SymmetricSector (volume : Measure (AddCircle L)) s →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    wickKernelPolynomial (volume : Measure (AddCircle L))
        (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A.adjoint B 0) u =
      conj (wickKernelPolynomial (volume : Measure (AddCircle L)) A u) *
        wickKernelPolynomial (volume : Measure (AddCircle L)) B u := by
  have h := sourceDerivativeContractionKernel_zero_polarized_degrees
    (volume : Measure (AddCircle L)) A.adjoint B u u
  have e1 : wickKernelPolarized (volume : Measure (AddCircle L)) A.adjoint u u =
      conj (wickKernelPolynomial (volume : Measure (AddCircle L)) A u) :=
    wickKernelPolynomial_adjoint (volume : Measure (AddCircle L)) A u
  exact h.trans (congrArg (fun z => z * wickKernelPolarized (volume : Measure (AddCircle L)) B u u) e1)

variable {L}

theorem tendsto_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun l => ∑ i ∈ s, f i l) atTop (𝓝 0) := by
  have := tendsto_finsetSum s h
  rwa [Finset.sum_const_zero] at this

theorem tendsto_sum_range_succ_of {F : ℕ → ℕ → ℂ} (m : ℕ) {I : ℂ}
    (h0 : Tendsto (F 0) atTop (𝓝 I)) (hpos : ∀ j, Tendsto (F (j + 1)) atTop (𝓝 0)) :
    Tendsto (fun l => ∑ j ∈ Finset.range (m + 1), F j l) atTop (𝓝 I) := by
  have hs : Tendsto (fun l => ∑ j ∈ Finset.range m, F (j + 1) l) atTop (𝓝 0) :=
    tendsto_sum_zero _ _ (fun j _ => hpos j)
  have key := hs.add h0
  rw [zero_add] at key
  exact key.congr fun l => (Finset.sum_range_succ' (fun j => F j l) m).symm

/-- One pair term along a Wigner subsequence:
`⟪Wick(A)ψ, Wick(B)ψ⟫ → ∫ conj(b_A) b_B dν`.  The `j = 0` term converges to the integral of the
product symbol; each `j ≥ 1` term is `ε^j/j!` times a convergent sequence and tends to `0`. -/
theorem tendsto_inner_wick_pair (ε : ℕ → ℝ) (N : ℕ → ℕ)
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (φ : ℕ → ℕ)
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))
    (hpos : ∀ l, 0 < ε (φ l)) (hε0 : Tendsto (fun l => ε (φ l)) atTop (𝓝 0))
    (hW : WignerLimit L ε N ψ φ ν) {r s : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) r)
    (B : SymmetricSector (volume : Measure (AddCircle L)) s →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    Tendsto (fun l => inner ℂ
        (wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l)) A (N (φ l)) (ψ (φ l)))
        (wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l)) B (N (φ l)) (ψ (φ l)))) atTop
      (𝓝 (∫ u, conj (wickKernelPolynomial (volume : Measure (AddCircle L)) A u) *
        wickKernelPolynomial (volume : Measure (AddCircle L)) B u ∂ν)) := by
  have hcomp : ∀ j, IsCompactOperator
      (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A.adjoint B j) :=
    fun j => compactKernel_sourceDerivativeContraction_isCompact L r r s s j A.adjoint B
      (isCompactOperator_adjoint A hA) hB
  have hrew : ∀ l, inner ℂ
        (wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l)) A (N (φ l)) (ψ (φ l)))
        (wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l)) B (N (φ l)) (ψ (φ l))) =
      ∑ j ∈ Finset.range (min r s + 1), ((ε (φ l) : ℂ) ^ j / (j.factorial : ℂ)) *
        fixedNSectorWickExpectation (volume : Measure (AddCircle L)) (ε (φ l))
          (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A.adjoint B j)
          (N (φ l)) (ψ (φ l)) :=
    fun l => inner_wickNumberMap_eq L (ε (φ l)) (hpos l) A B hA hB (N (φ l)) (ψ (φ l))
  refine Tendsto.congr (fun l => (hrew l).symm) ?_
  have hε0' : Tendsto (fun l => ((ε (φ l) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h : Tendsto (fun l => ((ε (φ l) : ℝ) : ℂ)) atTop (𝓝 (((0 : ℝ)) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp hε0
    rwa [Complex.ofReal_zero] at h
  have hzero : ∀ j : ℕ, Tendsto (fun l => ((ε (φ l) : ℂ) ^ (j + 1) / ((j + 1).factorial : ℂ)) *
      fixedNSectorWickExpectation (volume : Measure (AddCircle L)) (ε (φ l))
        (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A.adjoint B (j + 1))
        (N (φ l)) (ψ (φ l))) atTop (𝓝 0) := by
    intro j
    obtain ⟨-, hlim⟩ := hW _ _ (hcomp (j + 1))
    have h1 : Tendsto (fun l => (ε (φ l) : ℂ) ^ (j + 1) / ((j + 1).factorial : ℂ)) atTop (𝓝 0) := by
      have := (hε0'.pow (j + 1)).div_const ((j + 1).factorial : ℂ)
      rwa [zero_pow (Nat.succ_ne_zero j), zero_div] at this
    have h2 := h1.mul hlim
    rwa [zero_mul] at h2
  refine tendsto_sum_range_succ_of (F := fun j l => ((ε (φ l) : ℂ) ^ j / (j.factorial : ℂ)) *
      fixedNSectorWickExpectation (volume : Measure (AddCircle L)) (ε (φ l))
        (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A.adjoint B j)
        (N (φ l)) (ψ (φ l))) (min r s) ?_ hzero
  have hlimj : ∀ j : ℕ, Tendsto (fun l => fixedNSectorWickExpectation
      (volume : Measure (AddCircle L)) (ε (φ l))
      (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A.adjoint B j)
      (N (φ l)) (ψ (φ l))) atTop
      (𝓝 (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L))
        (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A.adjoint B j) u ∂ν)) :=
    fun j => (hW _ _ (hcomp j)).2
  have hint : ∀ j : ℕ, j = 0 → ∫ u, wickKernelPolynomial (volume : Measure (AddCircle L))
        (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A.adjoint B j) u ∂ν =
      ∫ u, conj (wickKernelPolynomial (volume : Measure (AddCircle L)) A u) *
        wickKernelPolynomial (volume : Measure (AddCircle L)) B u ∂ν := by
    intro j hj
    subst hj
    exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
      wickKernelPolynomial_contraction_zero L A B u)
  have h := hlimj 0
  rw [hint 0 rfl] at h
  refine h.congr (fun l => ?_)
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]

end LLFPQ3003

end LiebLiniger.FixedPeriod.Quantum
end
