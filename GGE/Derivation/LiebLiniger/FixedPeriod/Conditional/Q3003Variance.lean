import LiebLiniger.FixedPeriod.Conditional.Q3003Limit
import LiebLiniger.FixedPeriod.Conditional.Q3003Algebra

/-! LLFP-Q3-003 support (contract-free): the finite-family variance limit along a Wigner subsequence.

For a finite family of compact number-preserving kernels `A_i : Sym^{d_i} → Sym^{d_i}` (`i ∈ S`), unit
vectors `ψ_l` in the `N_l`-particle sectors and scalars `s_l → σ`, along a Wigner subsequence
(`WignerLimit`, the compact-kernel clause of Q2-018) with `ε_{φ l} → 0`:

  `‖Σ_i Wick_ε(A_i) ψ - s ψ‖²  →  ∫ ‖Σ_i b_{A_i}(u) - σ‖² dν`

(complex-valued inner product form; the limit is the real integral cast to `ℂ`).  This is the content
of the proof skeleton of Q3-003 (finite-product expansion by Q2-027 for each pair of compact kernels;
`j = 0` terms give the ordinary product of the symbols with the adjoint symbol equal to the complex
conjugate; `j ≥ 1` terms vanish; Q2-018 for every remaining compact-kernel polynomial). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ3003

variable {L : ℝ} [Fact (0 < L)]

theorem tendsto_variance_of_wigner (ε : ℕ → ℝ) (N : ℕ → ℕ)
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (φ : ℕ → ℕ)
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) [IsProbabilityMeasure ν]
    (hpos : ∀ l, 0 < ε (φ l)) (hε0 : Tendsto (fun l => ε (φ l)) atTop (𝓝 0))
    (hW : WignerLimit L ε N ψ φ ν) (hψ : ∀ l, ‖ψ (φ l)‖ = 1)
    (S : Finset ℕ) (d : ℕ → ℕ)
    (A : ∀ i, SymmetricSector (volume : Measure (AddCircle L)) (d i) →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (d i))
    (hA : ∀ i, IsCompactOperator (A i)) (s : ℕ → ℂ) (σ : ℂ) (hs : Tendsto s atTop (𝓝 σ)) :
    Tendsto (fun l =>
        inner ℂ (∑ i ∈ S, wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l)) (A i)
              (N (φ l)) (ψ (φ l)) - s l • ψ (φ l))
          (∑ i ∈ S, wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l)) (A i)
              (N (φ l)) (ψ (φ l)) - s l • ψ (φ l))) atTop
      (𝓝 ((∫ u, ‖∑ i ∈ S, wickKernelPolynomial (volume : Measure (AddCircle L)) (A i) u - σ‖ ^ 2
          ∂ν : ℝ) : ℂ)) := by
  -- quantum side
  have hq : ∀ l, inner ℂ (∑ i ∈ S, wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l)) (A i)
              (N (φ l)) (ψ (φ l)) - s l • ψ (φ l))
          (∑ i ∈ S, wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l)) (A i)
              (N (φ l)) (ψ (φ l)) - s l • ψ (φ l)) =
      ∑ i ∈ S, ∑ k ∈ S, inner ℂ (wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l)) (A i)
          (N (φ l)) (ψ (φ l))) (wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l)) (A k)
          (N (φ l)) (ψ (φ l))) -
        s l * conj (∑ i ∈ S, inner ℂ (ψ (φ l)) (wickNumberMap (volume : Measure (AddCircle L))
          (ε (φ l)) (A i) (N (φ l)) (ψ (φ l)))) -
        conj (s l) * ∑ i ∈ S, inner ℂ (ψ (φ l)) (wickNumberMap (volume : Measure (AddCircle L))
          (ε (φ l)) (A i) (N (φ l)) (ψ (φ l))) + conj (s l) * s l := by
    intro l
    rw [inner_sub_smul_self _ _ _ (hψ l), inner_sum_sum, inner_sum_right']
  have hlim := tendsto_variance_expansion S
    (fun i k l => inner ℂ (wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l)) (A i)
          (N (φ l)) (ψ (φ l))) (wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l)) (A k)
          (N (φ l)) (ψ (φ l))))
    (fun i l => inner ℂ (ψ (φ l)) (wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l)) (A i)
          (N (φ l)) (ψ (φ l))))
    s
    (fun i k => ∫ u, conj (wickKernelPolynomial (volume : Measure (AddCircle L)) (A i) u) *
        wickKernelPolynomial (volume : Measure (AddCircle L)) (A k) u ∂ν)
    (fun i => ∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) (A i) u ∂ν) σ
    (fun i k => tendsto_inner_wick_pair ε N ψ φ ν hpos hε0 hW (A i) (A k) (hA i) (hA k))
    (fun i => by
      have h := (hW (d i) (A i) (hA i)).2
      refine h.congr (fun l => ?_)
      exact fixedNSectorWickExpectation_eq_inner _ _ _ _ _)
    hs
  -- classical side
  have hb : ∀ i, Integrable (wickKernelPolynomial (volume : Measure (AddCircle L)) (A i)) ν :=
    fun i => (hW (d i) (A i) (hA i)).1
  have hbb : ∀ i k, Integrable (fun u => conj (wickKernelPolynomial
      (volume : Measure (AddCircle L)) (A i) u) *
        wickKernelPolynomial (volume : Measure (AddCircle L)) (A k) u) ν := by
    intro i k
    have h := (hW _ _ (compactKernel_sourceDerivativeContraction_isCompact L (d i) (d i) (d k)
      (d k) 0 (A i).adjoint (A k) (isCompactOperator_adjoint (A i) (hA i)) (hA k))).1
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    exact wickKernelPolynomial_contraction_zero L (A i) (A k) u
  have hcl := integral_norm_sq_sum_sub ν S
    (fun i u => wickKernelPolynomial (volume : Measure (AddCircle L)) (A i) u) σ hb hbb
  rw [hcl]
  exact hlim.congr (fun l => (hq l).symm)

end LLFPQ3003

end LiebLiniger.FixedPeriod.Quantum
end
