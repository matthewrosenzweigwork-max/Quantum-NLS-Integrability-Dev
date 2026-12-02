import LiebLiniger.FixedPeriod.Conditional.Q3003WickAdjoint
import LiebLiniger.FixedPeriod.Conditional.Q3003CompactAdjoint
import LiebLiniger.FixedPeriod.Quantum.Q2027CompactProduct
import LiebLiniger.FixedPeriod.Quantum.Q4005SectorFiniteSupport
import LiebLiniger.FixedPeriod.Quantum.Q4001ZerothCancellation
import LiebLiniger.FixedPeriod.Quantum.NormalOrderCorrections

/-! LLFP-Q3-003 support (contract-free): the pair terms of the finite-product expansion.

For compact number-preserving kernels `A_i : Sym^{d_i} → Sym^{d_i}` on `L²(T_L)` and a unit vector `ψ` in
the `n`-particle sector,

  `⟪Wick_ε(A_i) ψ, Wick_ε(A_k) ψ⟫ = Σ_{j ≤ min(d_i,d_k)} (ε^j / j!) · ⟪ψ, Wick_ε(C^{ik}_j) ψ⟫`,
  `C^{ik}_j = sourceDerivativeContractionKernel (A_i^*) (A_k) j`   (Q2-027 + Wick adjoint),

and, along a Wigner subsequence (every compact kernel has Wick expectation tending to `∫ b_A dν`,
Q2-018) with `ε_l → 0`, this tends to `∫ conj(b_{A_i}) b_{A_k} dν`: the `j = 0` term is the
ordinary product of classical symbols (`sourceDerivativeContractionKernel_zero_polarized_degrees`);
every `j ≥ 1` term has the factor `ε^j → 0` times a convergent (hence bounded) sequence.
Source: l.1075 (`fld:eq:Wickproduct`, `fld:eq:Wicksector`) and the proof of `fld:prop:support`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ3003

section Bridges

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

theorem lpSingle_inner_cast {N a : ℕ} (e : a = N) (ψ : SymmetricSector μ N) (w : SymmetricSector μ a) :
    inner ℂ (lp.single (E := fun n => SymmetricSector μ n) 2 N ψ : FockSpace μ)
        (lp.single (E := fun n => SymmetricSector μ n) 2 a w : FockSpace μ) =
      inner ℂ ψ (symmetricSectorCast μ e w) := by
  subst e
  rw [lp.inner_single_left (G := fun n => SymmetricSector μ n)]
  simp only [lp.single_apply_self]
  rfl

/-- The accepted Wick expectation (Q2-015 carrier) of a number-preserving kernel is the diagonal
matrix element of the number-preserving sector map. -/
theorem fixedNSectorWickExpectation_eq_inner (ε : ℝ) {r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) (N : ℕ) (ψ : SymmetricSector μ N) :
    fixedNSectorWickExpectation μ ε A N ψ = inner ℂ ψ (wickNumberMap μ ε A N ψ) := by
  unfold fixedNSectorWickExpectation
  rw [lpSingle_inner_cast μ (Nat.add_sub_cancel N r) ψ]
  rfl

/-- `b_{A^*} = conj b_A` for a number-preserving kernel. -/
theorem wickKernelPolynomial_adjoint {r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) (u : Lp ℂ 2 μ) :
    wickKernelPolynomial μ A.adjoint u = conj (wickKernelPolynomial μ A u) := by
  unfold wickKernelPolynomial
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

end Bridges

theorem inner_apply_adjoint_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T U : E →L[ℂ] E) (x : E) :
    inner ℂ (T x) (U x) = inner ℂ x (ContinuousLinearMap.adjoint T (U x)) :=
  (ContinuousLinearMap.adjoint_inner_right T x (U x)).symm

theorem inner_sum_smul' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E)
    (s : Finset ℕ) (c : ℕ → ℂ) (y : ℕ → E) :
    inner ℂ x (∑ j ∈ s, c j • y j) = ∑ j ∈ s, c j * inner ℂ x (y j) := by
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ => inner_smul_right x (y j) (c j)

variable (L : ℝ) [Fact (0 < L)]

/-- Q2-027 on one fixed sector: the product of two number-preserving compact Wick maps. -/
theorem wickNumberMap_comp_eq (ε : ℝ) (hε : 0 < ε) {r s : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) r)
    (B : SymmetricSector (volume : Measure (AddCircle L)) s →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) (N : ℕ)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) :
    wickNumberMap (volume : Measure (AddCircle L)) ε A N
        (wickNumberMap (volume : Measure (AddCircle L)) ε B N ψ) =
      ∑ j ∈ Finset.range (min r s + 1), ((ε : ℂ) ^ j / (j.factorial : ℂ)) •
        wickNumberMap (volume : Measure (AddCircle L)) ε
          (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A B j) N ψ := by
  have hprod := physicalCompactKernel_wick_product L ε hε r r s s A B hA hB
  have h := congrArg (fun T => T (DirectSum.lof ℂ ℕ
    (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ)) hprod
  simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    sourceFiniteParticleWick_number_lof] at h
  apply DirectSum.of_injective (β := fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N
  rw [← DirectSum.lof_eq_of ℂ, ← DirectSum.lof_eq_of ℂ, h, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm

/-- The pair identity. -/
theorem inner_wickNumberMap_eq (ε : ℝ) (hε : 0 < ε) {r s : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) r)
    (B : SymmetricSector (volume : Measure (AddCircle L)) s →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) (N : ℕ)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) :
    inner ℂ (wickNumberMap (volume : Measure (AddCircle L)) ε A N ψ)
        (wickNumberMap (volume : Measure (AddCircle L)) ε B N ψ) =
      ∑ j ∈ Finset.range (min r s + 1), ((ε : ℂ) ^ j / (j.factorial : ℂ)) *
        fixedNSectorWickExpectation (volume : Measure (AddCircle L)) ε
          (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A.adjoint B j) N ψ := by
  have hA' : IsCompactOperator A.adjoint := isCompactOperator_adjoint A hA
  rw [inner_apply_adjoint_apply, wickNumberMap_adjoint]
  have hc := wickNumberMap_comp_eq L ε hε A.adjoint B hA' hB N ψ
  have h2 := congrArg (innerSL ℂ ψ) hc
  simp only [map_sum, map_smul, innerSL_apply_apply, smul_eq_mul] at h2
  refine h2.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := fixedNSectorWickExpectation_eq_inner (volume : Measure (AddCircle L)) ε
    (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A.adjoint B j) N ψ
  rw [e]

end LLFPQ3003

end LiebLiniger.FixedPeriod.Quantum
end
