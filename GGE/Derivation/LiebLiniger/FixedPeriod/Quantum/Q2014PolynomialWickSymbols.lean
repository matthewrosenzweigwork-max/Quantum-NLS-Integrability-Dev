import LiebLiniger.FixedPeriod.Quantum.Q2014FixedNWordExpansion
import LiebLiniger.FixedPeriod.Quantum.HusimiFixedNMonomialIntegral
import LiebLiniger.FixedPeriod.Quantum.RealComplexPolynomial
import Mathlib.Data.List.FinRange

/-! Exact finite polynomial Wick symbols and lower-degree correction kernels,
independently of the pending balanced Husimi operator identification. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate Topology InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- Actual finite word listing each mode with its specified multiplicity. -/
def husimiMonomialWord {d : ℕ} (α : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap (fun i => List.replicate (α i) i)

theorem husimiMonomialWord_product {d : ℕ} (α : Fin d → ℕ) (f : Fin d → ℂ) :
    (∏ i : Fin (husimiMonomialWord α).length,
      f ((husimiMonomialWord α).get i)) = ∏ j : Fin d, f j ^ α j := by
  have hp (xs : List (Fin d)) :
      ((xs.flatMap (fun i => List.replicate (α i) i)).map f).prod =
        (xs.map (fun j => f j ^ α j)).prod := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons, ih]
  calc
    _ = ((husimiMonomialWord α).map f).prod := by
      rw [← List.prod_ofFn]
      simp only [List.get_eq_getElem, List.ofFn_getElem_eq_map]
    _ = ((List.finRange d).map (fun j => f j ^ α j)).prod := hp _
    _ = _ := by rw [← List.ofFn_eq_map, List.prod_ofFn]

/-- The enumerated source tensor degree is exactly the ordinary multiindex
bidegree, including the empty mode family. -/
theorem husimiMonomialWord_length {d : ℕ} (α : Fin d → ℕ) :
    (husimiMonomialWord α).length = ∑ j : Fin d, α j := by
  have hl (xs : List (Fin d)) :
      (xs.flatMap (fun i => List.replicate (α i) i)).length = (xs.map α).sum := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_replicate,
        List.map_cons, List.sum_cons, ih]
  calc
    _ = ((List.finRange d).map α).sum := hl _
    _ = _ := by rw [← List.ofFn_eq_map, List.sum_ofFn]

private theorem husimi_count_product {n d : ℕ} (g : Fin n → Fin d)
    (z : Fin d → ℂ) :
    (∏ j, z j ^ occupationWordCount g j) = ∏ i, z (g i) := by
  have h := Fintype.prod_fiberwise' g z
  simpa only [Finset.prod_const, Finset.card_univ, occupationWordCount] using h

/-- Enumeration earns equality of the actual monomial functions, also in
zero dimensions; it is not a representation hypothesis. -/
theorem husimiMonomialWord_monomial {d : ℕ} (α β : Fin d → ℕ) :
    husimiCoordinateMonomial (occupationWordCount (husimiMonomialWord α).get)
      (occupationWordCount (husimiMonomialWord β).get) =
      husimiCoordinateMonomial α β := by
  funext z
  simp only [husimiCoordinateMonomial, Finset.prod_mul_distrib, husimi_count_product]
  rw [husimiMonomialWord_product α z,
    husimiMonomialWord_product β (fun j => conj (z j))]

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Actual coefficient-one normally ordered kernel for a literal monomial.
The z block is the annihilation/input word; the conjugate-z block is output. -/
def husimiMonomialKernel {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (α β : Fin d → ℕ) :
    SymmetricSector μ (husimiMonomialWord α).length →L[ℂ]
      SymmetricSector μ (husimiMonomialWord β).length :=
  InnerProductSpace.rankOne ℂ
    (symmetricTensorContinuousMultilinear μ (husimiMonomialWord β).length
      (fun i => e ((husimiMonomialWord β).get i)))
    (symmetricTensorContinuousMultilinear μ (husimiMonomialWord α).length
      (fun i => e ((husimiMonomialWord α).get i)))

/-- The actual raw rank-one kernel has precisely the ordinary monomial
symbol on the SAME physical coordinates. No symbol-representation equality is
assumed and no occupation factorial is inserted. -/
theorem husimiMonomialKernel_symbol {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (α β : Fin d → ℕ) (u : Lp ℂ 2 μ) :
    wickKernelPolynomial μ (husimiMonomialKernel μ e α β) u =
      husimiCoordinateMonomial α β (fun j => inner ℂ (e j) u) := by
  unfold husimiMonomialKernel wickKernelPolynomial
  simp only [InnerProductSpace.rankOne_apply, inner_smul_right,
    inner_pure_symmetricMixedTensor, inner_symmetricMixedTensor_pure]
  rw [husimiMonomialWord_product α (fun j => inner ℂ (e j) u),
    husimiMonomialWord_product β (fun j => inner ℂ u (e j))]
  have hc (j : Fin d) : inner ℂ u (e j) = conj (inner ℂ (e j) u) :=
    (inner_conj_symm _ _).symm
  simp only [hc, husimiCoordinateMonomial, Finset.prod_mul_distrib]

/-- Genuine lower-degree source contraction kernel, independent of epsilon,
N and the state. Its factorial is included in the kernel itself. -/
def husimiMonomialCorrectionKernel {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (α β : Fin d → ℕ) (j : ℕ) :
    SymmetricSector μ ((husimiMonomialWord α).length - j) →L[ℂ]
      SymmetricSector μ ((husimiMonomialWord β).length - j) :=
  husimiNormalOrderKernel μ (husimiMonomialWord α).length (husimiMonomialWord β).length j
    (fun i => e ((husimiMonomialWord α).get i))
    (fun i => e ((husimiMonomialWord β).get i))

/-- The literal ordinary finite polynomial as its explicitly quantified
multiindex monomials. Complex coefficients are retained without conjugation. -/
theorem finiteModeTestFunction_eq_husimiMonomial_sum {d : ℕ}
    (P : FiniteModeTestPolynomial d) (z : Fin d → ℂ) :
    finiteModeTestFunction P z = ∑ γ ∈ P.support, P.coeff γ *
      husimiCoordinateMonomial (fun j => γ (Sum.inl j)) (fun j => γ (Sum.inr j)) z := by
  simpa only [husimiCoordinateMonomial, Finset.prod_mul_distrib] using
    finiteModeTestFunction_eq_bidegree_sum P z

/-- Actual normally ordered finite polynomial expectation. Heterogeneous
input/output degrees are summed as scalar expectations, not identified. -/
def husimiPolynomialWickExpectation {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (P : FiniteModeTestPolynomial d) (ε : ℝ) (N : ℕ) (ψ : SymmetricSector μ N) : ℂ :=
  ∑ γ ∈ P.support, P.coeff γ * fixedNSectorWickExpectation μ ε
    (husimiMonomialKernel μ e (fun j => γ (Sum.inl j)) (fun j => γ (Sum.inr j))) N ψ

/-- Explicit finite positive-epsilon normal-order correction, with each
source kernel fixed before epsilon and N. -/
def husimiPolynomialNormalOrderCorrection {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (P : FiniteModeTestPolynomial d) (ε : ℝ) (N : ℕ) (ψ : SymmetricSector μ N) : ℂ :=
  ∑ γ ∈ P.support, P.coeff γ *
    ∑ k ∈ Finset.range (min (husimiMonomialWord (fun j => γ (Sum.inl j))).length
      (husimiMonomialWord (fun j => γ (Sum.inr j))).length),
      (ε : ℂ) ^ (k + 1) * fixedNSectorWickExpectation μ ε
        (husimiMonomialCorrectionKernel μ e (fun j => γ (Sum.inl j))
          (fun j => γ (Sum.inr j)) (k + 1)) N ψ

end LiebLiniger.FixedPeriod.Quantum
