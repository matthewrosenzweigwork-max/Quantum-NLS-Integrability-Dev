import LiebLiniger.FixedPeriod.Quantum.NestedFixedNSymmetricCoherence
import LiebLiniger.FixedPeriod.Quantum.WickSectorMap

/-! LLFP-Q3-003 support (contract-free): the sector Wick map of a number-preserving kernel has
the Wick map of the adjoint kernel as adjoint, `(Wick_ε(A)|_n)^* = Wick_ε(A^*)|_n`.

Needed because the variance `⟨ψ, (τ̂_R - t)^*(τ̂_R - t) ψ⟩` contains the adjoint of the Wick sum, and
the accepted Q2-027 product identity is stated for products of two Wick operators.  No accepted
module states this adjoint compatibility; it is proved here from the accepted tensor-lift adjoint on
separated tensors (`fullTensorLift_adjoint_separated`) by the mixed-tensor density criterion
(`wickContinuousLinearMap_ext_mixed`), exactly as `fullTensorLift_symmetrizer_adjoint` does for the
symmetrizer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ3003

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- `(B ⊗ id_k)^* = B^* ⊗ id_k` on the complete (unsymmetrized) sectors. -/
theorem fullTensorLift_adjoint {p q : ℕ}
    (B : ProductL2 μ (Fin p) →L[ℂ] ProductL2 μ (Fin q)) (k : ℕ) :
    (fullTensorLift μ B k).adjoint = fullTensorLift μ B.adjoint k := by
  apply wickContinuousLinearMap_ext_mixed μ
  intro v
  let v₁ : Fin q → Lp ℂ 2 μ := fun i => v (Fin.castAdd k i)
  let v₂ : Fin k → Lp ℂ 2 μ := fun i => v (Fin.natAdd q i)
  have hv : v = tensorFamilyAppend μ v₁ v₂ := by
    rw [tensorFamilyAppend_eq_finAppend]
    exact Fin.append_castAdd_natAdd.symm
  have hm : mixedTensorL2 μ v = unregroupL2 μ q k
      (separatedL2 (sectorMeasure μ q) (sectorMeasure μ k)
        (mixedTensorL2 μ v₁) (mixedTensorL2 μ v₂)) := by
    rw [wickUnregroup_mixed, hv]
  rw [hm, fullTensorLift_adjoint_separated, fullTensorLift_separated]

omit [IsFiniteMeasure μ] in
theorem inner_incl_left (n : ℕ) (s : SymmetricSector μ n) (y : ProductL2 μ (Fin n)) :
    inner ℂ (s : ProductL2 μ (Fin n)) y = inner ℂ s (symmetricSectorProjection μ n y) :=
  (inner_symmetricSector_symmetrize μ n s y).symm

omit [IsFiniteMeasure μ] in
theorem inner_proj_left (n : ℕ) (x : ProductL2 μ (Fin n)) (s : SymmetricSector μ n) :
    inner ℂ (symmetricSectorProjection μ n x) s = inner ℂ x (s : ProductL2 μ (Fin n)) := by
  have hs := symmetrizeL2_isSymmetric (ι := Fin n) μ x (s : ProductL2 μ (Fin n))
  change inner ℂ (symmetrizeL2 μ x) (s : ProductL2 μ (Fin n)) =
    inner ℂ x (symmetrizeL2 μ (s : ProductL2 μ (Fin n))) at hs
  rw [symmetricSector_fixed μ n s] at hs
  exact hs

theorem fullSectorExtension_adjoint {p q : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) :
    (fullSectorExtension μ A).adjoint = fullSectorExtension μ A.adjoint := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change inner ℂ ((A.adjoint (symmetricSectorProjection μ q x) : SymmetricSector μ p) :
      ProductL2 μ (Fin p)) y =
    inner ℂ x ((A (symmetricSectorProjection μ p y) : SymmetricSector μ q) : ProductL2 μ (Fin q))
  rw [inner_incl_left, ContinuousLinearMap.adjoint_inner_left, ← inner_proj_left]

/-- `(unscaled Wick block of A)^* = unscaled Wick block of A^*`. -/
theorem unscaledWickAdded_adjoint {p q : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (k : ℕ) :
    (unscaledWickAdded μ A k).adjoint = unscaledWickAdded μ A.adjoint k := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have hB := ContinuousLinearMap.adjoint_inner_left (fullTensorLift μ (fullSectorExtension μ A) k)
    (symmetricSectorInclusion μ (p + k) y : ProductL2 μ (Fin (p + k)))
    (symmetricSectorInclusion μ (q + k) x : ProductL2 μ (Fin (q + k)))
  rw [fullTensorLift_adjoint, fullSectorExtension_adjoint] at hB
  change inner ℂ (symmetricSectorProjection μ (p + k)
      (fullTensorLift μ (fullSectorExtension μ A.adjoint) k
        (x : ProductL2 μ (Fin (q + k))))) y =
    inner ℂ x (symmetricSectorProjection μ (q + k)
      (fullTensorLift μ (fullSectorExtension μ A) k (y : ProductL2 μ (Fin (p + k)))))
  rw [inner_proj_left, ← inner_incl_left]
  exact hB

/-- Number-preserving kernels: the (real) factorial coefficient is the same for `A` and `A^*`. -/
theorem wickSectorAdded_adjoint (ε : ℝ) {r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) (k : ℕ) :
    (wickSectorAdded μ ε A k).adjoint = wickSectorAdded μ ε A.adjoint k := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have h := ContinuousLinearMap.adjoint_inner_left (unscaledWickAdded μ A k) y x
  rw [unscaledWickAdded_adjoint] at h
  unfold wickSectorAdded
  have e1 : ∀ (c : ℂ) (a b : SymmetricSector μ (r + k)),
      inner ℂ (c • a) b = conj c * inner ℂ a b := fun c a b => inner_smul_left a b c
  have e2 : ∀ (c : ℂ) (a b : SymmetricSector μ (r + k)),
      inner ℂ a (c • b) = c * inner ℂ a b := fun c a b => inner_smul_right a b c
  change inner ℂ ((LLFPSectorCandidate.wickCoefficient ε r r (r + k) : ℂ) •
      unscaledWickAdded μ A.adjoint k x) y =
    inner ℂ x ((LLFPSectorCandidate.wickCoefficient ε r r (r + k) : ℂ) • unscaledWickAdded μ A k y)
  rw [e1, e2, Complex.conj_ofReal, h]

omit [IsFiniteMeasure μ] in
theorem symmetricSectorCast_trans' {a b c : ℕ} (e₁ : a = b) (e₂ : b = c) (x : SymmetricSector μ a) :
    symmetricSectorCast μ e₂ (symmetricSectorCast μ e₁ x) = symmetricSectorCast μ (e₁.trans e₂) x := by
  subst e₁
  subst e₂
  rfl

omit [IsFiniteMeasure μ] in
theorem symmetricSectorCast_self' {n : ℕ} (e : n = n) (x : SymmetricSector μ n) :
    symmetricSectorCast μ e x = x := rfl

/-- The number-preserving sector map is the added block with equality-only transports. -/
theorem wickNumberMap_eq_added (ε : ℝ) {r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) {n k : ℕ} (h : n = r + k) :
    wickNumberMap μ ε A n =
      (symmetricSectorCast μ h.symm).toLinearIsometry.toContinuousLinearMap ∘L
        wickSectorAdded μ ε A k ∘L
        (symmetricSectorCast μ h).toLinearIsometry.toContinuousLinearMap := by
  have hk : k = n - r := by omega
  subst hk
  have hrn : r ≤ n := by omega
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [wickNumberMap, wickSectorMap, dif_pos hrn, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  exact symmetricSectorCast_trans' μ _ _ _

/-- **Wick adjoint.** `(Wick_ε(A)|_n)^* = Wick_ε(A^*)|_n` for a number-preserving kernel. -/
theorem wickNumberMap_adjoint (ε : ℝ) {r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) (n : ℕ) :
    (wickNumberMap μ ε A n).adjoint = wickNumberMap μ ε A.adjoint n := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  by_cases hrn : r ≤ n
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hrn
    rw [wickNumberMap_eq_added μ ε A hk, wickNumberMap_eq_added μ ε A.adjoint hk]
    subst hk
    have h := ContinuousLinearMap.adjoint_inner_left (wickSectorAdded μ ε A k) y x
    rw [wickSectorAdded_adjoint] at h
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, symmetricSectorCast_self']
    exact h
  · have hn : n < r := Nat.lt_of_not_ge hrn
    rw [wickNumberMap_of_lt μ ε A hn, wickNumberMap_of_lt μ ε A.adjoint hn]
    simp only [zero_apply, inner_zero_left, inner_zero_right]

end LLFPQ3003

end LiebLiniger.FixedPeriod.Quantum
end
