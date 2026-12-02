import LiebLiniger.FixedPeriod.Quantum.VlaarSelectedOperator

/-! Vlaar Definition 5.2 and (43), followed by the genuine restriction (57).
The ALL-injection sum commutes with permutations by literal replacement and
reindexing. Its restriction therefore has symmetric output without inserting
an output projection. No Wick operator occurs in the construction.

UNCOMPILED author source. This does not yet prove the Wick/monodromy identity.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

theorem selectedCoordinateReplacement_permutation_covariance {X : Type*}
    {r n : ℕ} (e : Fin r ↪ Fin n) (σ : Equiv.Perm (Fin n))
    (x : Fin n → X) (y : Fin r → X) :
    selectedCoordinateReplacement (e.trans σ.toEmbedding) x y ∘ σ =
      selectedCoordinateReplacement e (x ∘ σ) y := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    exact (selectedCoordinateReplacement_selected (e.trans σ.toEmbedding) x y i).trans
      (selectedCoordinateReplacement_selected e (x ∘ σ) y i).symm
  · have hσj : ¬ ∃ i, (e.trans σ.toEmbedding) i = σ j := by
      rintro ⟨i, hi⟩
      exact hj ⟨i, σ.injective hi⟩
    rw [Function.comp_apply, selectedCoordinateReplacement_unselected _ _ _ _ hσj,
      selectedCoordinateReplacement_unselected _ _ _ _ hj]
    rfl

/-- Permuting all particle labels acts bijectively on ALL selected tuples. -/
def vlaarTuplePermutationEquiv {r n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin r ↪ Fin n) ≃ (Fin r ↪ Fin n) where
  toFun e := e.trans σ.toEmbedding
  invFun e := e.trans σ.symm.toEmbedding
  left_inv e := by
    apply Function.Embedding.ext
    intro i
    exact σ.symm_apply_apply (e i)
  right_inv e := by
    apply Function.Embedding.ext
    intro i
    exact σ.apply_symm_apply (e i)

section TupleSum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ] (r k : ℕ)
variable (κ : (Fin r → X) × (Fin r → X) → ℂ)
  (hκ : MemLp κ 2 ((sectorMeasure μ r).prod (sectorMeasure μ r)))

/-- Element-by-element covariance, earned from the actual integral action.
No spectator permutation invariance is assumed of the raw input. -/
theorem vlaarSelectedKernelOperator_permutation
    (σ : Equiv.Perm (Fin (r + k))) (e : Fin r ↪ Fin (r + k))
    (u : ProductL2 μ (Fin (r + k))) :
    permutationL2 μ σ (vlaarSelectedKernelOperator μ r k (hκ.toLp κ) e u) =
      vlaarSelectedKernelOperator μ r k (hκ.toLp κ)
        (e.trans σ.toEmbedding) (permutationL2 μ σ u) := by
  let e' := e.trans σ.toEmbedding
  have hleft := (coordinatePermutation_measurePreserving μ σ).quasiMeasurePreserving.ae_eq_comp
    (vlaarSelectedKernelOperator_integrable_and_apply μ r k κ hκ e u).2
  have hright := (vlaarSelectedKernelOperator_integrable_and_apply μ r k κ hκ e'
    (permutationL2 μ σ u)).2
  have hu := Lp.coeFn_compMeasurePreserving u (coordinatePermutation_measurePreserving μ σ)
  have hujoint := (selectedCoordinateReplacement_quasiMeasurePreserving μ r k e').ae_eq_comp hu
  have hraw : (fun z : (Fin (r + k) → X) × (Fin r → X) =>
      κ (z.1 ∘ e', z.2) * (permutationL2 μ σ u) (selectedCoordinateReplacement e' z.1 z.2))
      =ᵐ[(sectorMeasure μ (r + k)).prod (sectorMeasure μ r)]
      fun z => κ ((coordinatePermutation σ z.1) ∘ e, z.2) *
        u (selectedCoordinateReplacement e (coordinatePermutation σ z.1) z.2) := by
    filter_upwards [hujoint] with z hz
    change (permutationL2 μ σ u) (selectedCoordinateReplacement e' z.1 z.2) =
      u (coordinatePermutation σ (selectedCoordinateReplacement e' z.1 z.2)) at hz
    rw [hz]
    have hperm : ∀ x : Fin (r + k) → X, coordinatePermutation σ x = x ∘ σ := by
      intro x
      funext i
      exact coordinatePermutation_apply σ x i
    rw [hperm, selectedCoordinateReplacement_permutation_covariance, hperm]
    rfl
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (vlaarSelectedKernelOperator μ r k (hκ.toLp κ) e u)
      (coordinatePermutation_measurePreserving μ σ),
    hleft, hright, Measure.ae_ae_of_ae_prod hraw] with x hx hl hr hxy
  exact hx.trans (hl.trans ((integral_congr_ae hxy).symm.trans hr.symm))

/-- The finite source tuple sum, without normalization by any factorial. -/
def vlaarAllTuplesOperator :
    ProductL2 μ (Fin (r + k)) →L[ℂ] ProductL2 μ (Fin (r + k)) :=
  ∑ e : Fin r ↪ Fin (r + k), vlaarSelectedKernelOperator μ r k (hκ.toLp κ) e

theorem vlaarAllTuplesOperator_permutation
    (σ : Equiv.Perm (Fin (r + k))) (u : ProductL2 μ (Fin (r + k))) :
    permutationL2 μ σ (vlaarAllTuplesOperator μ r k κ hκ u) =
      vlaarAllTuplesOperator μ r k κ hκ (permutationL2 μ σ u) := by
  simp only [vlaarAllTuplesOperator, ContinuousLinearMap.sum_apply, map_sum,
    vlaarSelectedKernelOperator_permutation μ r k κ hκ]
  exact Equiv.sum_comp (vlaarTuplePermutationEquiv σ)
    (fun e => vlaarSelectedKernelOperator μ r k (hκ.toLp κ) e (permutationL2 μ σ u))

theorem vlaarAllTuplesOperator_maps_symmetric
    (u : SymmetricSector μ (r + k)) :
    vlaarAllTuplesOperator μ r k κ hκ (u : ProductL2 μ (Fin (r + k))) ∈
      SymmetricSectorSpace μ (r + k) := by
  apply (mem_symmetricSectorSpace μ (r + k) _).mpr
  apply symmetrizeL2_of_fixed
  intro σ
  rw [vlaarAllTuplesOperator_permutation]
  exact congrArg (vlaarAllTuplesOperator μ r k κ hκ)
    ((symmetrizeL2_eq_self_iff μ _).mp (symmetricSector_fixed μ (r + k) u) σ)

/-- Eq. (57) is a codomain restriction of the actual permutation-equivariant
source sum. It contains NO output averaging or assumed symmetric-output fact. -/
def vlaarSymmetricTupleOperator :
    SymmetricSector μ (r + k) →L[ℂ] SymmetricSector μ (r + k) :=
  ((vlaarAllTuplesOperator μ r k κ hκ).comp
    (symmetricSectorInclusion μ (r + k)).toContinuousLinearMap).codRestrict
      (SymmetricSectorSpace μ (r + k)) (vlaarAllTuplesOperator_maps_symmetric μ r k κ hκ)

@[simp] theorem vlaarSymmetricTupleOperator_coe
    (u : SymmetricSector μ (r + k)) :
    (vlaarSymmetricTupleOperator μ r k κ hκ u : ProductL2 μ (Fin (r + k))) =
      ∑ e : Fin r ↪ Fin (r + k),
        vlaarSelectedKernelOperator μ r k (hκ.toLp κ) e (u : ProductL2 μ (Fin (r + k))) := by
  change (∑ e : Fin r ↪ Fin (r + k),
    vlaarSelectedKernelOperator μ r k (hκ.toLp κ) e)
      (u : ProductL2 μ (Fin (r + k))) = _
  simp only [ContinuousLinearMap.sum_apply]

end TupleSum

/-- The source plus diagonal at fixed order, on its actual symmetric sector. -/
def vlaarPlusSymmetricOrder {L : ℝ} (hL : 0 ≤ L) (γ : ℝ) (ζ : ℂ) (r k : ℕ) :
    SymmetricSector (transferIntervalMeasure L) (r + k) →L[ℂ]
      SymmetricSector (transferIntervalMeasure L) (r + k) :=
  (γ : ℂ) ^ r • vlaarSymmetricTupleOperator (transferIntervalMeasure L) r k
    (vlaarPlusKernel L ζ r) (memLp_vlaarPlusKernel hL ζ r)

def vlaarMinusSymmetricOrder {L : ℝ} (hL : 0 ≤ L) (γ : ℝ) (ζ : ℂ) (r k : ℕ) :
    SymmetricSector (transferIntervalMeasure L) (r + k) →L[ℂ]
      SymmetricSector (transferIntervalMeasure L) (r + k) :=
  (γ : ℂ) ^ r • vlaarSymmetricTupleOperator (transferIntervalMeasure L) r k
    (vlaarMinusKernel L ζ r) (memLp_vlaarMinusKernel hL ζ r)

/-- Vlaar A from Definition 5.2/(57): a FINITE sum over every r=0,...,n,
with its free r=0 term included by the elementary kernel, gamma^r once only. -/
def vlaarFiniteIntervalA {L : ℝ} (hL : 0 ≤ L) (γ : ℝ) (ζ : ℂ) (n : ℕ) :
    SymmetricSector (transferIntervalMeasure L) n →L[ℂ]
      SymmetricSector (transferIntervalMeasure L) n :=
  ∑ j : Fin (n + 1),
    isometricConjugateOperator
      (symmetricSectorCast (transferIntervalMeasure L)
        (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)).symm)
      (vlaarPlusSymmetricOrder hL γ ζ j.val (n - j.val))

def vlaarFiniteIntervalD {L : ℝ} (hL : 0 ≤ L) (γ : ℝ) (ζ : ℂ) (n : ℕ) :
    SymmetricSector (transferIntervalMeasure L) n →L[ℂ]
      SymmetricSector (transferIntervalMeasure L) n :=
  ∑ j : Fin (n + 1),
    isometricConjugateOperator
      (symmetricSectorCast (transferIntervalMeasure L)
        (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)).symm)
      (vlaarMinusSymmetricOrder hL γ ζ j.val (n - j.val))

/-- The external finite-interval transfer operator as explicitly constructed
from the cited source, before comparison with the Wick quantization. -/
def vlaarFiniteIntervalTransfer {L : ℝ} (hL : 0 ≤ L) (γ : ℝ) (ζ : ℂ) (n : ℕ) :
    SymmetricSector (transferIntervalMeasure L) n →L[ℂ]
      SymmetricSector (transferIntervalMeasure L) n :=
  vlaarFiniteIntervalA hL γ ζ n + vlaarFiniteIntervalD hL γ ζ n

/-- The finite Vlaar transfer on the actual physical circle sector, transported
by the genuine unnormalized interval-circle isometry. -/
def vlaarPhysicalTransfer (L : ℝ) [Fact (0 < L)] (γ : ℝ) (ζ : ℂ) (n : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) n :=
  isometricConjugateOperator (circleIntervalSymmetricSectorEquiv L n)
    (vlaarFiniteIntervalTransfer (Fact.out : 0 < L).le γ ζ n)

/-- Applying the physical source operator and then the actual interval
isometry gives the source finite interval operator on the same input. -/
theorem vlaarPhysicalTransfer_interval_action (L : ℝ) [Fact (0 < L)]
    (γ : ℝ) (ζ : ℂ) (n : ℕ)
    (u : SymmetricSector (volume : Measure (AddCircle L)) n) :
    circleIntervalSymmetricSectorEquiv L n (vlaarPhysicalTransfer L γ ζ n u) =
      vlaarFiniteIntervalTransfer (Fact.out : 0 < L).le γ ζ n
        (circleIntervalSymmetricSectorEquiv L n u) := by
  simp only [vlaarPhysicalTransfer, isometricConjugateOperator_apply,
    LinearIsometryEquiv.apply_symm_apply]

end LiebLiniger.FixedPeriod.Quantum
