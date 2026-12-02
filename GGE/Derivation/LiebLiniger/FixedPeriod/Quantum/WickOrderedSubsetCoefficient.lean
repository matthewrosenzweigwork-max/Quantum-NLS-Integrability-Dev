import Mathlib.Logic.Equiv.Embedding
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientKernel
import Mathlib.Data.Fin.Tuple.Basic
import LiebLiniger.FixedPeriod.Quantum.CircleIntervalSectors
import LiebLiniger.FixedPeriod.Quantum.WickSectorMap
/-! LLFP-Q1-013: the exact ordered-subset coefficient.
The bounded contract is the source finite output-average normalization, including
actual KA/KD support and the SAME complete physical symmetric input. The source
Wick scalar is consumed from the checked WickSectorMap definition. Coordinate
kernel integration and the full tensor-action identification belong to Q1-014.
This file coalesces the existing source-frozen finite proof, without new premises.
-/

/-!
The literal permutation-fiber multiplicity in the output Wick symmetrizer.
The chosen coordinates are an embedding, not an assumed expansion coefficient.
The second block consists of all spectator slots. Both blocks may be empty.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- Ordered selected coordinates of a genuine output permutation. -/
def permutationSelectedEmbedding (r k : ℕ) (σ : Equiv.Perm (Fin (r + k))) :
    Fin r ↪ Fin (r + k) :=
  (Fin.castAddEmb k).trans σ.toEmbedding

/-- A permutation consists of its selected embedding and an embedding of every
spectator into the complement. Since the two block sizes sum to the whole size,
this is the full permutation, with no omitted coordinates. -/
def permutationEmbeddingDecomposition (r k : ℕ) :
    Equiv.Perm (Fin (r + k)) ≃
      Σ e : Fin r ↪ Fin (r + k), Fin k ↪ ↥(Set.range e)ᶜ :=
  ((Equiv.embeddingEquivOfFinite (Fin (r + k))).symm.trans
    (Equiv.embeddingCongr (finSumFinEquiv : Fin r ⊕ Fin k ≃ Fin (r + k)).symm
      (Equiv.refl (Fin (r + k))))).trans
    Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted

@[simp] theorem permutationEmbeddingDecomposition_selected (r k : ℕ)
    (σ : Equiv.Perm (Fin (r + k))) :
    (permutationEmbeddingDecomposition r k σ).1 = permutationSelectedEmbedding r k σ := by
  rfl

/-- Exactly k coordinates remain after selecting an ordered injective r-tuple. -/
theorem selected_complement_card (r k : ℕ) (e : Fin r ↪ Fin (r + k)) :
    Fintype.card ↥(Set.range e)ᶜ = k := by
  classical
  rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]
  exact Nat.add_sub_cancel_left r k

/-- The actual spectator fiber has k! elements, including k=0. -/
theorem spectator_embedding_card (r k : ℕ) (e : Fin r ↪ Fin (r + k)) :
    Fintype.card (Fin k ↪ ↥(Set.range e)ᶜ) = k.factorial := by
  classical
  rw [Fintype.card_embedding_eq, selected_complement_card, Fintype.card_fin,
    Nat.descFactorial_self]

/-- Literal finite-sum fiber identity. Each selected ordered r-tuple occurs
exactly k! times in the output permutation sum. No property of a target operator
or of its kernel is assumed. -/
theorem sum_permutations_selected_embedding {E : Type*} [AddCommMonoid E]
    (r k : ℕ) (F : (Fin r ↪ Fin (r + k)) → E) :
    (∑ σ : Equiv.Perm (Fin (r + k)), F (permutationSelectedEmbedding r k σ)) =
      k.factorial • ∑ e : Fin r ↪ Fin (r + k), F e := by
  classical
  calc
    _ = ∑ z : Σ e : Fin r ↪ Fin (r + k), Fin k ↪ ↥(Set.range e)ᶜ, F z.1 := by
      apply Fintype.sum_equiv (permutationEmbeddingDecomposition r k)
      intro σ
      rw [permutationEmbeddingDecomposition_selected]
    _ = ∑ e : Fin r ↪ Fin (r + k),
        ∑ _ : Fin k ↪ ↥(Set.range e)ᶜ, F e := Fintype.sum_sigma _
    _ = ∑ e : Fin r ↪ Fin (r + k), k.factorial • F e := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_const, Finset.card_univ, spectator_embedding_card]
    _ = k.factorial • ∑ e : Fin r ↪ Fin (r + k), F e := by
      rw [Finset.smul_sum]

/-- The source falling factorial cancels the normalized output average exactly.
The scalar is (r+k)_r, the denominator is the actual permutation cardinality,
and the surviving sum is over ordered distinct selected coordinates. -/
theorem fallingFactorial_smul_permutation_average
    {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (r k : ℕ) (F : (Fin r ↪ Fin (r + k)) → E) :
    ((r + k).descFactorial r : ℂ) •
      ((Fintype.card (Equiv.Perm (Fin (r + k))) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (r + k)), F (permutationSelectedEmbedding r k σ)) =
      ∑ e : Fin r ↪ Fin (r + k), F e := by
  rw [sum_permutations_selected_embedding, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  have hfac : (k.factorial : ℂ) * ((r + k).descFactorial r : ℂ) =
      ((r + k).factorial : ℂ) := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_right r k)
    have hsub : r + k - r = k := Nat.add_sub_cancel_left r k
    rw [hsub] at h
    exact_mod_cast h
  have hne : ((r + k).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (r + k)
  have hscalar : ((r + k).descFactorial r : ℂ) *
      (((r + k).factorial : ℂ)⁻¹ * (k.factorial : ℂ)) = 1 := by
    calc
      _ = ((k.factorial : ℂ) * ((r + k).descFactorial r : ℂ)) *
          ((r + k).factorial : ℂ)⁻¹ := by ring
      _ = ((r + k).factorial : ℂ) * ((r + k).factorial : ℂ)⁻¹ := by rw [hfac]
      _ = 1 := mul_inv_cancel₀ hne
  rw [mul_assoc, hscalar, one_smul]

end LiebLiniger.FixedPeriod.Quantum


/-! The source ordered-kernel support retains one increasing selected order
for each subset. The support restriction is written as a literal indicator,
so no property of an unfinished kernel or operator is postulated. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- The literal fiber of the selected-coordinate restriction has exactly k!
permutations. This is a consequence of the genuine finite-sum reindexing,
not an assumed normalizing coefficient. -/
theorem permutationSelectedEmbedding_fiber_card (r k : ℕ)
    (e : Fin r ↪ Fin (r + k)) :
    Fintype.card {σ : Equiv.Perm (Fin (r + k)) //
      permutationSelectedEmbedding r k σ = e} = k.factorial := by
  classical
  have hs := sum_permutations_selected_embedding r k
    (fun e' => if e' = e then (1 : ℕ) else 0)
  have hc : Fintype.card {σ : Equiv.Perm (Fin (r + k)) //
      permutationSelectedEmbedding r k σ = e} =
      ∑ σ : Equiv.Perm (Fin (r + k)),
        if permutationSelectedEmbedding r k σ = e then (1 : ℕ) else 0 := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← hc] at hs
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Nat.nsmul_eq_mul, mul_one] using hs


/-- Strictly increasing injective coordinate families are exactly order embeddings. -/
def increasingEmbeddingEquiv (r n : ℕ) :
    {e : Fin r ↪ Fin n // StrictMono e} ≃ (Fin r ↪o Fin n) where
  toFun e := OrderEmbedding.ofStrictMono e.1 e.2
  invFun e := ⟨e.toEmbedding, e.strictMono⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    rfl
  right_inv e := by
    apply RelEmbedding.ext
    intro i
    rfl

/-- Summing an ordered-support integrand over every ordered distinct coordinate
family leaves precisely one term for each increasing family. -/
theorem sum_increasing_selected_embeddings {E : Type*} [AddCommMonoid E]
    (r n : ℕ) (F : (Fin r ↪ Fin n) → E) :
    (∑ e : Fin r ↪ Fin n, if StrictMono e then F e else 0) =
      ∑ e : Fin r ↪o Fin n, F e.toEmbedding := by
  classical
  calc
    _ = ∑ e : {e : Fin r ↪ Fin n // StrictMono e}, F e.1 := by
      rw [← Finset.sum_filter]
      apply Finset.sum_subtype
      intro e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    _ = ∑ e : Fin r ↪o Fin n, F e.toEmbedding := by
      apply Fintype.sum_equiv (increasingEmbeddingEquiv r n)
      intro e
      rfl

/-- Increasing selected families are the actual r-element subsets, enumerated
in their unique increasing order; the coefficient on each subset is one. -/
theorem sum_increasing_selected_subsets {E : Type*} [AddCommMonoid E]
    (r n : ℕ) (F : (Fin r ↪ Fin n) → E) :
    (∑ e : Fin r ↪ Fin n, if StrictMono e then F e else 0) =
      ∑ s : Set.powersetCard (Fin n) r,
        F (s.val.orderEmbOfFin s.property).toEmbedding := by
  classical
  rw [sum_increasing_selected_embeddings]
  exact (Equiv.sum_comp
    (Set.powersetCard.ofFinEmbEquiv (n := r) (I := Fin n)).symm
    (fun e : Fin r ↪o Fin n => F e.toEmbedding)).symm

/-- Exact source normalization and support collapse, in one identity. The
falling factorial times the output permutation average is the sum over actual
r-element coordinate subsets, with no r! or inverse-r! factor. This includes
r=0 (the unique empty subset) and k=0 (no spectators). -/
theorem fallingFactorial_smul_ordered_permutation_average
    {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (r k : ℕ) (F : (Fin r ↪ Fin (r + k)) → E) :
    ((r + k).descFactorial r : ℂ) •
      ((Fintype.card (Equiv.Perm (Fin (r + k))) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (r + k)),
          if StrictMono (permutationSelectedEmbedding r k σ) then
            F (permutationSelectedEmbedding r k σ) else 0) =
      ∑ s : Set.powersetCard (Fin (r + k)) r,
        F (s.val.orderEmbOfFin s.property).toEmbedding := by
  classical
  exact (fallingFactorial_smul_permutation_average r k
    (fun e => if StrictMono e then F e else 0)).trans
      (sum_increasing_selected_subsets r (r + k) F)

end LiebLiniger.FixedPeriod.Quantum


/-! The literal A/D ordering indicators realize the increasing-support premise
without an assumed kernel or operator property. These pointwise identities do
not yet identify an L² tensor extension with a coordinate-replacement integral. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- The actual A interlacing support forces increasing output coordinates. -/
theorem transferOrderingA_strictMono_output {L : ℝ} {r : ℕ}
    {z : TransferCoordinate r × TransferCoordinate r}
    (hz : z ∈ transferOrderingA L r) : StrictMono z.1 := by
  intro i j hij
  exact (hz.2 i j hij).trans (hz.1 j).2.1

/-- The actual D interlacing support also forces increasing output coordinates. -/
theorem transferOrderingD_strictMono_output {L : ℝ} {r : ℕ}
    {z : TransferCoordinate r × TransferCoordinate r}
    (hz : z ∈ transferOrderingD L r) : StrictMono z.1 := by
  intro i j hij
  exact ((hz.1 i).2.1).trans (hz.2 i j hij)

/-- On the increasing n-coordinate chamber, a nonincreasing selected order is
outside the literal A support. No condition on spectral parameter or period
is needed for this support fact. -/
theorem transferKernelA_selected_eq_zero {L : ℝ} (ζ : ℂ) {r n : ℕ}
    (x : Fin n → ℝ) (hx : StrictMono x) (y : TransferCoordinate r)
    (e : Fin r ↪ Fin n) (he : ¬ StrictMono e) :
    transferKernelA L ζ r (x ∘ e, y) = 0 := by
  apply Set.indicator_of_notMem
  intro hz
  apply he
  intro i j hij
  exact hx.lt_iff_lt.mp (transferOrderingA_strictMono_output hz hij)

/-- The D support has the same unique increasing selected order. -/
theorem transferKernelD_selected_eq_zero {L : ℝ} (ζ : ℂ) {r n : ℕ}
    (x : Fin n → ℝ) (hx : StrictMono x) (y : TransferCoordinate r)
    (e : Fin r ↪ Fin n) (he : ¬ StrictMono e) :
    transferKernelD L ζ r (x ∘ e, y) = 0 := by
  apply Set.indicator_of_notMem
  intro hz
  apply he
  intro i j hij
  exact hx.lt_iff_lt.mp (transferOrderingD_strictMono_output hz hij)

/-- Actual unsymmetrized A kernel times any selected-family integrand: the
falling-factorial-normalized output average is precisely a subset sum with
coefficient one. The integrand may subsequently be a proved symmetric
coordinate-replacement wavefunction; no such realization is assumed here. -/
theorem transferKernelA_ordered_output_average (L : ℝ) (ζ : ℂ) (r k : ℕ)
    (x : Fin (r + k) → ℝ) (hx : StrictMono x) (y : TransferCoordinate r)
    (G : (Fin r ↪ Fin (r + k)) → ℂ) :
    ((r + k).descFactorial r : ℂ) •
      ((Fintype.card (Equiv.Perm (Fin (r + k))) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (r + k)),
          transferKernelA L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
            G (permutationSelectedEmbedding r k σ)) =
      ∑ s : Set.powersetCard (Fin (r + k)) r,
        transferKernelA L ζ r (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
          G (s.val.orderEmbOfFin s.property).toEmbedding := by
  classical
  have hf (e : Fin r ↪ Fin (r + k)) :
      transferKernelA L ζ r (x ∘ e, y) * G e =
        if StrictMono e then transferKernelA L ζ r (x ∘ e, y) * G e else 0 := by
    by_cases he : StrictMono e
    · rw [if_pos he]
    · rw [if_neg he, transferKernelA_selected_eq_zero ζ x hx y e he, zero_mul]
  have hsum : (∑ σ : Equiv.Perm (Fin (r + k)),
      transferKernelA L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
        G (permutationSelectedEmbedding r k σ)) =
      ∑ σ : Equiv.Perm (Fin (r + k)),
        if StrictMono (permutationSelectedEmbedding r k σ) then
          transferKernelA L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
            G (permutationSelectedEmbedding r k σ) else 0 := by
    apply Finset.sum_congr rfl
    intro σ hσ
    exact hf (permutationSelectedEmbedding r k σ)
  rw [hsum]
  exact fallingFactorial_smul_ordered_permutation_average r k
    (fun e => transferKernelA L ζ r (x ∘ e, y) * G e)

/-- The identical normalization for the actual D contribution, with no
additional r! or inverse-r! factor. -/
theorem transferKernelD_ordered_output_average (L : ℝ) (ζ : ℂ) (r k : ℕ)
    (x : Fin (r + k) → ℝ) (hx : StrictMono x) (y : TransferCoordinate r)
    (G : (Fin r ↪ Fin (r + k)) → ℂ) :
    ((r + k).descFactorial r : ℂ) •
      ((Fintype.card (Equiv.Perm (Fin (r + k))) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (r + k)),
          transferKernelD L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
            G (permutationSelectedEmbedding r k σ)) =
      ∑ s : Set.powersetCard (Fin (r + k)) r,
        transferKernelD L ζ r (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
          G (s.val.orderEmbOfFin s.property).toEmbedding := by
  classical
  have hf (e : Fin r ↪ Fin (r + k)) :
      transferKernelD L ζ r (x ∘ e, y) * G e =
        if StrictMono e then transferKernelD L ζ r (x ∘ e, y) * G e else 0 := by
    by_cases he : StrictMono e
    · rw [if_pos he]
    · rw [if_neg he, transferKernelD_selected_eq_zero ζ x hx y e he, zero_mul]
  have hsum : (∑ σ : Equiv.Perm (Fin (r + k)),
      transferKernelD L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
        G (permutationSelectedEmbedding r k σ)) =
      ∑ σ : Equiv.Perm (Fin (r + k)),
        if StrictMono (permutationSelectedEmbedding r k σ) then
          transferKernelD L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
            G (permutationSelectedEmbedding r k σ) else 0 := by
    apply Finset.sum_congr rfl
    intro σ hσ
    exact hf (permutationSelectedEmbedding r k σ)
  rw [hsum]
  exact fallingFactorial_smul_ordered_permutation_average r k
    (fun e => transferKernelD L ζ r (x ∘ e, y) * G e)

end LiebLiniger.FixedPeriod.Quantum


/-! Literal replacement of exactly the selected coordinates. The raw symmetric
wavefunction lemma is algebraic; no statement about L² null-set slices follows
from it without a separate product-measure/Fubini argument. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- Replace the coordinates selected by e by y, retaining every other x-coordinate.
The injectivity of e makes Function.extend mathematically meaningful. -/
def selectedCoordinateReplacement {X : Type*} {r n : ℕ}
    (e : Fin r ↪ Fin n) (x : Fin n → X) (y : Fin r → X) : Fin n → X :=
  Function.extend e y x

@[simp] theorem selectedCoordinateReplacement_selected {X : Type*} {r n : ℕ}
    (e : Fin r ↪ Fin n) (x : Fin n → X) (y : Fin r → X) (i : Fin r) :
    selectedCoordinateReplacement e x y (e i) = y i :=
  e.injective.extend_apply y x i

/-- Every spectator coordinate is unchanged. -/
theorem selectedCoordinateReplacement_unselected {X : Type*} {r n : ℕ}
    (e : Fin r ↪ Fin n) (x : Fin n → X) (y : Fin r → X) (j : Fin n)
    (hj : ¬ ∃ i, e i = j) : selectedCoordinateReplacement e x y j = x j :=
  Function.extend_apply' y x j hj

/-- A full output permutation turns the replacement into the literal selected
first block y and its original spectator block. No coordinate is discarded. -/
theorem selectedCoordinateReplacement_comp_permutation {X : Type*}
    (r k : ℕ) (σ : Equiv.Perm (Fin (r + k)))
    (x : Fin (r + k) → X) (y : Fin r → X) :
    selectedCoordinateReplacement (permutationSelectedEmbedding r k σ) x y ∘ σ =
      Fin.append y (fun j : Fin k => x (σ (Fin.natAdd r j))) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · rw [Fin.append_left]
    change selectedCoordinateReplacement (permutationSelectedEmbedding r k σ) x y
      (permutationSelectedEmbedding r k σ a) = y a
    exact selectedCoordinateReplacement_selected _ _ _ _
  · rw [Fin.append_right]
    apply selectedCoordinateReplacement_unselected
    rintro ⟨a, ha⟩
    have h := σ.injective ha
    have hbad : (Sum.inl a : Fin r ⊕ Fin k) = Sum.inr b :=
      (finSumFinEquiv : Fin r ⊕ Fin k ≃ Fin (r + k)).injective h
    cases hbad

/-- Symmetry removes the spectator ordering in the literal raw wavefunction.
This is the exact algebraic step needed before the analytic coordinate action. -/
theorem symmetric_wavefunction_selected_replacement {X E : Type*}
    (r k : ℕ) (ψ : (Fin (r + k) → X) → E)
    (hψ : ∀ (σ : Equiv.Perm (Fin (r + k))) (z : Fin (r + k) → X),
      ψ (z ∘ σ) = ψ z)
    (σ : Equiv.Perm (Fin (r + k))) (x : Fin (r + k) → X) (y : Fin r → X) :
    ψ (Fin.append y (fun j : Fin k => x (σ (Fin.natAdd r j)))) =
      ψ (selectedCoordinateReplacement (permutationSelectedEmbedding r k σ) x y) := by
  have hcoords := selectedCoordinateReplacement_comp_permutation r k σ x y
  exact (congrArg ψ hcoords).symm.trans (hψ σ _)

/-- Literal A integrand of a symmetric wavefunction: spectator permutations
collapse and the genuine falling-factorial output average is the increasing
subset sum. This is a pointwise finite identity before any integral or L²
representative is used. -/
theorem transferKernelA_symmetric_wavefunction_output_average
    (L : ℝ) (ζ : ℂ) (r k : ℕ)
    (ψ : (Fin (r + k) → ℝ) → ℂ)
    (hψ : ∀ (σ : Equiv.Perm (Fin (r + k))) (z : Fin (r + k) → ℝ),
      ψ (z ∘ σ) = ψ z)
    (x : Fin (r + k) → ℝ) (hx : StrictMono x) (y : TransferCoordinate r) :
    ((r + k).descFactorial r : ℂ) •
      ((Fintype.card (Equiv.Perm (Fin (r + k))) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (r + k)),
          transferKernelA L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
            ψ (Fin.append y (fun j : Fin k => x (σ (Fin.natAdd r j))))) =
      ∑ s : Set.powersetCard (Fin (r + k)) r,
        transferKernelA L ζ r (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
          ψ (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y) := by
  classical
  have hsum : (∑ σ : Equiv.Perm (Fin (r + k)),
      transferKernelA L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
        ψ (Fin.append y (fun j : Fin k => x (σ (Fin.natAdd r j))))) =
      ∑ σ : Equiv.Perm (Fin (r + k)),
        transferKernelA L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
          ψ (selectedCoordinateReplacement (permutationSelectedEmbedding r k σ) x y) := by
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [symmetric_wavefunction_selected_replacement r k ψ hψ σ x y]
  rw [hsum]
  exact transferKernelA_ordered_output_average L ζ r k x hx y
    (fun e => ψ (selectedCoordinateReplacement e x y))

/-- The same literal coordinate-replacement identity for the D integrand. -/
theorem transferKernelD_symmetric_wavefunction_output_average
    (L : ℝ) (ζ : ℂ) (r k : ℕ)
    (ψ : (Fin (r + k) → ℝ) → ℂ)
    (hψ : ∀ (σ : Equiv.Perm (Fin (r + k))) (z : Fin (r + k) → ℝ),
      ψ (z ∘ σ) = ψ z)
    (x : Fin (r + k) → ℝ) (hx : StrictMono x) (y : TransferCoordinate r) :
    ((r + k).descFactorial r : ℂ) •
      ((Fintype.card (Equiv.Perm (Fin (r + k))) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (r + k)),
          transferKernelD L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
            ψ (Fin.append y (fun j : Fin k => x (σ (Fin.natAdd r j))))) =
      ∑ s : Set.powersetCard (Fin (r + k)) r,
        transferKernelD L ζ r (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
          ψ (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y) := by
  classical
  have hsum : (∑ σ : Equiv.Perm (Fin (r + k)),
      transferKernelD L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
        ψ (Fin.append y (fun j : Fin k => x (σ (Fin.natAdd r j))))) =
      ∑ σ : Equiv.Perm (Fin (r + k)),
        transferKernelD L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
          ψ (selectedCoordinateReplacement (permutationSelectedEmbedding r k σ) x y) := by
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [symmetric_wavefunction_selected_replacement r k ψ hψ σ x y]
  rw [hsum]
  exact transferKernelD_ordered_output_average L ζ r k x hx y
    (fun e => ψ (selectedCoordinateReplacement e x y))

end LiebLiniger.FixedPeriod.Quantum


/-! A genuine globally symmetric representative of the existing L² sector.
Finite averaging changes no a.e. class. This does not justify substitution of
an arbitrary null-set representative along a slice; that remains a separate
coordinate-action/Fubini obligation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- The finite permutation average of a raw wavefunction, on every coordinate. -/
def rawSymmetricRepresentative {X : Type*} (n : ℕ)
    (ψ : (Fin n → X) → ℂ) (z : Fin n → X) : ℂ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin n), ψ (z ∘ σ)

/-- The constructed raw average is invariant under every coordinate permutation. -/
theorem rawSymmetricRepresentative_permutation {X : Type*} (n : ℕ)
    (ψ : (Fin n → X) → ℂ) (τ : Equiv.Perm (Fin n)) (z : Fin n → X) :
    rawSymmetricRepresentative n ψ (z ∘ τ) = rawSymmetricRepresentative n ψ z := by
  unfold rawSymmetricRepresentative
  apply congrArg (fun w : ℂ => (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ * w)
  have hcomp (σ : Equiv.Perm (Fin n)) : (z ∘ τ) ∘ σ = z ∘ (τ * σ) := by
    funext i
    rfl
  simp_rw [hcomp]
  exact Function.Bijective.sum_comp (Group.mulLeft_bijective τ)
    (fun σ : Equiv.Perm (Fin n) => ψ (z ∘ σ))

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- An actual L² vector's raw average represents its actual orthogonal projection. -/
theorem rawSymmetricRepresentative_ae (n : ℕ) (f : ProductL2 μ (Fin n)) :
    rawSymmetricRepresentative n f =ᵐ[Measure.pi fun _ : Fin n => μ]
      (symmetrizeL2 μ f : ProductL2 μ (Fin n)) := by
  classical
  have hp : ∀ᵐ z ∂(Measure.pi fun _ : Fin n => μ),
      ∀ σ : Equiv.Perm (Fin n), (permutationL2 μ σ f) z = f (z ∘ σ) := by
    apply Filter.eventually_all.mpr
    intro σ
    filter_upwards [Lp.coeFn_compMeasurePreserving f
      (coordinatePermutation_measurePreserving μ σ)] with z hz
    exact hz.trans (congrArg f (funext (fun i => coordinatePermutation_apply σ z i)))
  have hs := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ => (permutationL2 μ σ f : ProductL2 μ (Fin n)))
  have hc := Lp.coeFn_smul
    ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹)
    (∑ σ : Equiv.Perm (Fin n), (permutationL2 μ σ f : ProductL2 μ (Fin n)))
  rw [symmetrizeL2_apply]
  filter_upwards [hp, hs, hc] with z hz hsz hcz
  dsimp only [Pi.smul_apply, smul_eq_mul] at hcz
  unfold rawSymmetricRepresentative
  rw [hcz, hsz]
  apply congrArg (fun w : ℂ => (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ * w)
  apply Finset.sum_congr rfl
  intro σ hσ
  exact (hz σ).symm

/-- Globally symmetric raw representative of the SAME completed symmetric vector. -/
def symmetricSectorRepresentative (n : ℕ) (f : SymmetricSector μ n) :
    (Fin n → X) → ℂ := rawSymmetricRepresentative n (f : ProductL2 μ (Fin n))

theorem symmetricSectorRepresentative_ae (n : ℕ) (f : SymmetricSector μ n) :
    symmetricSectorRepresentative μ n f =ᵐ[Measure.pi fun _ : Fin n => μ]
      (f : ProductL2 μ (Fin n)) := by
  have h := rawSymmetricRepresentative_ae μ n (f : ProductL2 μ (Fin n))
  rw [symmetricSector_fixed] at h
  exact h

theorem symmetricSectorRepresentative_permutation (n : ℕ) (f : SymmetricSector μ n)
    (σ : Equiv.Perm (Fin n)) (z : Fin n → X) :
    symmetricSectorRepresentative μ n f (z ∘ σ) = symmetricSectorRepresentative μ n f z :=
  rawSymmetricRepresentative_permutation n (f : ProductL2 μ (Fin n)) σ z

/-- The representative has actual L² integrability, inherited through the proved a.e. equality. -/
theorem symmetricSectorRepresentative_memLp (n : ℕ) (f : SymmetricSector μ n) :
    MemLp (symmetricSectorRepresentative μ n f) 2 (Measure.pi fun _ : Fin n => μ) :=
  (memLp_congr_ae (symmetricSectorRepresentative_ae μ n f)).2
    (Lp.memLp (f : ProductL2 μ (Fin n)))

/-- The actual circle-sector vector transported by the approved physical
length-measure isometry, with a globally symmetric representative. -/
def physicalTransferWavefunction (L : ℝ) [Fact (0 < L)] (n : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) n) : (Fin n → ℝ) → ℂ :=
  symmetricSectorRepresentative (transferIntervalMeasure L) n
    (circleIntervalSymmetricSectorEquiv L n f)

/-- No new wavefunction or finite-dimensional surrogate is introduced: this
represents exactly the approved circle-to-interval transported sector vector. -/
theorem physicalTransferWavefunction_ae (L : ℝ) [Fact (0 < L)] (n : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) n) :
    physicalTransferWavefunction L n f =ᵐ[transferCoordinateMeasure L n]
      (circleIntervalSymmetricSectorEquiv L n f : ProductL2 (transferIntervalMeasure L) (Fin n)) :=
  symmetricSectorRepresentative_ae (transferIntervalMeasure L) n _

/-- Q1-013 actual-carrier A integrand identity: the SAME physical symmetric
sector vector realizes symmetry, so no symmetry/expansion hypothesis is added. -/
theorem physical_transferKernelA_output_average (L : ℝ) [Fact (0 < L)]
    (ζ : ℂ) (r k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) (r + k))
    (x : Fin (r + k) → ℝ) (hx : StrictMono x) (y : TransferCoordinate r) :
    ((r + k).descFactorial r : ℂ) •
      ((Fintype.card (Equiv.Perm (Fin (r + k))) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (r + k)),
          transferKernelA L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
            physicalTransferWavefunction L (r + k) f
              (Fin.append y (fun j : Fin k => x (σ (Fin.natAdd r j))))) =
      ∑ s : Set.powersetCard (Fin (r + k)) r,
        transferKernelA L ζ r (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
          physicalTransferWavefunction L (r + k) f
            (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y) := by
  exact transferKernelA_symmetric_wavefunction_output_average L ζ r k
    (physicalTransferWavefunction L (r + k) f)
    (fun σ z => symmetricSectorRepresentative_permutation (transferIntervalMeasure L) (r + k)
      (circleIntervalSymmetricSectorEquiv L (r + k) f) σ z) x hx y

/-- Q1-013 actual-carrier D identity with the same physical vector and the
same coefficient-one subset normalization, including the empty block cases. -/
theorem physical_transferKernelD_output_average (L : ℝ) [Fact (0 < L)]
    (ζ : ℂ) (r k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) (r + k))
    (x : Fin (r + k) → ℝ) (hx : StrictMono x) (y : TransferCoordinate r) :
    ((r + k).descFactorial r : ℂ) •
      ((Fintype.card (Equiv.Perm (Fin (r + k))) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (r + k)),
          transferKernelD L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
            physicalTransferWavefunction L (r + k) f
              (Fin.append y (fun j : Fin k => x (σ (Fin.natAdd r j))))) =
      ∑ s : Set.powersetCard (Fin (r + k)) r,
        transferKernelD L ζ r (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
          physicalTransferWavefunction L (r + k) f
            (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y) := by
  exact transferKernelD_symmetric_wavefunction_output_average L ζ r k
    (physicalTransferWavefunction L (r + k) f)
    (fun σ z => symmetricSectorRepresentative_permutation (transferIntervalMeasure L) (r + k)
      (circleIntervalSymmetricSectorEquiv L (r + k) f) σ z) x hx y

end LiebLiniger.FixedPeriod.Quantum
namespace LiebLiniger.FixedPeriod.Quantum

/-- The scalar in the ACTUAL checked Wick-sector definition is exactly the
source falling-factorial scalar. No coefficient is defined to equal one. -/
theorem wick_ordered_subset_source_scalar
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    [IsFiniteMeasure μ] (ε : ℝ) (r k : ℕ)
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) :
    wickSectorAdded μ ε A k =
      ((ε : ℂ) ^ r * ((r + k).descFactorial r : ℂ)) • unscaledWickAdded μ A k := by
  unfold wickSectorAdded
  rw [LLFPSectorCandidate.wickCoefficient_number ε r (r + k) (Nat.le_add_right r k)]
  push_cast
  rfl

/-- Input symmetrization changes no pairing with the SAME complete symmetric
input. This uses the genuine orthogonal output/input average, not pointwise
symmetry supplied as a new model hypothesis. -/
theorem wick_ordered_subset_input_pairing
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (r : ℕ) (f : SymmetricSector μ r) (g : ProductL2 μ (Fin r)) :
    inner ℂ (f : ProductL2 μ (Fin r)) (symmetrizeL2 μ g) =
      inner ℂ (f : ProductL2 μ (Fin r)) g := by
  have h := symmetrizeL2_isSymmetric (ι := Fin r) μ
    (f : ProductL2 μ (Fin r)) g
  exact h.symm.trans
    (congrArg (fun v : ProductL2 μ (Fin r) => inner ℂ v g)
      (symmetricSector_fixed μ r f))

/-- WHOLE Q1-013 A coefficient contract. The coefficient of the actual
Wick-sector definition multiplies its literal normalized output permutation
average. Actual KA support and the globally symmetric representative of the
SAME physical input leave exactly one term per increasing subset. Includes
r=0, k=0 and the vacuum; no division by epsilon is used. -/
theorem wick_ordered_subset_coefficient_A (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (ζ : ℂ) (r k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) (r + k))
    (x : Fin (r + k) → ℝ) (hx : StrictMono x) (y : TransferCoordinate r) :
    (LLFPSectorCandidate.wickCoefficient ε r r (r + k) : ℂ) •
      ((Fintype.card (Equiv.Perm (Fin (r + k))) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (r + k)),
          transferKernelA L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
            physicalTransferWavefunction L (r + k) f
              (Fin.append y (fun j : Fin k => x (σ (Fin.natAdd r j))))) =
      (ε : ℂ) ^ r *
        ∑ s : Set.powersetCard (Fin (r + k)) r,
          transferKernelA L ζ r (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
            physicalTransferWavefunction L (r + k) f
              (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y) := by
  have hc : (LLFPSectorCandidate.wickCoefficient ε r r (r + k) : ℂ) =
      (ε : ℂ) ^ r * ((r + k).descFactorial r : ℂ) := by
    rw [LLFPSectorCandidate.wickCoefficient_number ε r (r + k) (Nat.le_add_right r k)]
    push_cast
    rfl
  rw [hc, mul_smul, physical_transferKernelA_output_average L ζ r k f x hx y]
  rfl

/-- WHOLE Q1-013 D coefficient contract, with the SAME Wick normalization and
physical input. The source's D terminal interval and positive phase remain
inside the independently defined literal transferKernelD. -/
theorem wick_ordered_subset_coefficient_D (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (ζ : ℂ) (r k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) (r + k))
    (x : Fin (r + k) → ℝ) (hx : StrictMono x) (y : TransferCoordinate r) :
    (LLFPSectorCandidate.wickCoefficient ε r r (r + k) : ℂ) •
      ((Fintype.card (Equiv.Perm (Fin (r + k))) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (r + k)),
          transferKernelD L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
            physicalTransferWavefunction L (r + k) f
              (Fin.append y (fun j : Fin k => x (σ (Fin.natAdd r j))))) =
      (ε : ℂ) ^ r *
        ∑ s : Set.powersetCard (Fin (r + k)) r,
          transferKernelD L ζ r (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
            physicalTransferWavefunction L (r + k) f
              (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y) := by
  have hc : (LLFPSectorCandidate.wickCoefficient ε r r (r + k) : ℂ) =
      (ε : ℂ) ^ r * ((r + k).descFactorial r : ℂ) := by
    rw [LLFPSectorCandidate.wickCoefficient_number ε r (r + k) (Nat.le_add_right r k)]
    push_cast
    rfl
  rw [hc, mul_smul, physical_transferKernelD_output_average L ζ r k f x hx y]
  rfl

end LiebLiniger.FixedPeriod.Quantum
