import NlsGge.InfiniteVolume.Hierarchy.TemporalMixedRegularity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.List.Perm.Basic

/-!
# Coordinate words and the approved mixed time derivatives

The conversion uses real second-derivative symmetry for smooth functions.
It does not assume real analyticity or any evolution equation.
-/
set_option autoImplicit false
noncomputable section
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
open CP7HI09Probe

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Successive directional derivatives, with the leftmost letter outermost. -/
def wordDerivative (v : ι → E) (w : List ι) (f : E → F) : E → F :=
  w.foldr (fun j g => fun t => fderiv ℝ g t (v j)) f

theorem contDiff_wordDerivative (v : ι → E) (w : List ι) {f : E → F}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (wordDerivative v w f) := by
  induction w with
  | nil => exact hf
  | cons j w ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Each actual ordered word is the corresponding multilinear derivative. -/
theorem wordDerivative_eq_iteratedFDeriv (v : ι → E) (w : List ι)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (t : E) :
    wordDerivative v w f t =
      iteratedFDeriv ℝ w.length f t (fun i => v (w.get i)) := by
  induction w generalizing t with
  | nil => rfl
  | cons j w ih =>
    have he : wordDerivative v w f =
        fun y => iteratedFDeriv ℝ w.length f y (fun i => v (w.get i)) :=
      funext ih
    change fderiv ℝ (wordDerivative v w f) t (v j) = _
    rw [he]
    have h := (hf.differentiable_iteratedFDeriv
      (m := w.length) (by exact_mod_cast WithTop.coe_lt_top w.length) t).iteratedFDeriv_succ_apply_left'
        (m := fun i : Fin (w.length + 1) => v ((j :: w).get i))
    simpa only [List.length_cons, List.get_eq_getElem, List.getElem_cons_zero,
      Fin.val_zero, Fin.tail_def, Function.comp_def, Fin.val_succ,
      List.getElem_cons_succ] using h.symm

/-- Smooth real directional derivatives commute, without analyticity. -/
theorem directional_derivatives_commute {f : E → F} (hf : ContDiff ℝ ∞ f)
    (v w : E) :
    (fun t => fderiv ℝ (fun y => fderiv ℝ f y w) t v) =
      (fun t => fderiv ℝ (fun y => fderiv ℝ f y v) t w) := by
  funext t
  have hs := (hf.contDiffAt (x := t)).isSymmSndFDerivAt (by simp)
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) t
  simpa [fderiv_clm_apply hd (differentiableAt_const _)] using hs v w


/-- Reordering a finite word leaves its value unchanged on smooth functions. -/
theorem wordDerivative_perm (v : ι → E) {w z : List ι} (h : w.Perm z)
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    wordDerivative v w f = wordDerivative v z f := by
  induction h with
  | nil => rfl
  | cons j h ih =>
    change (fun t => fderiv ℝ (wordDerivative v _ f) t (v j)) = _
    rw [ih]
    rfl
  | swap j k w =>
    exact directional_derivatives_commute (contDiff_wordDerivative v w hf) _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A block of repeated letters is the corresponding iterate. -/
theorem wordDerivative_replicate (v : ι → E) (j : ι) (r : ℕ) (f : E → F) :
    wordDerivative v (List.replicate r j) f =
      ((fun g : E → F => fun t => fderiv ℝ g t (v j))^[r]) f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ, wordDerivative, List.foldr_cons,
      Function.iterate_succ_apply']
    exact congrArg (fun g : E → F => fun t => fderiv ℝ g t (v j)) ih

/-- Flattening the blocks gives exactly the specified ordered mixed partial. -/
theorem wordDerivative_blocks (v : ι → E) (α : ι → ℕ) (l : List ι) (f : E → F) :
    wordDerivative v (l.flatMap (fun j => List.replicate (α j) j)) f =
      l.foldr (fun j g =>
        ((fun h : E → F => fun t => fderiv ℝ h t (v j))^[α j]) g) f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.flatMap_cons, wordDerivative, List.foldr_append, List.foldr_cons]
    change wordDerivative v (List.replicate (α j) j)
      (wordDerivative v (l.flatMap (fun j => List.replicate (α j) j)) f) = _
    rw [wordDerivative_replicate, ih]

/-- The literal sorted block word for the approved multi-index convention. -/
def mixedTimeWord {S : Finset ℕ} (α : S → ℕ) : List S :=
  ((Finset.univ : Finset S).sort (fun a b => (a : ℕ) ≤ (b : ℕ))).flatMap
    (fun j => List.replicate (α j) j)

theorem mixedTimeDerivative_eq_word {S : Finset ℕ} (α : S → ℕ)
    (f : (S → ℝ) → ℂ) :
    mixedTimeDerivative α f = wordDerivative (fun j => Pi.single j 1)
      (mixedTimeWord α) f :=
  (wordDerivative_blocks (fun j => Pi.single j 1) α _ f).symm

/-- Counting the flattened blocks retains multiplicities exactly. -/
theorem count_word_blocks [BEq ι] [LawfulBEq ι] (α : ι → ℕ) (l : List ι) (j : ι) :
    (l.flatMap (fun k => List.replicate (α k) k)).count j = α j * l.count j := by
  classical
  induction l with
  | nil => simp
  | cons k l ih =>
    by_cases h : k = j
    · subst k
      simp [ih, Nat.mul_add, Nat.add_comm]
    · simp [List.count_replicate, h, ih]

/-- Every coordinate occurs in the sorted word exactly its prescribed number
of times, including coordinates with multiplicity zero. -/
theorem count_mixedTimeWord {S : Finset ℕ} (α : S → ℕ) (j : S) :
    (mixedTimeWord α).count j = α j := by
  change (List.flatMap (fun k => List.replicate (α k) k)
    ((Finset.univ : Finset S).sort (fun a b => (a : ℕ) ≤ (b : ℕ)))).count j = _
  rw [count_word_blocks α _ j,
    (Finset.sort_nodup (Finset.univ : Finset S)
      (fun a b => (a : ℕ) ≤ (b : ℕ))).count]
  simp


/-- A word and the canonical word of its count multi-index are permutations. -/
theorem mixedTimeWord_counts_perm {S : Finset ℕ} (w : List S) :
    (mixedTimeWord (fun j => w.count j)).Perm w := by
  apply List.perm_iff_count.mpr
  intro j
  exact count_mixedTimeWord _ j

/-- The source convention and an arbitrary finite ordered coordinate word
agree for smooth functions. No ordering or distinctness of the word is assumed. -/
theorem mixedTimeDerivative_counts_eq_word {S : Finset ℕ} (w : List S)
    {f : (S → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) :
    mixedTimeDerivative (fun j => w.count j) f =
      wordDerivative (fun j => Pi.single j 1) w f := by
  rw [mixedTimeDerivative_eq_word]
  exact wordDerivative_perm _ (mixedTimeWord_counts_perm w) hf

/-- This is the precise conversion used by the finite Hilbert-Sobolev sum. -/
theorem iteratedFDeriv_coordinate_word {S : Finset ℕ} {r : ℕ} (v : Fin r → S)
    {f : (S → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) (t : S → ℝ) :
    iteratedFDeriv ℝ r f t (fun i => Pi.single (v i) 1) =
      mixedTimeDerivative (fun j => (List.ofFn v).count j) f t := by
  rw [mixedTimeDerivative_counts_eq_word _ hf]
  have hword : ∀ (r : ℕ) (v : Fin r → S) (t : S → ℝ),
      wordDerivative (fun j => Pi.single j 1) (List.ofFn v) f t =
        iteratedFDeriv ℝ r f t (fun i => Pi.single (v i) 1) := by
    intro r
    induction r with
    | zero => intro v t; rfl
    | succ r ih =>
      intro v t
      rw [List.ofFn_succ]
      change fderiv ℝ (wordDerivative (fun j => Pi.single j 1)
        (List.ofFn (fun i => v i.succ)) f) t (Pi.single (v 0) 1) = _
      rw [show wordDerivative (fun j => Pi.single j 1)
        (List.ofFn (fun i => v i.succ)) f =
          fun y => iteratedFDeriv ℝ r f y (fun i => Pi.single (v i.succ) 1)
        from funext (ih _)]
      exact ((hf.differentiable_iteratedFDeriv
        (m := r) (by exact_mod_cast WithTop.coe_lt_top r) t).iteratedFDeriv_succ_apply_left'
            (m := fun i => Pi.single (v i) 1)).symm
  exact (hword r v t).symm


end NlsGge.InfiniteVolume.Hierarchy.TemporalSupport

