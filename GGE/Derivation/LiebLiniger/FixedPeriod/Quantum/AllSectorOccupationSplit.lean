import LiebLiniger.FixedPeriod.Quantum.IntrinsicCoherentResolution
import LiebLiniger.FixedPeriod.Quantum.Q2003NestedOccupationConcat

/-! Literal all-sector occupation splitting, on the actual realized-word
carrier. No finite-total-number restriction and no tensor factorization premise.
SOURCE ONLY / UNCOMPILED. -/
noncomputable section
namespace LiebLiniger.FixedPeriod.Quantum

/-- Restrict the literal source occupation numbers to the kept and added
coordinates; each sector count is their EARNED actual total. -/
def allModeOccupationSplit (d k : ℕ) (a : AllModeOccupation (d + k)) :
    AllModeOccupation d × AllModeOccupation k :=
  (⟨∑ i : Fin d, a.2.val (Fin.castAdd k i),
    ⟨fun i => a.2.val (Fin.castAdd k i), (exists_occupationWordCount_iff _).mpr rfl⟩⟩,
   ⟨∑ j : Fin k, a.2.val (Fin.natAdd d j),
    ⟨fun j => a.2.val (Fin.natAdd d j), (exists_occupationWordCount_iff _).mpr rfl⟩⟩)

/-- Actual normalized occupation concatenation, including independent kept
and added particle counts, without a fixed-N support cutoff. -/
def allModeOccupationConcat (d k : ℕ) (a : AllModeOccupation d × AllModeOccupation k) :
    AllModeOccupation (d + k) :=
  ⟨a.1.1 + a.2.1, nestedOccupationConcat a.1.2 a.2.2⟩

/-- The full source occupation carrier is literally the product of kept and
added source carriers. All empty dimensions and vacuum labels are retained. -/
def allModeOccupationSplitEquiv (d k : ℕ) :
    AllModeOccupation (d + k) ≃ AllModeOccupation d × AllModeOccupation k where
  toFun := allModeOccupationSplit d k
  invFun := allModeOccupationConcat d k
  left_inv := by
    intro a
    apply allModeOccupation_val_injective (d + k)
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change Fin.addCases (fun i : Fin d => a.2.val (Fin.castAdd k i))
          (fun j : Fin k => a.2.val (Fin.natAdd d j)) (Fin.castAdd k j) =
        a.2.val (Fin.castAdd k j)
      exact Fin.addCases_left j
    · change Fin.addCases (fun i : Fin d => a.2.val (Fin.castAdd k i))
          (fun j : Fin k => a.2.val (Fin.natAdd d j)) (Fin.natAdd d j) =
        a.2.val (Fin.natAdd d j)
      exact Fin.addCases_right j
  right_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · apply allModeOccupation_val_injective d
      funext i
      change Fin.addCases a.2.val b.2.val (Fin.castAdd k i) = a.2.val i
      exact Fin.addCases_left i
    · apply allModeOccupation_val_injective k
      funext j
      change Fin.addCases a.2.val b.2.val (Fin.natAdd d j) = b.2.val j
      exact Fin.addCases_right j

@[simp] theorem allModeOccupationSplitEquiv_symm (d k : ℕ)
    (a : AllModeOccupation d) (b : AllModeOccupation k) :
    (allModeOccupationSplitEquiv d k).symm (a, b) =
      ⟨a.1 + b.1, nestedOccupationConcat a.2 b.2⟩ := rfl

@[simp] theorem allModeOccupationSplitEquiv_head (d k : ℕ)
    (a : AllModeOccupation (d + k)) (i : Fin d) :
    ((allModeOccupationSplitEquiv d k a).1).2.val i = a.2.val (Fin.castAdd k i) := rfl

@[simp] theorem allModeOccupationSplitEquiv_tail (d k : ℕ)
    (a : AllModeOccupation (d + k)) (j : Fin k) :
    ((allModeOccupationSplitEquiv d k a).2).2.val j = a.2.val (Fin.natAdd d j) := rfl

end LiebLiniger.FixedPeriod.Quantum
end
