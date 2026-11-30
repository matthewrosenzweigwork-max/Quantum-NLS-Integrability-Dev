import Mathlib

/-!
# MO-15 adapters (A2, E1, list part): off-diagonal letters of a word and their ranks

Proof-internal helper of `thm:MO-15`.  For a list `l` of optional letters, `rankFrom s l` replaces
the `r`-th letter `some _` by `some (s + r)` (`none` stays `none`); `fill bs vs` is the left inverse.
-/

set_option autoImplicit false

namespace NlsGge.InfiniteVolume.PositiveEnergy
namespace OffDiag

variable {B : Type*}

/-- the off-diagonal letters of a word in order -/
def offs (l : List (Option B)) : List B := l.filterMap id

/-- ranks of the off-diagonal letters, starting at `s` -/
def rankFrom : ℕ → List (Option B) → List (Option ℕ)
  | _, [] => []
  | s, none :: l => none :: rankFrom s l
  | s, some _ :: l => some s :: rankFrom (s + 1) l

/-- put the off-diagonal letters `bs` back in the slots marked by ranks -/
def fill (bs : List B) (vs : List (Option ℕ)) : List (Option B) :=
  vs.map fun o => o.bind fun r => bs[r]?

theorem length_rankFrom (s : ℕ) (l : List (Option B)) : (rankFrom s l).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => cases a <;> simp [rankFrom, ih]

theorem filterMap_rankFrom (s : ℕ) (l : List (Option B)) :
    (rankFrom s l).filterMap id = List.range' s (offs l).length := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
      cases a with
      | none => simpa [rankFrom, offs] using ih s
      | some b => simp [rankFrom, offs] at ih ⊢; rw [ih, List.range'_succ]

theorem fill_rankFrom (l : List (Option B)) (pre : List B) :
    fill (pre ++ offs l) (rankFrom pre.length l) = l := by
  induction l generalizing pre with
  | nil => rfl
  | cons a l ih =>
      cases a with
      | none => simpa [rankFrom, fill, offs] using ih pre
      | some b =>
          have := ih (pre ++ [b])
          simp only [List.length_append, List.length_singleton, List.append_assoc,
            List.singleton_append] at this
          simp only [rankFrom, fill, offs, List.filterMap_cons_some, List.map_cons, id_eq,
            List.cons.injEq] at this ⊢
          refine ⟨?_, ?_⟩
          · simp
          · exact this

end OffDiag
end NlsGge.InfiniteVolume.PositiveEnergy
