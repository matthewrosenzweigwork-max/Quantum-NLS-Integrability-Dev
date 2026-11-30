import NlsGge.InfiniteVolume.PositiveEnergy.WordCorrespondence
import NlsGge.InfiniteVolume.PositiveEnergy.OffDiagonalWords

/-!
# MO-15 adapters (A2, E1): the Dyck invariant along the state machine

Proof-internal helper of `thm:MO-15`.  Along `evalL` the grade equals the start grade plus the number
of up letters minus the number of down letters, and a down letter at grade zero kills the state.
Hence a word with non-zero final state has Dyck sign sequence.
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement WordSymbol
open NlsGge.InfiniteVolume.PositiveEnergy.OffDiag

noncomputable section

variable {ι : Type*}

/-- signs (up = `true`) of the off-diagonal letters of a word, in order -/
def signs (l : List (Letter ι)) : List Bool := (offs l).map Prod.snd

@[simp] theorem signs_nil : signs ([] : List (Letter ι)) = [] := rfl
@[simp] theorem signs_none (l : List (Letter ι)) : signs (none :: l) = signs l := by
  simp [signs, offs]
@[simp] theorem signs_some (n : ι) (b : Bool) (l : List (Letter ι)) :
    signs (some (n, b) :: l) = b :: signs l := by
  simp [signs, offs]

theorem signs_append (l1 l2 : List (Letter ι)) : signs (l1 ++ l2) = signs l1 ++ signs l2 := by
  simp [signs, offs, List.filterMap_append]

theorem length_signs (l : List (Letter ι)) : (signs l).length = (offs l).length := by
  simp [signs]

/-- the Dyck invariant along `evalL` -/
theorem evalL_signs (c : ι → ℂ) (ξ : ι → ℝ) (l : List (Letter ι)) :
    ∀ (g0 : ℕ) (a0 : ℂ) (q0 : ℝ) (g : ℕ) (a : ℂ) (q : ℝ),
      evalL c ξ l (some (g0, a0, q0)) = some (g, a, q) →
      g + (signs l).count false = g0 + (signs l).count true ∧
        ∀ m, (((signs l).take m).count false ≤ g0 + ((signs l).take m).count true) := by
  induction l with
  | nil =>
      intro g0 a0 q0 g a q h
      simp only [evalL, List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      simp
  | cons t l ih =>
      intro g0 a0 q0 g a q h
      rw [evalL_cons] at h
      rcases t with _ | ⟨n, _ | _⟩
      · have h' : evalL c ξ l (some (g0, ((-(q0 / ((g0 : ℝ) + 1)) : ℝ) : ℂ) * a0, q0)) =
            some (g, a, q) := h
        obtain ⟨h1, h2⟩ := ih _ _ _ _ _ _ h'
        exact ⟨by simpa using h1, fun m => by simpa using h2 m⟩
      · -- down
        by_cases hg0 : g0 = 0
        · subst hg0
          have : (some (0, a0, q0) : Option WState).bind (stepL c ξ (some (n, false))) = none := by
            simp [stepL]
          rw [this, evalL_none] at h
          simp at h
        · have h' : evalL c ξ l (some (g0 - 1, conj (c n) * a0, q0 + -ξ n)) = some (g, a, q) := by
            simpa [stepL, hg0] using h
          obtain ⟨h1, h2⟩ := ih _ _ _ _ _ _ h'
          refine ⟨by simp; omega, fun m => ?_⟩
          cases m with
          | zero => simp
          | succ m =>
              have := h2 m
              simp only [List.take_succ_cons, signs_some, List.count_cons]
              simp
              omega
      · have h' : evalL c ξ l (some (g0 + 1, c n * a0, q0 + ξ n)) = some (g, a, q) := by
          simpa [stepL] using h
        obtain ⟨h1, h2⟩ := ih _ _ _ _ _ _ h'
        refine ⟨by simp; omega, fun m => ?_⟩
        cases m with
        | zero => simp
        | succ m =>
            have := h2 m
            simp only [List.take_succ_cons, signs_some, List.count_cons]
            simp
            omega

/-- Dyck property of the concatenated word with the multiplier mode inserted in the middle. -/
theorem dyck_of_mid (c : ι → ℂ) (ξ : ι → ℝ) {κ : Type*} (d : κ → ℂ) (qφ : κ → ℝ) (b : κ)
    (n0 : ι) (l1 l2 : List (Letter ι)) (a : ℂ) (q : ℝ) (g' : ℕ)
    (h : evalL c ξ l2 (mulState d qφ b (evalL c ξ l1 (some (0, c n0, ξ n0)))) =
      some (g', a, q)) (hg : g' = 0) :
    (signs (l1 ++ l2)).count true = (signs (l1 ++ l2)).count false ∧
      ∀ m, ((signs (l1 ++ l2)).take m).count false ≤ ((signs (l1 ++ l2)).take m).count true := by
  cases h1 : evalL c ξ l1 (some (0, c n0, ξ n0)) with
  | none =>
      rw [h1] at h
      simp [mulState, evalL_none] at h
  | some s =>
      obtain ⟨g1, a1, q1⟩ := s
      rw [h1] at h
      have h2 : evalL c ξ l2 (some (g1, d b * a1, q1 + qφ b)) = some (g', a, q) := by
        simpa [mulState] using h
      obtain ⟨e1, p1⟩ := evalL_signs c ξ l1 0 _ _ g1 a1 q1 h1
      obtain ⟨e2, p2⟩ := evalL_signs c ξ l2 g1 _ _ g' a q h2
      subst hg
      refine ⟨by rw [signs_append]; simp only [List.count_append]; omega, fun m => ?_⟩
      rw [signs_append, List.take_append, List.count_append, List.count_append]
      by_cases hm : m ≤ (signs l1).length
      · have h0 : (signs l2).take (m - (signs l1).length) = [] := by
          rw [show m - (signs l1).length = 0 by omega]; simp
        rw [h0]; simpa using p1 m
      · have h0 : (signs l1).take m = signs l1 := List.take_of_length_le (by omega)
        rw [h0]
        have := p2 (m - (signs l1).length)
        omega

end

end FourierWords
end NlsGge.Hierarchy.Positive
