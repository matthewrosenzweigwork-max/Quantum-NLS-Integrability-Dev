import NlsGge.Signed.GaussianWordDefinitions
import NlsGge.Hierarchy.Positive.DerivativePlacements

/-!
# Return paths, grades, barred slots and signed frequencies (FP-17 (ii) carriers)

The bodies of `paths`, `grade`, `IsBarred`, `Unbarred`, `Barred`, `signedFrequency`,

(namespace `GaussianWordDraft`, statement SHA-256 10aff71c...), because that packet
is not importable. Only the namespace differs (`JacobiWick`), so any production copy
with the same bodies is definitionally equal (`rfl`).
-/

set_option autoImplicit false
open MeasureTheory NlsGge.Signed
open scoped ENNReal

noncomputable section
namespace NlsGge.Signed.Periodic
namespace JacobiWick

/-- A path is indexed in application order from the seed. `true` means up,
`false` means down. Every prefix has at least as many up as down steps. -/
def paths (k : ℕ) : Finset (Fin (2 * k) → Bool) :=
  Finset.univ.filter fun p =>
    (Finset.univ.filter fun i => p i = true).card = k ∧
    ∀ s : Fin (2 * k + 1),
      (Finset.univ.filter fun i => i.val < s.val ∧ p i = false).card ≤
        (Finset.univ.filter fun i => i.val < s.val ∧ p i = true).card

/-- The actual zero-based grade after `s` off-diagonal steps. -/
def grade {k : ℕ} (p : Fin (2 * k) → Bool) (s : ℕ) : ℕ :=
  (Finset.univ.filter fun i => i.val < s ∧ p i = true).card -
    (Finset.univ.filter fun i => i.val < s ∧ p i = false).card

/-- Slots are seed `0`, multiplications `1,...,2k`, outer conjugate `2k+1`.
Up steps and the seed are unbarred; down steps and the outer slot are barred. -/
def IsBarred {k : ℕ} (p : Fin (2 * k) → Bool) (i : Fin (2 * k + 2)) : Prop :=
  if h : 1 ≤ i.val ∧ i.val ≤ 2 * k then p ⟨i.val - 1, by omega⟩ = false
  else i.val = 2 * k + 1

abbrev Unbarred {k : ℕ} (p : Fin (2 * k) → Bool) :=
  {i : Fin (2 * k + 2) // ¬ IsBarred p i}

abbrev Barred {k : ℕ} (p : Fin (2 * k) → Bool) :=
  {i : Fin (2 * k + 2) // IsBarred p i}

/-- An equivalence pairs labelled endpoints, even if their frequency values
coincide. The outer slot is omitted by the derivative-placement suffix sums. -/
def signedFrequency {k : ℕ} (p : Fin (2 * k) → Bool)
    (e : Unbarred p ≃ Barred p) (ξ : Unbarred p → ℝ) (i : ℕ) : ℝ := by
  classical
  exact if h : i < 2 * k + 2 then
    if hb : IsBarred p ⟨i, h⟩ then -ξ (e.symm ⟨⟨i, h⟩, hb⟩)
    else ξ ⟨⟨i, h⟩, hb⟩
  else 0

/-- One labelled Jacobi word and one proper-complex matching, after the finite
Fourier sums. Each pair carries the genuine `σ_{L,N}`, with its factor `1/L`.
`multiplier` retains every factor `grade+1` of the differential operator. -/
def contribution (S : ℝ → ℝ) (L : ℝ) (N n k : ℕ)
    (p : Fin (2 * k) → Bool) (e : Unbarred p ≃ Barred p)
    (v : Fin (2 * n) → Option (Fin (2 * k))) : ℝ := by
  classical
  exact ∫ ξ : Unbarred p → ℝ,
    NlsGge.Hierarchy.Positive.DerivativePlacement.multiplier (grade p)
      (signedFrequency p e ξ) v
    ∂(Measure.pi (fun _ : Unbarred p => covarianceMeasure S L N))

end JacobiWick
end NlsGge.Signed.Periodic
