import LiebLiniger.FixedPeriod.Quantum.OccupationBasisCompletion

/-! Every literal N-particle occupation label is realized by a genuine tensor word. -/
noncomputable section
namespace LiebLiniger.FixedPeriod.Quantum

/-- The word-based basis labels include every finite occupation vector of total particle number n. -/
theorem exists_occupationWordCount_iff {n d : ℕ} (α : Fin d → ℕ) :
    (∃ f : Fin n → Fin d, occupationWordCount f = α) ↔ ∑ j, α j = n := by
  classical
  constructor
  · rintro ⟨f, rfl⟩
    exact occupationWordCount_sum f
  · intro hα
    let s : Fin n ≃ Σ j : Fin d, Fin (α j) := Fintype.equivOfCardEq (by
      simpa only [Fintype.card_fin, Fintype.card_sigma] using hα.symm)
    refine ⟨fun i => (s i).1, ?_⟩
    funext j
    unfold occupationWordCount
    calc
      Fintype.card {i : Fin n // (s i).1 = j} =
          Fintype.card {a : Σ k : Fin d, Fin (α k) // a.1 = j} :=
        Fintype.card_congr (s.subtypeEquiv (fun i => Iff.rfl))
      _ = Fintype.card (Fin (α j)) := Fintype.card_congr (Equiv.sigmaSubtype j)
      _ = α j := Fintype.card_fin _

/-- The proved complete basis has exactly the source's literal fixed-number occupation carrier. -/
def realizedOccupationEquivTotal (n d : ℕ) :
    RealizedOccupation n d ≃ {α : Fin d → ℕ // ∑ j, α j = n} :=
  Equiv.subtypeEquivRight (fun α => exists_occupationWordCount_iff α)

end LiebLiniger.FixedPeriod.Quantum
