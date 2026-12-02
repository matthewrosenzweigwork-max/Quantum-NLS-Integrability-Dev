import LiebLiniger.FixedPeriod.Quantum.ModeCountDecomposition
import LiebLiniger.FixedPeriod.Quantum.SymmetricMultiplicationBlocks

/-! Every actual fixed-count tensor generator can be grouped by a genuine particle permutation. -/
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The source count carrier contains precisely tensors that can be genuinely grouped into mode and complement blocks. -/
theorem modeCountGenerator_grouped (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ)
    (ψ : SymmetricSector μ (p + k)) (hψ : ψ ∈ modeCountGeneratingSet μ K (p + k) p) :
    ∃ (u : Fin p → K) (v : Fin k → Kᗮ),
      symmetricTensorContinuousMultilinear μ (p + k)
        (tensorFamilyAppend μ (fun i => (u i : Lp ℂ 2 μ)) (fun i => (v i : Lp ℂ 2 μ))) = ψ := by
  classical
  obtain ⟨b, f, hb, hf, rfl⟩ := hψ
  have htrue : Fintype.card {i : Fin (p + k) // b i = true} = p := hb
  have hfalse : Fintype.card {i : Fin (p + k) // ¬b i = true} = k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, htrue, Nat.add_sub_cancel_left]
  let e₀ : Fin p ≃ {i : Fin (p + k) // b i = true} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using htrue.symm)
  let e₁ : Fin k ≃ {i : Fin (p + k) // ¬b i = true} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hfalse.symm)
  let ρ : Fin p ⊕ Fin k ≃ Fin (p + k) :=
    (Equiv.sumCongr e₀ e₁).trans (Equiv.sumCompl (fun i : Fin (p + k) => b i = true))
  let σ : Equiv.Perm (Fin (p + k)) := finSumFinEquiv.symm.trans ρ
  let u : Fin p → K := fun j => ⟨f (e₀ j).val, by
    have h := hf (e₀ j).val
    rw [if_pos (e₀ j).property] at h
    exact h⟩
  let v : Fin k → Kᗮ := fun j => ⟨f (e₁ j).val, by
    have h := hf (e₁ j).val
    rw [if_neg (e₁ j).property] at h
    exact h⟩
  refine ⟨u, v, ?_⟩
  have happend : tensorFamilyAppend μ (fun i => (u i : Lp ℂ 2 μ))
      (fun i => (v i : Lp ℂ 2 μ)) = fun i => f (σ i) := by
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp [tensorFamilyAppend, σ, ρ, u, v, Equiv.trans_apply]
  rw [happend]
  exact symmetricTensorContinuousMultilinear_permutation μ (p + k) σ f

end LiebLiniger.FixedPeriod.Quantum
