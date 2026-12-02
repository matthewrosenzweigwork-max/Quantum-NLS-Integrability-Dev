import LiebLiniger.FixedPeriod.Quantum.ModeComplementIsometry
import LiebLiniger.FixedPeriod.Quantum.ModeCountDecomposition

/-! The genuine binomial-normalized mode/complement map lands in its actual count summand. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- A pure block image has the literal source mode count p. -/
theorem modeComplementMultiplication_pure_mem_count
    (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ) (u : K) (v : Kᗮ) :
    modeComplementMultiplication μ K p k
      (((pureSymmetricInSubspace μ K p u) ⊗ₜ[ℂ] (pureSymmetricInSubspace μ Kᗮ k v) :
        symmetricSubspace μ K p ⊗[ℂ] symmetricSubspace μ Kᗮ k) : ModeComplementTensorSpace μ K p k) ∈
      modeCountSector μ K (p + k) p := by
  classical
  rw [modeComplementMultiplication_pure]
  change (Real.sqrt (((p + k).choose p : ℕ) : ℝ) : ℂ) •
      symmetricSectorMultiplication μ p k
        (pureSymmetricBlockTensor μ p k (u : Lp ℂ 2 μ) (v : Lp ℂ 2 μ)) ∈ _
  unfold pureSymmetricBlockTensor
  rw [symmetricSectorMultiplication_pure_blocks]
  apply Submodule.smul_mem
  let b : Fin (p + k) → Bool := fun i => decide (twoBlockWord p k i = 0)
  have hb : modeSlotCount b = p := by
    have heq : modeSlotCount b = occupationWordCount (twoBlockWord p k) 0 := by
      unfold modeSlotCount occupationWordCount
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun i => by simp [b])
    rw [heq, twoBlockWord_count]
    rfl
  have hf : ∀ i, if b i then ![(u : Lp ℂ 2 μ), (v : Lp ℂ 2 μ)] (twoBlockWord p k i) ∈ K
      else ![(u : Lp ℂ 2 μ), (v : Lp ℂ 2 μ)] (twoBlockWord p k i) ∈ Kᗮ := by
    intro i
    by_cases hi : twoBlockWord p k i = 0
    · simp only [b, hi, decide_true, ↓reduceIte, Matrix.cons_val_zero]
      exact u.property
    · have hi' : twoBlockWord p k i = 1 := by
        apply Fin.ext
        have hn : (twoBlockWord p k i).val ≠ 0 := fun h => hi (Fin.ext h)
        have hl := (twoBlockWord p k i).isLt
        omega
      simp only [b, hi, decide_false, Bool.false_eq_true, ↓reduceIte, hi',
        Matrix.cons_val_one, Matrix.cons_val_zero]
      exact v.property
  apply Submodule.le_topologicalClosure
  exact Submodule.subset_span ⟨b,
    (fun i => ![(u : Lp ℂ 2 μ), (v : Lp ℂ 2 μ)] (twoBlockWord p k i)), hb, hf, rfl⟩

/-- Every completed tensor image belongs to the actual closed particle-count subspace. -/
theorem modeComplementMultiplication_mem_count
    (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ) (x : ModeComplementTensorSpace μ K p k) :
    modeComplementMultiplication μ K p k x ∈ modeCountSector μ K (p + k) p := by
  let s := Set.range (pureSymmetricInSubspace μ K p)
  let t := Set.range (pureSymmetricInSubspace μ Kᗮ k)
  let U : Set (ModeComplementTensorSpace μ K p k) :=
    {z | ∃ a ∈ s, ∃ b ∈ t,
      ((a ⊗ₜ[ℂ] b : symmetricSubspace μ K p ⊗[ℂ] symmetricSubspace μ Kᗮ k) :
        ModeComplementTensorSpace μ K p k) = z}
  have hU : (Submodule.span ℂ U).topologicalClosure = ⊤ :=
    completedTensor_dense_span s t (pureSymmetricInSubspace_dense μ K p)
      (pureSymmetricInSubspace_dense μ Kᗮ k)
  let P : Submodule ℂ (ModeComplementTensorSpace μ K p k) :=
    (modeCountSector μ K (p + k) p).comap (modeComplementMultiplication μ K p k).toLinearMap
  have hP : IsClosed (P : Set (ModeComplementTensorSpace μ K p k)) := by
    change IsClosed ((modeComplementMultiplication μ K p k) ⁻¹'
      (modeCountSector μ K (p + k) p : Set (SymmetricSector μ (p + k))))
    exact (Submodule.isClosed_topologicalClosure _).preimage
      (modeComplementMultiplication μ K p k).continuous
  have hle : Submodule.span ℂ U ≤ P := by
    apply Submodule.span_le.mpr
    rintro z ⟨a, ⟨u, rfl⟩, b, ⟨v, rfl⟩, rfl⟩
    exact modeComplementMultiplication_pure_mem_count μ K p k u v
  have hc := (Submodule.span ℂ U).topologicalClosure_minimal hle hP
  rw [hU] at hc
  exact hc Submodule.mem_top

end LiebLiniger.FixedPeriod.Quantum
