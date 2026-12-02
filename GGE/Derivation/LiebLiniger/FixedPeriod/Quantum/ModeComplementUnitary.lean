import LiebLiniger.FixedPeriod.Quantum.ModeComplementRangeCount
import LiebLiniger.FixedPeriod.Quantum.ModeCountGrouping
import LiebLiniger.FixedPeriod.Quantum.SymmetricBlockPolarization

/-! The actual binomial-normalized mode/complement isometry is onto the literal count summand. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The range of genuine mode/complement multiplication is exactly the actual source count subspace. -/
theorem modeComplementMultiplication_range_eq_count
    (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ) :
    (modeComplementMultiplicationIsometry μ K p k).toLinearMap.range =
      modeCountSector μ K (p + k) p := by
  let I := modeComplementMultiplicationIsometry μ K p k
  let R := I.toLinearMap.range
  have hR : IsClosed (R : Set (SymmetricSector μ (p + k))) := by
    change IsClosed (Set.range I)
    exact I.isometry.isUniformInducing.isComplete_range.isClosed
  have hcoef : (Real.sqrt (((p + k).choose p : ℕ) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply (Real.sqrt_pos.mpr _).ne'
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right p k))
  have hgen : ∀ ψ ∈ modeCountGeneratingSet μ K (p + k) p, ψ ∈ R := by
    intro ψ hψ
    rw [← hR.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure]
    intro ζ hζ
    have hpure (x : K) (y : Kᗮ) :
        inner ℂ ζ (symmetricTensorContinuousMultilinear μ (p + k)
          (tensorFamilyAppend μ (fun _ : Fin p => (x : Lp ℂ 2 μ))
            (fun _ : Fin k => (y : Lp ℂ 2 μ)))) = 0 := by
      let z : ModeComplementTensorSpace μ K p k :=
        (((pureSymmetricInSubspace μ K p x) ⊗ₜ[ℂ] (pureSymmetricInSubspace μ Kᗮ k y) :
          symmetricSubspace μ K p ⊗[ℂ] symmetricSubspace μ Kᗮ k) : ModeComplementTensorSpace μ K p k)
      have hz : modeComplementMultiplication μ K p k z ∈ R := ⟨z, rfl⟩
      have h := R.inner_left_of_mem_orthogonal hz hζ
      dsimp only [z] at h
      rw [modeComplementMultiplication_pure] at h
      change inner ℂ ζ ((Real.sqrt (((p + k).choose p : ℕ) : ℝ) : ℂ) •
        symmetricSectorMultiplication μ p k
          (pureSymmetricBlockTensor μ p k (x : Lp ℂ 2 μ) (y : Lp ℂ 2 μ))) = 0 at h
      unfold pureSymmetricBlockTensor at h
      rw [symmetricSectorMultiplication_pure_blocks] at h
      change (innerSL ℂ ζ) ((Real.sqrt (((p + k).choose p : ℕ) : ℝ) : ℂ) •
        occupationWordVector μ ![(x : Lp ℂ 2 μ), (y : Lp ℂ 2 μ)] (twoBlockWord p k)) = 0 at h
      rw [map_smul] at h
      have hw : inner ℂ ζ
          (occupationWordVector μ ![(x : Lp ℂ 2 μ), (y : Lp ℂ 2 μ)] (twoBlockWord p k)) = 0 :=
        (smul_eq_zero.mp h).resolve_left hcoef
      have hf : tensorFamilyAppend μ (fun _ : Fin p => (x : Lp ℂ 2 μ))
          (fun _ : Fin k => (y : Lp ℂ 2 μ)) =
          fun i => ![(x : Lp ℂ 2 μ), (y : Lp ℂ 2 μ)] (twoBlockWord p k i) := by
        funext i
        obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
        cases j <;> simp [tensorFamilyAppend, twoBlockWord]
      change inner ℂ ζ (symmetricTensorContinuousMultilinear μ (p + k)
        (fun i => ![(x : Lp ℂ 2 μ), (y : Lp ℂ 2 μ)] (twoBlockWord p k i))) = 0 at hw
      rw [← hf] at hw
      exact hw
    obtain ⟨u, v, huv⟩ := modeCountGenerator_grouped μ K p k ψ hψ
    rw [← huv]
    exact symmetricTensor_append_pairing_eq_zero_of_pure μ K p k ζ hpure u v
  apply le_antisymm
  · rintro z ⟨x, rfl⟩
    exact modeComplementMultiplication_mem_count μ K p k x
  · exact (Submodule.span ℂ (modeCountGeneratingSet μ K (p + k) p)).topologicalClosure_minimal
      (Submodule.span_le.mpr hgen) hR

/-- Exact source-normalized unitary identification, including both zero-block endpoint cases. -/
def modeComplementTensorEquivCount (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ) :
    ModeComplementTensorSpace μ K p k ≃ₗᵢ[ℂ] modeCountSector μ K (p + k) p := by
  let I := modeComplementMultiplicationIsometry μ K p k
  let J : ModeComplementTensorSpace μ K p k →ₗᵢ[ℂ] modeCountSector μ K (p + k) p :=
    { toLinearMap := I.toLinearMap.codRestrict (modeCountSector μ K (p + k) p)
        (fun x => modeComplementMultiplication_mem_count μ K p k x)
      norm_map' := fun x => I.norm_map x }
  apply LinearIsometryEquiv.ofSurjective J
  intro y
  have hy : (y : SymmetricSector μ (p + k)) ∈ I.toLinearMap.range := by
    rw [modeComplementMultiplication_range_eq_count]
    exact y.property
  obtain ⟨x, hx⟩ := hy
  refine ⟨x, ?_⟩
  apply Subtype.ext
  exact hx

/-- The same unitary acts on the literal physical circle L² with the actual finite chosen mode span. -/
def physicalModeComplementTensorEquiv (L : ℝ) [Fact (0 < L)] {d : ℕ}
    (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (p k : ℕ) :
    ModeComplementTensorSpace (volume : Measure (AddCircle L))
      (oneParticleModeSpace (volume : Measure (AddCircle L)) e) p k ≃ₗᵢ[ℂ]
      modeCountSector (volume : Measure (AddCircle L))
        (oneParticleModeSpace (volume : Measure (AddCircle L)) e) (p + k) p :=
  modeComplementTensorEquivCount (volume : Measure (AddCircle L)) _ p k

end LiebLiniger.FixedPeriod.Quantum
