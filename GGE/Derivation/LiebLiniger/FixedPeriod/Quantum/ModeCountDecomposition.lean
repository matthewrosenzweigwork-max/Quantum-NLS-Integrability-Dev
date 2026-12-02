import LiebLiniger.FixedPeriod.Quantum.ModeComplementGram
import LiebLiniger.FixedPeriod.Quantum.ModeComplementDensity
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Actual orthogonal fixed-N decomposition by the number of particles in the chosen mode span. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Genuine symmetrized spatial tensors with exactly m factors in K and the others in Kᗮ. -/
def modeCountGeneratingSet (K : Submodule ℂ (Lp ℂ 2 μ)) (n m : ℕ) :
    Set (SymmetricSector μ n) :=
  {ψ | ∃ (b : Fin n → Bool) (u : Fin n → Lp ℂ 2 μ), modeSlotCount b = m ∧
    (∀ i, if b i then u i ∈ K else u i ∈ Kᗮ) ∧
    symmetricTensorContinuousMultilinear μ n u = ψ}

/-- The actual closed spatial subspace of fixed mode particle count. -/
def modeCountSector (K : Submodule ℂ (Lp ℂ 2 μ)) (n m : ℕ) :
    Submodule ℂ (SymmetricSector μ n) :=
  (Submodule.span ℂ (modeCountGeneratingSet μ K n m)).topologicalClosure

/-- These are complete because they are actual closed subspaces of the spatial Hilbert sector. -/
instance modeCountSector_completeSpace (K : Submodule ℂ (Lp ℂ 2 μ)) (n m : ℕ) :
    CompleteSpace (modeCountSector μ K n m) := by
  unfold modeCountSector
  infer_instance

/-- A word cannot contain more mode slots than particles. -/
theorem modeSlotCount_le {n : ℕ} (b : Fin n → Bool) : modeSlotCount b ≤ n := by
  classical
  simpa only [modeSlotCount, Fintype.card_fin] using
    (Fintype.card_subtype_le (fun i : Fin n => b i = true))

/-- Different mode particle counts give orthogonal actual closed spatial subspaces. -/
theorem modeCountSector_orthogonal (K : Submodule ℂ (Lp ℂ 2 μ)) (n : ℕ) :
    OrthogonalFamily ℂ (fun m : Fin (n + 1) => modeCountSector μ K n m.val)
      (fun m => (modeCountSector μ K n m.val).subtypeₗᵢ) := by
  intro m k hmk v w
  have hraw : Submodule.IsOrtho
      (Submodule.span ℂ (modeCountGeneratingSet μ K n m.val))
      (Submodule.span ℂ (modeCountGeneratingSet μ K n k.val)) := by
    apply Submodule.isOrtho_span.mpr
    rintro ψ ⟨b, u, hb, hu, rfl⟩ φ ⟨c, z, hc, hz, rfl⟩
    apply symmetricTensor_inner_eq_zero_of_modeSlotCount_ne μ K b c u z hu hz
    intro h
    apply hmk
    apply Fin.ext
    exact hb.symm.trans (h.trans hc)
  have hclosed : Submodule.IsOrtho (modeCountSector μ K n m.val)
      (modeCountSector μ K n k.val) := by
    unfold modeCountSector
    rw [Submodule.isOrtho_iff_le, Submodule.orthogonal_closure]
    exact (Submodule.span ℂ (modeCountGeneratingSet μ K n m.val)).topologicalClosure_minimal
      hraw (Submodule.isClosed_orthogonal _)
  exact hclosed.inner_eq v.property w.property

/-- The proved projection-mask expansion fills the sum of the actual count sectors. -/
theorem modeCountSector_iSup_dense [IsFiniteMeasure μ]
    (K : Submodule ℂ (Lp ℂ 2 μ)) [K.HasOrthogonalProjection] (n : ℕ) :
    (⨆ m : Fin (n + 1), modeCountSector μ K n m.val).topologicalClosure = ⊤ := by
  classical
  have hle : modeComplementWordSpan μ K n ≤
      ⨆ m : Fin (n + 1), modeCountSector μ K n m.val := by
    apply Submodule.span_le.mpr
    rintro ψ ⟨u, rfl⟩
    let b : Fin n → Bool := fun i => decide (u.val i ∈ K)
    have hu : ∀ i, if b i then u.val i ∈ K else u.val i ∈ Kᗮ := by
      intro i
      by_cases hi : u.val i ∈ K
      · simp only [b, hi, decide_true, ↓reduceIte]
      · simp only [b, hi, decide_false, ↓reduceIte]
        exact (u.property i).resolve_left hi
    let m : Fin (n + 1) := ⟨modeSlotCount b, Nat.lt_succ_of_le (modeSlotCount_le b)⟩
    apply (le_iSup (fun j : Fin (n + 1) => modeCountSector μ K n j.val) m)
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span ⟨b, u.val, rfl, hu, rfl⟩
  have hclosure := Submodule.topologicalClosure_mono hle
  rw [modeComplementWordSpan_dense μ K n] at hclosure
  exact eq_top_iff.mpr hclosure

/-- The actual fixed-N spatial sector is the Hilbert sum of its concrete count subspaces. -/
theorem modeCountSector_isHilbertSum [IsFiniteMeasure μ]
    (K : Submodule ℂ (Lp ℂ 2 μ)) [K.HasOrthogonalProjection] (n : ℕ) :
    IsHilbertSum ℂ (fun m : Fin (n + 1) => modeCountSector μ K n m.val)
      (fun m => (modeCountSector μ K n m.val).subtypeₗᵢ) := by
  exact IsHilbertSum.mkInternal _ (modeCountSector_orthogonal μ K n)
    (by rw [modeCountSector_iSup_dense μ K n])

/-- Source-level physical fixed-N splitting by actual finite-mode particle count, including N=0. -/
def physicalModeCountDecomposition (L : ℝ) [Fact (0 < L)] {d : ℕ}
    (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (N : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) N ≃ₗᵢ[ℂ]
      lp (fun m : Fin (N + 1) => modeCountSector (volume : Measure (AddCircle L))
        (oneParticleModeSpace (volume : Measure (AddCircle L)) e) N m.val) 2 := by
  letI := oneParticleModeSpace_hasOrthogonalProjection (volume : Measure (AddCircle L)) e
  exact (modeCountSector_isHilbertSum (volume : Measure (AddCircle L)) _ N).linearIsometryEquiv

end LiebLiniger.FixedPeriod.Quantum
