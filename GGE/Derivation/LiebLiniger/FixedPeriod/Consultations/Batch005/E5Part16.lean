/-
Batch005 E5 (completeness) statement skeleton, Part 16 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-382, 0013-353.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P16_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Consultations.Batch005.E234Part4
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part3
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part5
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part14
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part15

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-382
-- NEW (name proposed)
noncomputable def LLFPB4_B5_directSumBasisVector
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {ι : ℕ → Type*}
    (b : (N : ℕ) → HilbertBasis (ι N) ℂ (SymmetricSector μ N))
    (j : Σ N : ℕ, ι N) : FockSpace μ :=
  lp.single (E := fun N : ℕ => SymmetricSector μ N) 2 j.1 (b j.1 j.2)

-- NEW (names proposed)
theorem LLFPB4_B5_directSumBasisVector_orthonormal
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {ι : ℕ → Type*}
    (b : (N : ℕ) → HilbertBasis (ι N) ℂ (SymmetricSector μ N)) :
    Orthonormal ℂ (LLFPB4_B5_directSumBasisVector μ b) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨N, i⟩ ⟨N', i'⟩
  unfold LLFPB4_B5_directSumBasisVector
  simp only
  rw [lp.inner_single_left, lp.single_apply]
  by_cases hN : N = N'
  · subst hN
    simp only [Pi.single_eq_same]
    rw [(orthonormal_iff_ite.1 (b N).orthonormal) i i']
    by_cases hi : i = i'
    · subst hi; simp
    · have : ¬ (⟨N, i⟩ : Σ N : ℕ, ι N) = ⟨N, i'⟩ := fun h => hi (by simpa using h)
      simp [hi, this]
  · have h1 : N ≠ N' := hN
    rw [Pi.single_eq_of_ne h1]
    have : ¬ (⟨N, i⟩ : Σ N : ℕ, ι N) = ⟨N', i'⟩ := fun h => hN (congrArg Sigma.fst h)
    simp [this]

theorem LLFPB4_B5_directSumBasisVector_dense
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {ι : ℕ → Type*}
    (b : (N : ℕ) → HilbertBasis (ι N) ℂ (SymmetricSector μ N)) :
    ⊤ ≤ (Submodule.span ℂ
      (Set.range (LLFPB4_B5_directSumBasisVector μ b))).topologicalClosure := by
  classical
  set C := (Submodule.span ℂ (Set.range (LLFPB4_B5_directSumBasisVector μ b))).topologicalClosure
    with hC
  have hsingle : ∀ (N : ℕ) (x : SymmetricSector μ N),
      lp.single (E := fun N : ℕ => SymmetricSector μ N) 2 N x ∈ C := by
    intro N x
    let S := lp.lsingle (E := fun N : ℕ => SymmetricSector μ N) (𝕜 := ℂ) 2 N
    have hS : Continuous S :=
      (lp.isometry_single (E := fun N : ℕ => SymmetricSector μ N) (p := 2) N).continuous
    have hsub : Submodule.span ℂ (Set.range (b N)) ≤ Submodule.comap S C := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨N, i⟩, rfl⟩)
    have hCc : IsClosed (C : Set (FockSpace μ)) := Submodule.isClosed_topologicalClosure _
    have hclosed : IsClosed ((Submodule.comap S C : Submodule ℂ (SymmetricSector μ N)) : Set (SymmetricSector μ N)) := hCc.preimage hS
    have hx : x ∈ (Submodule.span ℂ (Set.range (b N))).topologicalClosure := by
      rw [(b N).dense_span]; trivial
    exact Submodule.topologicalClosure_minimal _ hsub hclosed hx
  intro f _
  have hsum := lp.hasSum_single (E := fun N : ℕ => SymmetricSector μ N) (p := 2) (by norm_num) f
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hsum
    (Filter.Eventually.of_forall fun s => Submodule.sum_mem _ fun N _ => hsingle N (f N))

-- NEW (name proposed); exact inspected mk signature
noncomputable def LLFPB4_B5_directSumBasis
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {ι : ℕ → Type*}
    (b : (N : ℕ) → HilbertBasis (ι N) ℂ (SymmetricSector μ N)) :
    HilbertBasis (Σ N : ℕ, ι N) ℂ (FockSpace μ) :=
  HilbertBasis.mk
    (LLFPB4_B5_directSumBasisVector_orthonormal μ b)
    (LLFPB4_B5_directSumBasisVector_dense μ b)

-- NEW (name proposed)
theorem LLFPB4_B5_directSumBasis_apply
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {ι : ℕ → Type*}
    (b : (N : ℕ) → HilbertBasis (ι N) ℂ (SymmetricSector μ N))
    (N : ℕ) (i : ι N) :
    LLFPB4_B5_directSumBasis μ b ⟨N, i⟩ =
      lp.single (E := fun N : ℕ => SymmetricSector μ N) 2 N (b N i) := by
  unfold LLFPB4_B5_directSumBasis
  rw [HilbertBasis.coe_mk]
  rfl

-- B4-0013-353
-- NEW (name proposed); the literal existing vector, no new normalization
noncomputable def LLFPB4_B5_sectorBetheVector {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (ε : ℝ)
    (m : SortedOccupationModes N) :
    SymmetricSector (volume : Measure (AddCircle L)) N :=
  LLFPB4_betheVec L ε
    (fun a => (LLFPB4_B5_modeRoots L
      (Fact.out : 0 < L) m.val m.property ε a : ℂ))

-- NEW (names proposed)
theorem LLFPB4_B5_sectorBetheVector_orthonormal {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) :
    Orthonormal ℂ (LLFPB4_B5_sectorBetheVector (N := N) L ε) := by
  have hL : 0 < L := Fact.out
  exact LLFPB4_B5_sector_family_orthonormal (ι := SortedOccupationModes N) L ε hε
    (fun m => m.val) Subtype.val_injective
    (fun m => LLFPB4_B5_modeRoots L hL m.val m.property ε)
    (fun m => (LLFPB4_B5_modeRoots_spec L hL m.val m.property ε hε).1)
    (fun m a => (LLFPB5_aux_E5P3_residual L hL m.val m.property ε hε).2 a)

theorem LLFPB4_B5_sectorBetheVector_dense {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) :
    (Submodule.span ℂ
      (Set.range (LLFPB4_B5_sectorBetheVector (N := N) L ε))).topologicalClosure = ⊤ := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hrange : Set.range (LLFPB4_B5_sectorBetheVector (N := 0) L ε) =
        Set.range (fun m : {m : Fin 0 → ℤ // Monotone m} =>
          LLFPB4_B5_continuationVec L m.val m.property ε) := by
      congr 1
      funext m
      simp [LLFPB4_B5_sectorBetheVector, LLFPB4_B5_continuationVec, hε]
    rw [hrange, LLFPB4_B5_vacuum_continuation_span L ε]
    exact top_le_iff.1 (Submodule.le_topologicalClosure _)
  · exact LLFPB4_B5_bethe_sector_dense hN L ε hε

noncomputable def LLFPB4_B5_sectorBetheBasis
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    HilbertBasis (SortedOccupationModes N) ℂ
      (SymmetricSector (volume : Measure (AddCircle L)) N) :=
  HilbertBasis.mk
    (LLFPB4_B5_sectorBetheVector_orthonormal (N := N) L ε hε)
    (LLFPB4_B5_sectorBetheVector_dense (N := N) L ε hε).ge

theorem LLFPB4_B5_sectorBetheBasis_apply
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (N : ℕ) (m : SortedOccupationModes N) :
    LLFPB4_B5_sectorBetheBasis L ε hε N m =
      LLFPB4_B5_sectorBetheVector L ε m := by
  unfold LLFPB4_B5_sectorBetheBasis
  rw [HilbertBasis.coe_mk]

-- NEW (names proposed); full Fock and index-relabeling bodies
noncomputable def LLFPB4_B5_sortedFockBetheBasis
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) :
    HilbertBasis (Σ N : ℕ, SortedOccupationModes N) ℂ
      (FockSpace (volume : Measure (AddCircle L))) :=
  LLFPB4_B5_directSumBasis (volume : Measure (AddCircle L))
    (LLFPB4_B5_sectorBetheBasis L ε hε)

noncomputable def LLFPB4_B5_sourceFockBetheBasis
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) :
    HilbertBasis (Σ N : ℕ, AllowedBetheQuantumNumbers N) ℂ
      (FockSpace (volume : Measure (AddCircle L))) :=
  LLFPB4_B5_reindexBasis (LLFPB4_B5_sortedFockBetheBasis L ε hε)
    (Equiv.sigmaCongrRight (fun N => (sortedModesBetheQuantumEquiv N).symm))

noncomputable def LLFPB4_B5_occupationFockBetheBasis
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) :
    HilbertBasis (ℤ →₀ ℕ) ℂ
      (FockSpace (volume : Measure (AddCircle L))) :=
  LLFPB4_B5_reindexBasis (LLFPB4_B5_sourceFockBetheBasis L ε hε)
    (allOccupationConfigsEquiv.symm.trans allOccupationBetheIndicesEquiv)

theorem LLFPB4_B5_sourceFockBetheBasis_apply
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (N : ℕ) (I : AllowedBetheQuantumNumbers N) :
    LLFPB4_B5_sourceFockBetheBasis L ε hε ⟨N, I⟩ =
      lp.single
        (E := fun N : ℕ => SymmetricSector
          (volume : Measure (AddCircle L)) N) 2 N
        (LLFPB4_B5_sectorBetheVector L ε
          ((sortedModesBetheQuantumEquiv N).symm I)) := by
  unfold LLFPB4_B5_sourceFockBetheBasis
  rw [LLFPB4_B5_reindexBasis_apply]
  unfold LLFPB4_B5_sortedFockBetheBasis
  show LLFPB4_B5_directSumBasis (volume : Measure (AddCircle L))
    (LLFPB4_B5_sectorBetheBasis L ε hε) ⟨N, (sortedModesBetheQuantumEquiv N).symm I⟩ = _
  rw [LLFPB4_B5_directSumBasis_apply, LLFPB4_B5_sectorBetheBasis_apply]


end LiebLiniger.FixedPeriod.Quantum
