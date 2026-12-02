import LiebLiniger.FixedPeriod.Quantum.PeriodFourierConvention
import LiebLiniger.FixedPeriod.Quantum.NestedFixedNOneParticle
import LiebLiniger.FixedPeriod.Quantum.Q2003NestedCoordinates
import LiebLiniger.FixedPeriod.Quantum.PhysicalModeObservables
import LiebLiniger.FixedPeriod.Quantum.IntrinsicPositiveHusimi
import Mathlib.Logic.Equiv.Nat

/-! The literal physical Fourier modes in one global, nested ordering.
The enumeration is 0, -1, 1, -2, 2, ...; it uses the existing length-L
physical normalization and retains its exact L² volume. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

/-- A single global ordering of the actual integer Fourier labels. -/
def q2003PhysicalModeIndex : ℕ → ℤ := Equiv.intEquivNat.symm

theorem q2003PhysicalModeIndex_injective : Function.Injective q2003PhysicalModeIndex :=
  Equiv.intEquivNat.symm.injective

/-- A symmetric cutoff is exactly one initial segment of the global order. -/
theorem q2003PhysicalModeIndex_prefix (D : ℕ) (m : ℤ) :
    m ∈ fullFourierModes D ↔ Equiv.intEquivNat m < 2 * D + 1 := by
  simp only [fullFourierModes, Finset.mem_Icc]
  cases m with
  | ofNat n =>
      change (-(D : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (D : ℤ)) ↔
        Equiv.natSumNatEquivNat (Sum.inl n) < 2 * D + 1
      simp only [Equiv.natSumNatEquivNat_apply, Sum.elim_inl]
      omega
  | negSucc n =>
      change (-(D : ℤ) ≤ Int.negSucc n ∧ Int.negSucc n ≤ (D : ℤ)) ↔
        Equiv.natSumNatEquivNat (Sum.inr n) < 2 * D + 1
      simp only [Equiv.natSumNatEquivNat_apply, Sum.elim_inr]
      omega

variable (L : ℝ) [Fact (0 < L)]

/-- A finite prefix uses precisely the existing physical normalized modes. -/
def q2003PhysicalFourierFrame (n : ℕ) :
    Fin n → Lp ℂ 2 (volume : Measure (AddCircle L)) :=
  fun i => physicalFourierMode L (q2003PhysicalModeIndex i.val)

theorem q2003PhysicalFourierFrame_orthonormal (n : ℕ) :
    Orthonormal ℂ (q2003PhysicalFourierFrame L n) := by
  apply (orthonormal_physicalFourierMode L).comp
    (fun i : Fin n => q2003PhysicalModeIndex i.val)
  intro i j hij
  exact Fin.ext (q2003PhysicalModeIndex_injective hij)

/-- The smaller frame is the literal kept prefix of one common larger frame,
including the degenerate zero-length tail. -/
theorem q2003PhysicalFourierFrame_kept (d k : ℕ) :
    nestedKeptFrame (volume : Measure (AddCircle L))
      (q2003PhysicalFourierFrame L (d + k)) = q2003PhysicalFourierFrame L d := by
  funext i
  rfl

/-- Every physical cutoff label occurs exactly once in its prefix. -/
theorem q2003PhysicalFourierFrame_labels (D : ℕ) :
    Set.range (fun i : Fin (2 * D + 1) => q2003PhysicalModeIndex i.val) =
      (fullFourierModes D : Set ℤ) := by
  ext m
  constructor
  · rintro ⟨i, rfl⟩
    apply (q2003PhysicalModeIndex_prefix D _).2
    simpa only [q2003PhysicalModeIndex, Equiv.apply_symm_apply] using i.isLt
  · intro hm
    refine ⟨⟨Equiv.intEquivNat m, (q2003PhysicalModeIndex_prefix D m).1 hm⟩, ?_⟩
    exact Equiv.symm_apply_apply _ _


/-- The actual physical Fourier cutoff range is exactly the span of its
literal integer-labelled physical modes. -/
theorem q2003PhysicalFourierRange_eq_modeSpan (D : ℕ) :
    physicalFourierRange L D =
      Submodule.span ℂ (physicalFourierMode L '' (fullFourierModes D : Set ℤ)) := by
  apply le_antisymm
  · rintro x ⟨u, rfl⟩
    change physicalFullFourierProjection L D u ∈ _
    rw [physicalFullFourierProjection_sum]
    apply Submodule.sum_mem
    intro m hm
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, hm, rfl⟩
    refine ⟨physicalFourierMode L m, ?_⟩
    change physicalFullFourierProjection L D (physicalFourierMode L m) = _
    rw [physicalFullFourierProjection_sum]
    rw [Finset.sum_eq_single_of_mem m hm]
    · simp only [(orthonormal_iff_ite.mp (orthonormal_physicalFourierMode L)),
        ite_true, one_smul]
    · intro b hb hbm
      simp only [(orthonormal_iff_ite.mp (orthonormal_physicalFourierMode L)),
        if_neg hbm, zero_smul]

/-- Each cutoff prefix spans exactly the original physical Fourier range. -/
theorem q2003PhysicalFourierFrame_modeSpace (D : ℕ) :
    oneParticleModeSpace (volume : Measure (AddCircle L))
      (q2003PhysicalFourierFrame L (2 * D + 1)) = physicalFourierRange L D := by
  rw [q2003PhysicalFourierRange_eq_modeSpan]
  unfold oneParticleModeSpace q2003PhysicalFourierFrame
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨q2003PhysicalModeIndex i.val,
      (q2003PhysicalModeIndex_prefix D _).2 (by
        simpa only [q2003PhysicalModeIndex, Equiv.apply_symm_apply] using i.isLt), rfl⟩
  · rintro ⟨m, hm, rfl⟩
    refine ⟨⟨Equiv.intEquivNat m, (q2003PhysicalModeIndex_prefix D m).1 hm⟩, ?_⟩
    change physicalFourierMode L (Equiv.intEquivNat.symm (Equiv.intEquivNat m)) = _
    rw [Equiv.symm_apply_apply]


/-- The larger indexed frame and its literal kept frame realize the original
physical Fourier windows at arbitrary nested cutoffs. -/
theorem q2003PhysicalFourierFrame_nested_modeSpaces (D C : ℕ) (hDC : D ≤ C) :
    let d := 2 * D + 1
    let k := 2 * (C - D)
    let E := q2003PhysicalFourierFrame L (d + k)
    oneParticleModeSpace (volume : Measure (AddCircle L)) E = physicalFourierRange L C ∧
    oneParticleModeSpace (volume : Measure (AddCircle L))
      (nestedKeptFrame (volume : Measure (AddCircle L)) E) = physicalFourierRange L D := by
  have hlen : (2 * D + 1) + 2 * (C - D) = 2 * C + 1 := by omega
  constructor
  · rw [hlen]
    exact q2003PhysicalFourierFrame_modeSpace L C
  · rw [q2003PhysicalFourierFrame_kept]
    exact q2003PhysicalFourierFrame_modeSpace L D

/-- In every particle sector this same ordered frame realizes the source's
actual spatial symmetric Fourier subspace. -/
theorem q2003PhysicalFourierFrame_sector (D n : ℕ) :
    finiteModeSymmetricSpace (volume : Measure (AddCircle L))
      (q2003PhysicalFourierFrame L (2 * D + 1)) n = physicalFourierSectorSpace L D n := by
  change symmetricSubspace (volume : Measure (AddCircle L))
      (oneParticleModeSpace (volume : Measure (AddCircle L))
        (q2003PhysicalFourierFrame L (2 * D + 1))) n =
    symmetricSubspace (volume : Measure (AddCircle L)) (physicalFourierRange L D) n
  rw [q2003PhysicalFourierFrame_modeSpace]

/-- The complete all-sector Fock carrier is the same spatial cutoff carrier,
not a newly chosen abstract occupation space. -/
theorem q2003PhysicalFourierFrame_fock (D : ℕ) :
    ↥(IntrinsicFiniteModeFock (volume : Measure (AddCircle L))
      (q2003PhysicalFourierFrame L (2 * D + 1))) =
      ↥(lp (fun n : ℕ => physicalFourierSectorSpace L D n) 2) := by
  exact congrArg (fun K : Submodule ℂ (Lp ℂ 2 (volume : Measure (AddCircle L))) =>
    ↥(lp (fun n : ℕ => symmetricSubspace (volume : Measure (AddCircle L)) K n) 2))
      (q2003PhysicalFourierFrame_modeSpace L D)

/-- The generic head-coordinate map is literally the restriction of the
same physical Fourier coefficients to the prefix. -/
theorem q2003PhysicalFourierFrame_head_coordinates (d k : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    finHeadCoordinates d k
      (fun i => inner ℂ (q2003PhysicalFourierFrame L (d + k) i) u) =
      fun i => inner ℂ (q2003PhysicalFourierFrame L d i) u := by
  funext i
  rfl

/-- Projection to the source physical window preserves each retained
coordinate, using the actual finite-rank physical projection. -/
theorem q2003PhysicalFourierFrame_projected_coordinate (D : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i : Fin (2 * D + 1)) :
    inner ℂ (q2003PhysicalFourierFrame L (2 * D + 1) i)
      (physicalFullFourierProjection L D u) =
    inner ℂ (q2003PhysicalFourierFrame L (2 * D + 1) i) u := by
  have hmem : q2003PhysicalFourierFrame L (2 * D + 1) i ∈ physicalFourierRange L D := by
    rw [← q2003PhysicalFourierFrame_modeSpace]
    exact Submodule.subset_span (Set.mem_range_self i)
  rw [← physicalFourierRange_starProjection L D u,
    ← (physicalFourierRange L D).inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hmem]


/-- The literal source Fourier coefficients use the same ordered physical
modes and the conjugate-linear-in-first inner-product convention. -/
theorem q2003PhysicalFourierFrame_coefficient (n : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i : Fin n) :
    periodFourierCoefficient L u (q2003PhysicalModeIndex i.val) =
      inner ℂ (q2003PhysicalFourierFrame L n i) u := by
  exact periodFourierCoefficient_eq_physicalInner L u _

/-- The actual source Fourier coefficient vector restricts by the exact same
head map used by the generic Husimi marginal. -/
theorem q2003PhysicalFourierFrame_source_head (d k : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    finHeadCoordinates d k
      (fun i => periodFourierCoefficient L u (q2003PhysicalModeIndex i.val)) =
    (fun i : Fin d => periodFourierCoefficient L u (q2003PhysicalModeIndex i.val)) := by
  funext i
  rfl

/-- The coherent point uses the actual length-L Fourier modes and the source
z/sqrt(epsilon) scaling, with no alternate coordinate normalization. -/
theorem q2003PhysicalFourierFrame_scaled_point (n : ℕ) (epsilon : ℝ) (z : Fin n → ℂ) :
    (scaledFiniteModePoint (volume : Measure (AddCircle L))
      (q2003PhysicalFourierFrame L n) epsilon z : Lp ℂ 2 (volume : Measure (AddCircle L))) =
    ∑ i, (z i / (Real.sqrt epsilon : ℂ)) •
      physicalFourierMode L (q2003PhysicalModeIndex i.val) := rfl


/-- The very full frame used by the generic theorem has the original source
cutoff-C spatial Fock carrier, for any D≤C, including C=D. -/
theorem q2003PhysicalFourierFrame_nested_full_fock (D C : ℕ) (hDC : D ≤ C) :
    ↥(IntrinsicFiniteModeFock (volume : Measure (AddCircle L))
      (q2003PhysicalFourierFrame L ((2 * D + 1) + 2 * (C - D)))) =
    ↥(lp (fun n : ℕ => physicalFourierSectorSpace L C n) 2) := by
  have hlen : (2 * D + 1) + 2 * (C - D) = 2 * C + 1 := by omega
  rw [hlen]
  exact q2003PhysicalFourierFrame_fock L C

/-- Its literal generic kept-frame Fock carrier is the original source
cutoff-D spatial Fock carrier. -/
theorem q2003PhysicalFourierFrame_nested_kept_fock (D C : ℕ) :
    ↥(IntrinsicFiniteModeFock (volume : Measure (AddCircle L))
      (nestedKeptFrame (volume : Measure (AddCircle L))
        (d := 2 * D + 1) (k := 2 * (C - D))
        (q2003PhysicalFourierFrame L ((2 * D + 1) + 2 * (C - D))))) =
    ↥(lp (fun n : ℕ => physicalFourierSectorSpace L D n) 2) := by
  rw [q2003PhysicalFourierFrame_kept]
  exact q2003PhysicalFourierFrame_fock L D

end LiebLiniger.FixedPeriod.Quantum
end
