import LiebLiniger.FixedPeriod.Quantum.WickPhysicalModeCommutation
import LiebLiniger.FixedPeriod.Quantum.FockFiniteParticleEmbedding

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped DirectSum ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Exact single-sector pairing with an arbitrary finite-particle vector in the
original completed Hilbert direct sum. -/
theorem sourceFiniteParticleFockEmbedding_lof_inner (n : ℕ)
    (v : SymmetricSector μ n) (w : SourceFiniteParticleSpace μ) :
    inner ℂ (sourceFiniteParticleFockEmbedding μ
      (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v))
      (sourceFiniteParticleFockEmbedding μ w) = inner ℂ v (w n) := by
  rw [sourceFiniteParticleFockEmbedding_lof, lp.inner_single_left,
    sourceFiniteParticleFockEmbedding_apply]


/-- The corresponding right pairing, with the complex inner-product
convention preserved. -/
theorem sourceFiniteParticleFockEmbedding_inner_lof (n : ℕ)
    (v : SymmetricSector μ n) (w : SourceFiniteParticleSpace μ) :
    inner ℂ (sourceFiniteParticleFockEmbedding μ w)
      (sourceFiniteParticleFockEmbedding μ
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v)) =
      inner ℂ (w n) v := by
  rw [sourceFiniteParticleFockEmbedding_lof, lp.inner_single_right,
    sourceFiniteParticleFockEmbedding_apply]

/-- The literal finite-particle creation and annihilation maps are adjoint
on each pair of complete source sectors, including the vacuum. -/
theorem sourceFiniteParticle_creation_annihilation_pair_lof (epsilon : ℝ)
    (f : Lp ℂ 2 μ) (n m : ℕ) (v : SymmetricSector μ n)
    (w : SymmetricSector μ m) :
    inner ℂ (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleCreation μ epsilon f
          (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v)))
      (sourceFiniteParticleFockEmbedding μ
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) m w)) =
    inner ℂ (sourceFiniteParticleFockEmbedding μ
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v))
      (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleAnnihilation μ epsilon f
          (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) m w))) := by
  cases m with
  | zero =>
    simp only [sourceFiniteParticleCreation_lof,
      sourceFiniteParticleAnnihilation_lof_zero, map_zero, inner_zero_right,
      sourceFiniteParticleFockEmbedding_lof, lp.inner_single_left]
    rw [lp.single_apply_ne (E := fun j : ℕ => SymmetricSector μ j)
      2 0 w (by omega : (n + 1) ≠ 0)]
    exact inner_zero_right _
  | succ m =>
    by_cases h : n = m
    · subst m
      simp only [sourceFiniteParticleCreation_lof,
        sourceFiniteParticleAnnihilation_lof_succ,
        sourceFiniteParticleFockEmbedding_lof, lp.inner_single_left,
        lp.single_apply_self]
      rw [sourceWickCreation_eq_adjoint_annihilation,
        ContinuousLinearMap.adjoint_inner_left]
    · have hsucc : (n + 1) ≠ (m + 1) := by omega
      simp only [sourceFiniteParticleCreation_lof,
        sourceFiniteParticleAnnihilation_lof_succ,
        sourceFiniteParticleFockEmbedding_lof, lp.inner_single_left]
      rw [lp.single_apply_ne (E := fun j : ℕ => SymmetricSector μ j)
        2 (m + 1) w hsucc]
      rw [lp.single_apply_ne (E := fun j : ℕ => SymmetricSector μ j)
        2 m (sourceWickAnnihilation μ epsilon f m w) h]
      simp

/-- A genuine adjoint identity for the original complete-sector creation and
annihilation maps on the entire algebraic finite-particle subspace of Fock.
No abstract field operator or assumed adjoint is used. -/
theorem sourceFiniteParticle_creation_annihilation_pair (epsilon : ℝ)
    (f : Lp ℂ 2 μ) (v w : SourceFiniteParticleSpace μ) :
    inner ℂ (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleCreation μ epsilon f v))
      (sourceFiniteParticleFockEmbedding μ w) =
    inner ℂ (sourceFiniteParticleFockEmbedding μ v)
      (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleAnnihilation μ epsilon f w)) := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | of n v =>
    induction w using DirectSum.induction_on with
    | zero => simp
    | of m w => exact sourceFiniteParticle_creation_annihilation_pair_lof μ epsilon f n m v w
    | add w₁ w₂ ih₁ ih₂ =>
      simpa only [map_add, inner_add_right, ih₁, ih₂]
  | add v₁ v₂ ih₁ ih₂ =>
    simpa only [map_add, inner_add_left, ih₁, ih₂]


/-- The conjugate adjoint identity follows from the genuine creation-adjoint
annihilation equality, not an assumed field symmetry. -/
theorem sourceFiniteParticle_annihilation_creation_pair (epsilon : ℝ)
    (f : Lp ℂ 2 μ) (v w : SourceFiniteParticleSpace μ) :
    inner ℂ (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleAnnihilation μ epsilon f v))
      (sourceFiniteParticleFockEmbedding μ w) =
    inner ℂ (sourceFiniteParticleFockEmbedding μ v)
      (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleCreation μ epsilon f w)) := by
  calc
    _ = conj (inner ℂ (sourceFiniteParticleFockEmbedding μ w)
        (sourceFiniteParticleFockEmbedding μ
          (sourceFiniteParticleAnnihilation μ epsilon f v))) := by
            rw [inner_conj_symm]
    _ = conj (inner ℂ (sourceFiniteParticleFockEmbedding μ
          (sourceFiniteParticleCreation μ epsilon f w))
        (sourceFiniteParticleFockEmbedding μ v)) := by
            rw [sourceFiniteParticle_creation_annihilation_pair]
    _ = _ := by rw [inner_conj_symm]

/-- The literal self-adjoint field *on its original algebraic domain*:
creation and annihilation have source epsilon=1, with the original
square-root particle factors and no replacement Fock carrier. -/
def sourceFiniteParticleField (f : Lp ℂ 2 μ) :
    Module.End ℂ (SourceFiniteParticleSpace μ) :=
  sourceFiniteParticleCreation μ 1 f + sourceFiniteParticleAnnihilation μ 1 f

/-- The physical finite-particle creation-plus-annihilation field is symmetric
on the full algebraic direct sum of COMPLETE particle sectors. -/
theorem sourceFiniteParticleField_symmetric_pair
    (f : Lp ℂ 2 μ) (v w : SourceFiniteParticleSpace μ) :
    inner ℂ (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f v))
      (sourceFiniteParticleFockEmbedding μ w) =
    inner ℂ (sourceFiniteParticleFockEmbedding μ v)
      (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f w)) := by
  simp only [sourceFiniteParticleField, LinearMap.add_apply,
    map_add, inner_add_left, inner_add_right]
  rw [sourceFiniteParticle_creation_annihilation_pair,
    sourceFiniteParticle_annihilation_creation_pair]
  abel

/-- Every fixed sector has its original exact creation-plus-annihilation
field action as a sum of neighboring particle sectors. -/
theorem sourceFiniteParticleField_lof (f : Lp ℂ 2 μ)
    (n : ℕ) (v : SymmetricSector μ n) :
    sourceFiniteParticleField μ f
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v) =
      DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) (n + 1)
        (sourceWickCreation μ 1 f n v) +
      sourceFiniteParticleAnnihilation μ 1 f
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v) := by
  simp [sourceFiniteParticleField, sourceFiniteParticleCreation_lof]


/-- Sequential graph closability of the ORIGINAL creation-plus-annihilation
field on all finite-particle vectors, viewed inside the original Hilbert Fock
carrier. This follows from its proved sector-adjoint identities and the
density of the actual algebraic finite-particle domain. -/
theorem sourceFiniteParticleField_sequential_graph_at_zero
    (f : Lp ℂ 2 μ) (v : ℕ → SourceFiniteParticleSpace μ)
    (w : FockSpace μ)
    (hv : Tendsto (fun n => sourceFiniteParticleFockEmbedding μ (v n))
       atTop (𝓝 (0 : FockSpace μ)))
    (hFv : Tendsto
       (fun n => sourceFiniteParticleFockEmbedding μ
          (sourceFiniteParticleField μ f (v n))) atTop (𝓝 w)) :
    w = 0 := by
  have hzero (u : SourceFiniteParticleSpace μ) :
      inner ℂ w (sourceFiniteParticleFockEmbedding μ u) = 0 := by
    have hleft : Tendsto
        (fun n => inner ℂ
          (sourceFiniteParticleFockEmbedding μ
            (sourceFiniteParticleField μ f (v n)))
          (sourceFiniteParticleFockEmbedding μ u)) atTop
        (𝓝 (inner ℂ w (sourceFiniteParticleFockEmbedding μ u))) :=
      hFv.inner tendsto_const_nhds
    have hright : Tendsto
        (fun n => inner ℂ
          (sourceFiniteParticleFockEmbedding μ (v n))
          (sourceFiniteParticleFockEmbedding μ
            (sourceFiniteParticleField μ f u))) atTop (𝓝 (0 : ℂ)) := by
      simpa only [inner_zero_left] using hv.inner tendsto_const_nhds
    have hsame : Tendsto
        (fun n => inner ℂ
          (sourceFiniteParticleFockEmbedding μ
            (sourceFiniteParticleField μ f (v n)))
          (sourceFiniteParticleFockEmbedding μ u)) atTop (𝓝 (0 : ℂ)) := by
      apply hright.congr'
      filter_upwards [] with n
      exact (sourceFiniteParticleField_symmetric_pair μ f (v n) u).symm
    exact tendsto_nhds_unique hleft hsame
  have hfun : (innerSL ℂ w : FockSpace μ →L[ℂ] ℂ) = 0 := by
    have hdense : Dense
        (Submodule.span ℂ (Set.range (sourceFiniteParticleFockEmbedding μ)) :
          Set (FockSpace μ)) :=
      (denseRange_sourceFiniteParticleFockEmbedding μ).mono Submodule.subset_span
    apply ContinuousLinearMap.ext_on hdense
    rintro _ ⟨u, rfl⟩
    simpa only [innerSL_apply_apply, zero_apply] using hzero u
  have hww : inner ℂ w w = 0 := by
    have hh := congrArg (fun T : FockSpace μ →L[ℂ] ℂ => T w) hfun
    simpa only [innerSL_apply_apply, zero_apply] using hh
  exact inner_self_eq_zero.mp hww

end LiebLiniger.FixedPeriod.Quantum
