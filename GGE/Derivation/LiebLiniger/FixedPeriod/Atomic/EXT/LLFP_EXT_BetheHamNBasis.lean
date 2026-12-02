import LiebLiniger.FixedPeriod.Quantum.MixedTensorCore
import LiebLiniger.FixedPeriod.Quantum.PeriodFourierConvention
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNEll2

/-! LLFP-EXT-BETHE (support F1), layer 5: the `N`-fold physical Fourier Hilbert basis of
`L²((𝕋_L)^N)` (unnormalized product volume, the accepted `ProductL2 volume (Fin N)`), the action of
coordinate permutations on the Fourier coefficients, and the coefficient description of the
symmetric sector `SymmetricSector volume N`.

* `circleBasis L`: the one-circle Hilbert basis `m ↦ physicalFourierMode L m`.
* `fourierVecN L N m = ⊗_i e_{m_i}` (the normalized plane wave `L^{-N/2} e^{i Σ k_{m_i} x_i}`).
* `fourierBasisN L N : HilbertBasis (Fin N → ℤ) ℂ (ProductL2 volume (Fin N))`: totality is
  proved (not assumed) from the accepted totality of elementary product kernels and the density of
  the one-circle Fourier span, through a multilinear-density lemma.
* `mem_symmetricSectorSpace_iff_coefN`: `u` is symmetric iff its coefficient sequence is invariant
  under `m ↦ m ∘ σ`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace LiebLiniger.FixedPeriod.EXT.HamN
open LiebLiniger.FixedPeriod.Quantum

section MultilinearDensity

/-- A continuous multilinear map vanishing on all tuples of a family with dense span vanishes. -/
theorem multilinear_eq_zero_of_dense {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {N : ℕ}
    (Λ : ContinuousMultilinearMap ℂ (fun _ : Fin N => E) F) (b : ℤ → E)
    (hb : (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤)
    (h : ∀ m : Fin N → ℤ, Λ (fun i => b (m i)) = 0) (u : Fin N → E) : Λ u = 0 := by
  classical
  have key : ∀ S : Finset (Fin N), ∀ u : Fin N → E, (∀ i, i ∉ S → ∃ k, u i = b k) → Λ u = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u hu
      choose m hm using fun i => hu i (Finset.notMem_empty i)
      have : u = fun i => b (m i) := funext hm
      rw [this]; exact h m
    | insert a S ha ih =>
      intro u hu
      let ℓ : E →ₗ[ℂ] F := Λ.toMultilinearMap.toLinearMap u a
      have hℓ : ∀ x, ℓ x = Λ (Function.update u a x) := fun x => rfl
      have hspan : Submodule.span ℂ (Set.range b) ≤ LinearMap.ker ℓ := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, hℓ]
        refine ih _ (fun i hi => ?_)
        by_cases hia : i = a
        · subst hia; exact ⟨k, by simp⟩
        · rw [Function.update_of_ne hia]
          exact hu i (by simp [hia, hi])
      have hclosed : IsClosed (LinearMap.ker ℓ : Set E) := by
        have hc : Continuous ℓ := by
          show Continuous fun x => Λ (Function.update u a x)
          exact Λ.cont.comp (continuous_const.update a continuous_id)
        exact isClosed_eq hc continuous_const
      have htop : (Submodule.span ℂ (Set.range b)).topologicalClosure ≤ LinearMap.ker ℓ :=
        Submodule.topologicalClosure_minimal _ hspan hclosed
      rw [hb] at htop
      have := htop (Submodule.mem_top (x := u a))
      rw [LinearMap.mem_ker, hℓ, Function.update_eq_self] at this
      exact this
  exact key Finset.univ u (fun i hi => absurd (Finset.mem_univ i) hi)

end MultilinearDensity

variable (L : ℝ) [Fact (0 < L)]

/-- The orthogonal complement of the one-circle Fourier modes is trivial. -/
theorem physicalFourierMode_orthogonal_eq_bot :
    (Submodule.span ℂ (Set.range (physicalFourierMode L)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  have h0 : ∀ m, ⟪physicalFourierMode L m, z⟫_ℂ = 0 := fun m =>
    (Submodule.mem_orthogonal _ _).1 hz _ (Submodule.subset_span ⟨m, rfl⟩)
  have h1 : (fourierBasis (T := L)).repr (physicalHaarL2Equiv L z) = 0 := by
    refine lp.ext (funext fun m => ?_)
    rw [HilbertBasis.repr_apply_apply]
    have := h0 m
    unfold physicalFourierMode at this
    rw [← (physicalHaarL2Equiv L).inner_map_map, LinearIsometryEquiv.apply_symm_apply] at this
    simpa using this
  have h2 : physicalHaarL2Equiv L z = 0 := by
    have := (fourierBasis (T := L)).repr.injective (h1.trans (map_zero _).symm)
    exact this
  have := (physicalHaarL2Equiv L).injective (h2.trans (map_zero _).symm)
  exact this

/-- The one-circle Fourier Hilbert basis of `L²(𝕋_L, volume)`. -/
def circleBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume : Measure (AddCircle L))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_physicalFourierMode L)
    (physicalFourierMode_orthogonal_eq_bot L)

@[simp] theorem circleBasis_apply (m : ℤ) : circleBasis L m = physicalFourierMode L m :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) m

variable (N : ℕ)

/-- The normalized `N`-fold plane wave `⊗_i e_{m_i}`. -/
def fourierVecN (m : Fin N → ℤ) : ProductL2 (volume : Measure (AddCircle L)) (Fin N) :=
  mixedTensorL2 (volume : Measure (AddCircle L)) (fun i => physicalFourierMode L (m i))

theorem inner_fourierVecN (m m' : Fin N → ℤ) :
    ⟪fourierVecN L N m, fourierVecN L N m'⟫_ℂ = if m = m' then 1 else 0 := by
  unfold fourierVecN
  rw [inner_mixedTensorL2]
  have h : ∀ i, ⟪physicalFourierMode L (m i), physicalFourierMode L (m' i)⟫_ℂ =
      if m i = m' i then 1 else 0 := fun i =>
    orthonormal_iff_ite.1 (orthonormal_physicalFourierMode L) _ _
  simp_rw [h]
  rw [Finset.prod_boole]
  simp [funext_iff]

theorem fourierVecN_orthonormal : Orthonormal ℂ (fourierVecN L N) :=
  orthonormal_iff_ite.2 (inner_fourierVecN L N)

theorem fourierVecN_orthogonal_eq_bot :
    (Submodule.span ℂ (Set.range (fourierVecN L N)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have h0 : ∀ m, ⟪f, fourierVecN L N m⟫_ℂ = 0 := fun m => by
    rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨m, rfl⟩)]
    simp
  let Λ : ContinuousMultilinearMap ℂ (fun _ : Fin N => Lp ℂ 2 (volume : Measure (AddCircle L)))
      ℂ := (innerSL ℂ f).compContinuousMultilinearMap
        (mixedTensorContinuousMultilinear (volume : Measure (AddCircle L)))
  have hΛ : ∀ u, Λ u = ⟪f, mixedTensorL2 (volume : Measure (AddCircle L)) u⟫_ℂ := fun u => rfl
  have hall : ∀ u : Fin N → Lp ℂ 2 (volume : Measure (AddCircle L)),
      ⟪f, mixedTensorL2 (volume : Measure (AddCircle L)) u⟫_ℂ = 0 := fun u => by
    rw [← hΛ]
    refine multilinear_eq_zero_of_dense Λ (physicalFourierMode L) ?_ (fun m => ?_) u
    · have h := (circleBasis L).dense_span
      have e : (⇑(circleBasis L) : ℤ → Lp ℂ 2 (volume : Measure (AddCircle L))) =
          physicalFourierMode L := funext (circleBasis_apply L)
      rw [e] at h
      exact h
    · rw [hΛ]; exact h0 m
  exact mixedTensorL2_eq_zero_of_inner _ f hall

/-- The `N`-fold physical Fourier Hilbert basis of `L²((𝕋_L)^N)`. -/
def fourierBasisN : HilbertBasis (Fin N → ℤ) ℂ (ProductL2 (volume : Measure (AddCircle L)) (Fin N)) :=
  HilbertBasis.mkOfOrthogonalEqBot (fourierVecN_orthonormal L N) (fourierVecN_orthogonal_eq_bot L N)

@[simp] theorem fourierBasisN_apply (m : Fin N → ℤ) : fourierBasisN L N m = fourierVecN L N m :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) m

theorem coefN_eq (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) (m : Fin N → ℤ) :
    (fourierBasisN L N).repr u m = ⟪fourierVecN L N m, u⟫_ℂ := by
  rw [HilbertBasis.repr_apply_apply, fourierBasisN_apply]

theorem permutationL2_fourierVecN (σ : Equiv.Perm (Fin N)) (m : Fin N → ℤ) :
    permutationL2 (volume : Measure (AddCircle L)) σ (fourierVecN L N m) =
      fourierVecN L N (fun i => m (σ.symm i)) := by
  unfold fourierVecN
  rw [permutationL2_mixedTensorL2]

/-- Permuting the particle coordinates permutes the Fourier coefficients. -/
theorem coefN_permutation (σ : Equiv.Perm (Fin N))
    (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) (m : Fin N → ℤ) :
    (fourierBasisN L N).repr (permutationL2 (volume : Measure (AddCircle L)) σ u) m =
      (fourierBasisN L N).repr u (fun i => m (σ i)) := by
  rw [coefN_eq, coefN_eq]
  have h := inner_permutationL2 (volume : Measure (AddCircle L)) σ⁻¹ (fourierVecN L N m) u
  rw [inv_inv] at h
  rw [← h, permutationL2_fourierVecN]
  simp [Equiv.Perm.inv_def]

/-- A vector of `L²((𝕋_L)^N)` is permutation symmetric iff its Fourier coefficients are
invariant under `m ↦ m ∘ σ`. -/
theorem mem_symmetricSectorSpace_iff_coefN
    (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) :
    u ∈ SymmetricSectorSpace (volume : Measure (AddCircle L)) N ↔
      ∀ (σ : Equiv.Perm (Fin N)) (m : Fin N → ℤ),
        (fourierBasisN L N).repr u (fun i => m (σ i)) = (fourierBasisN L N).repr u m := by
  rw [mem_symmetricSectorSpace, symmetrizeL2_eq_self_iff]
  refine forall_congr' fun σ => ?_
  constructor
  · intro h m
    rw [← coefN_permutation, h]
  · intro h
    apply (fourierBasisN L N).repr.injective
    refine lp.ext (funext fun m => ?_)
    rw [coefN_permutation, h]

/-- Fourier coefficients of a vector of the symmetric sector, as an isometry into `ℓ²`. -/
def cSector : SymmetricSector (volume : Measure (AddCircle L)) N →ₗᵢ[ℂ] Ell2 (Fin N → ℤ) :=
  (fourierBasisN L N).repr.toLinearIsometry.comp
    (symmetricSectorInclusion (volume : Measure (AddCircle L)) N)

theorem cSector_apply (u : SymmetricSector (volume : Measure (AddCircle L)) N)
    (m : Fin N → ℤ) :
    cSector L N u m = ⟪fourierVecN L N m, (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N))⟫_ℂ := by
  show (fourierBasisN L N).repr (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) m = _
  exact coefN_eq L N _ m

theorem cSector_symm (u : SymmetricSector (volume : Measure (AddCircle L)) N)
    (σ : Equiv.Perm (Fin N)) (m : Fin N → ℤ) :
    cSector L N u (fun i => m (σ i)) = cSector L N u m :=
  (mem_symmetricSectorSpace_iff_coefN L N _).1 u.2 σ m

end LiebLiniger.FixedPeriod.EXT.HamN
