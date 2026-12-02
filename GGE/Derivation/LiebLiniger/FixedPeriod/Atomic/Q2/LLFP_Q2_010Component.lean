import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Parseval

/-! LLFP-Q2-010: the sector components of the Fock vectors `U⁻¹(x ⊗ b_γ)` used by the Q2-003
intrinsic partial-trace predicate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]
variable {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)

theorem exists_nested_decomposition' (hE : Orthonormal ℂ E) (n : ℕ)
    (a : RealizedOccupation n (d + k)) :
    ∃ (p q : ℕ) (hpq : p + q = n) (α : RealizedOccupation p d) (γ : RealizedOccupation q k),
      allModeOccupationSplitEquiv d k ⟨n, a⟩ = (⟨p, α⟩, ⟨q, γ⟩) ∧
      ((modeFactorOccupationBasis (n := n) μ E hE a :
          symmetricSubspace μ (oneParticleModeSpace μ E) n) : SymmetricSector μ n) =
        symCast μ hpq
          (binMul μ p q
            ((modeFactorOccupationBasis (n := p) μ (nestedKeptFrame μ E)
              (nestedKeptFrame_orthonormal μ E hE) α :
              symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) p) :
              SymmetricSector μ p)
            ((modeFactorOccupationBasis (n := q) μ (nestedAddedFrame μ E)
              (nestedAddedFrame_orthonormal μ E hE) γ :
              symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q) :
              SymmetricSector μ q)) := by
  obtain ⟨s, hs⟩ : ∃ s : AllModeOccupation d × AllModeOccupation k,
      s = allModeOccupationSplitEquiv d k ⟨n, a⟩ := ⟨_, rfl⟩
  obtain ⟨⟨p, α⟩, ⟨q, γ⟩⟩ := s
  have hsymm : (allModeOccupationSplitEquiv d k).symm (⟨p, α⟩, ⟨q, γ⟩) = ⟨n, a⟩ := by
    rw [hs]
    exact (allModeOccupationSplitEquiv d k).symm_apply_apply _
  rw [allModeOccupationSplitEquiv_symm] at hsymm
  obtain ⟨hpq, hheq⟩ := Sigma.mk.inj_iff.mp hsymm
  subst hpq
  have ha : nestedOccupationConcat α γ = a := eq_of_heq hheq
  subst ha
  refine ⟨p, q, rfl, α, γ, hs.symm, ?_⟩
  rw [modeFactorOccupationBasis_coe, modeFactorOccupationBasis_coe, modeFactorOccupationBasis_coe]
  exact (binomialSymmetricSectorMultiplication_nested_occupations μ E α γ).symm

/-- The Fock vector `U⁻¹(x ⊗ b_γ)` of the Q2-003 intrinsic partial-trace predicate. -/
def nestedFockJoin (hE : Orthonormal ℂ E)
    (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (γ : AllModeOccupation k) :
    IntrinsicFiniteModeFock μ E :=
  (intrinsicNestedFockTensorEquiv μ E hE).symm
    ((x ⊗ₜ[ℂ] intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
      (nestedAddedFrame_orthonormal μ E hE) γ :
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
        IntrinsicFiniteModeFock μ (nestedAddedFrame μ E)) : IntrinsicNestedFockTensorSpace μ E)

theorem nestedFockJoin_coordinate (hE : Orthonormal ℂ E)
    (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (γ : AllModeOccupation k)
    (a : AllModeOccupation (d + k)) :
    inner ℂ (intrinsicAllOccupationBasis μ E hE a) (nestedFockJoin μ E hE x γ) =
      inner ℂ (intrinsicAllOccupationBasis μ (nestedKeptFrame μ E)
          (nestedKeptFrame_orthonormal μ E hE) (allModeOccupationSplitEquiv d k a).1) x *
        inner ℂ (intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
          (nestedAddedFrame_orthonormal μ E hE) (allModeOccupationSplitEquiv d k a).2)
          (intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
            (nestedAddedFrame_orthonormal μ E hE) γ) := by
  have h1 := intrinsicNestedFockTensorEquiv_coefficient μ E hE (nestedFockJoin μ E hE x γ)
    (allModeOccupationSplitEquiv d k a)
  have e : (allModeOccupationSplitEquiv d k).symm (allModeOccupationSplitEquiv d k a) = a :=
    Equiv.symm_apply_apply _ _
  have h2 : intrinsicNestedFockTensorEquiv μ E hE (nestedFockJoin μ E hE x γ) =
      ((x ⊗ₜ[ℂ] intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
        (nestedAddedFrame_orthonormal μ E hE) γ :
        IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
          IntrinsicFiniteModeFock μ (nestedAddedFrame μ E)) : IntrinsicNestedFockTensorSpace μ E) :=
    LinearIsometryEquiv.apply_symm_apply _ _
  have h3 : inner ℂ (intrinsicNestedTensorOccupationBasis μ E hE (allModeOccupationSplitEquiv d k a))
      (((x ⊗ₜ[ℂ] intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
        (nestedAddedFrame_orthonormal μ E hE) γ :
        IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
          IntrinsicFiniteModeFock μ (nestedAddedFrame μ E)) : IntrinsicNestedFockTensorSpace μ E)) =
      inner ℂ (intrinsicAllOccupationBasis μ E hE a) (nestedFockJoin μ E hE x γ) := by
    refine Eq.trans ?_ (h1.trans ?_)
    · exact congrArg (inner ℂ (intrinsicNestedTensorOccupationBasis μ E hE
        (allModeOccupationSplitEquiv d k a))) h2.symm
    · exact congrArg (fun z => inner ℂ (intrinsicAllOccupationBasis μ E hE z)
        (nestedFockJoin μ E hE x γ)) e
  rw [← h3]
  simp only [intrinsicNestedTensorOccupationBasis, completedOccupationTensorBasis_apply]
  rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]

theorem eq_of_basis_inner {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : OrthonormalBasis ι ℂ F) (x y : F) (h : ∀ i, inner ℂ (b i) x = inner ℂ (b i) y) : x = y := by
  rw [← b.sum_repr' x, ← b.sum_repr' y]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

theorem inner_allOccupation_single_same {e : Fin d → Lp ℂ 2 μ} (he : Orthonormal ℂ e) (n : ℕ)
    (α β : RealizedOccupation n d) :
    inner ℂ (intrinsicAllOccupationBasis μ e he ⟨n, α⟩) (intrinsicAllOccupationBasis μ e he ⟨n, β⟩) =
      inner ℂ (modeFactorOccupationBasis (n := n) μ e he α)
        (modeFactorOccupationBasis (n := n) μ e he β) := by
  rw [intrinsicAllOccupationBasis_apply, intrinsicAllOccupationBasis_apply, intrinsicAllOccupationVector,
    intrinsicAllOccupationVector, lp.inner_single_left, lp.single_apply_self]

theorem inner_allOccupation_x {e : Fin d → Lp ℂ 2 μ} (he : Orthonormal ℂ e) (n : ℕ)
    (α : RealizedOccupation n d) (x : IntrinsicFiniteModeFock μ e) :
    inner ℂ (intrinsicAllOccupationBasis μ e he ⟨n, α⟩) x =
      inner ℂ (modeFactorOccupationBasis (n := n) μ e he α) (x n) := by
  rw [intrinsicAllOccupationBasis_apply, intrinsicAllOccupationVector, lp.inner_single_left]

theorem joinKA_orthogonal (hE : Orthonormal ℂ E) (p' q' p q : ℕ) (hpq' : p' + q' = p + q)
    (hne : p' ≠ p)
    (f' : symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) p')
    (g' : symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q')
    (f : symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) p)
    (g : symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q) :
    inner ℂ (symCast μ hpq' (binMul μ p' q' (f' : SymmetricSector μ p') (g' : SymmetricSector μ q')))
      (binMul μ p q (f : SymmetricSector μ p) (g : SymmetricSector μ q)) = 0 := by
  have hA : ∀ s, (symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) s) ≤
      symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E))ᗮ s := fun s =>
    symmetricSubspace_mono' μ (nestedAdded_le_kept_orthogonal μ E hE) s
  have hx : symCast μ hpq' (binMul μ p' q' (f' : SymmetricSector μ p') (g' : SymmetricSector μ q')) ∈
      modeCountSector μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) (p + q) p' :=
    symCast_mem_count μ hpq' _ p' _
      (binMul_mem_count μ _ p' q' f' ⟨(g' : SymmetricSector μ q'), hA q' g'.2⟩)
  have hy : binMul μ p q (f : SymmetricSector μ p) (g : SymmetricSector μ q) ∈
      modeCountSector μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) (p + q) p :=
    binMul_mem_count μ _ p q f ⟨(g : SymmetricSector μ q), hA q g.2⟩
  have h1 : p' < p + q + 1 := by omega
  have h2 : p < p + q + 1 := by omega
  have hne' : (⟨p', h1⟩ : Fin (p + q + 1)) ≠ ⟨p, h2⟩ := fun h => hne (Fin.mk.inj h)
  exact (modeCountSector_orthogonal μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) (p + q))
    hne' ⟨_, hx⟩ ⟨_, hy⟩

theorem symSub_inner_coe (M : Submodule ℂ (Lp ℂ 2 μ)) (n : ℕ) (x y : symmetricSubspace μ M n) :
    inner ℂ x y = inner ℂ (x : SymmetricSector μ n) (y : SymmetricSector μ n) := rfl

theorem nestedFockJoin_component (hE : Orthonormal ℂ E)
    (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (p q : ℕ) (γ : RealizedOccupation q k) :
    (nestedFockJoin μ E hE x ⟨q, γ⟩) (p + q) =
      joinKA μ E p q (x p) (modeFactorOccupationBasis (n := q) μ (nestedAddedFrame μ E)
        (nestedAddedFrame_orthonormal μ E hE) γ) := by
  refine eq_of_basis_inner (modeFactorOccupationBasis (n := p + q) μ E hE) _ _ (fun a => ?_)
  have hL : inner ℂ (modeFactorOccupationBasis (n := p + q) μ E hE a)
      ((nestedFockJoin μ E hE x ⟨q, γ⟩) (p + q)) =
      inner ℂ (intrinsicAllOccupationBasis μ E hE ⟨p + q, a⟩) (nestedFockJoin μ E hE x ⟨q, γ⟩) :=
    (inner_allOccupation_x μ hE (p + q) a _).symm
  rw [hL, nestedFockJoin_coordinate]
  obtain ⟨p', q', hpq', α', γ', hsplit, hb⟩ := exists_nested_decomposition' μ E hE (p + q) a
  rw [hsplit]
  simp only []
  rw [inner_allOccupation_x]
  have hR0 : ∀ (f : symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) p)
      (g : symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q),
      inner ℂ (modeFactorOccupationBasis (n := p + q) μ E hE a) (joinKA μ E p q f g) =
        inner ℂ ((modeFactorOccupationBasis (n := p + q) μ E hE a : SymmetricSector μ (p + q)))
          (binMul μ p q (f : SymmetricSector μ p) (g : SymmetricSector μ q)) :=
    fun f g => symSub_inner_coe μ _ _ _ _
  refine Eq.trans ?_ ((hR0 (x p) (modeFactorOccupationBasis (n := q) μ (nestedAddedFrame μ E)
    (nestedAddedFrame_orthonormal μ E hE) γ)).trans
    (congrArg (fun z => inner ℂ z (binMul μ p q ((x p : symmetricSubspace μ
      (oneParticleModeSpace μ (nestedKeptFrame μ E)) p) : SymmetricSector μ p)
      ((modeFactorOccupationBasis (n := q) μ (nestedAddedFrame μ E)
        (nestedAddedFrame_orthonormal μ E hE) γ : symmetricSubspace μ
          (oneParticleModeSpace μ (nestedAddedFrame μ E)) q) : SymmetricSector μ q))) hb)).symm
  by_cases hp : p' = p
  · subst hp
    have hq : q' = q := by omega
    subst hq
    have hA : ∀ s, (symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) s) ≤
        symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E))ᗮ s := fun s =>
      symmetricSubspace_mono' μ (nestedAdded_le_kept_orthogonal μ E hE) s
    have h1 := binMul_inner_modeComplement μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) p' q'
      (modeFactorOccupationBasis (n := p') μ (nestedKeptFrame μ E)
          (nestedKeptFrame_orthonormal μ E hE) α') (x p')
      ⟨_, hA q' (modeFactorOccupationBasis (n := q') μ (nestedAddedFrame μ E)
          (nestedAddedFrame_orthonormal μ E hE) γ').2⟩
      ⟨_, hA q' (modeFactorOccupationBasis (n := q') μ (nestedAddedFrame μ E)
          (nestedAddedFrame_orthonormal μ E hE) γ).2⟩
    have h2 := inner_allOccupation_single_same μ (nestedAddedFrame_orthonormal μ E hE) q' γ' γ
    change _ = inner ℂ _ _ * inner ℂ _ _ at h1
    rw [h2]
    exact h1.symm
  · have hq : q' ≠ q := by omega
    rw [joinKA_orthogonal μ E hE p' q' p q hpq' hp _ _ _ _]
    have hne : (⟨q', γ'⟩ : AllModeOccupation k) ≠ ⟨q, γ⟩ := fun h => hq (congrArg Sigma.fst h)
    have h0 := (intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
      (nestedAddedFrame_orthonormal μ E hE)).orthonormal.inner_eq_zero hne
    rw [h0, mul_zero]

theorem nestedFockJoin_component_lt (hE : Orthonormal ℂ E)
    (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (q m : ℕ) (hm : m < q)
    (γ : RealizedOccupation q k) :
    (nestedFockJoin μ E hE x ⟨q, γ⟩) m = 0 := by
  refine eq_of_basis_inner (modeFactorOccupationBasis (n := m) μ E hE) _ _ (fun a => ?_)
  have hL : inner ℂ (modeFactorOccupationBasis (n := m) μ E hE a)
      ((nestedFockJoin μ E hE x ⟨q, γ⟩) m) =
      inner ℂ (intrinsicAllOccupationBasis μ E hE ⟨m, a⟩) (nestedFockJoin μ E hE x ⟨q, γ⟩) :=
    (inner_allOccupation_x μ hE m a _).symm
  rw [hL, nestedFockJoin_coordinate, inner_zero_right]
  obtain ⟨p', q', hpq', α', γ', hsplit, hb⟩ := exists_nested_decomposition' μ E hE m a
  rw [hsplit]
  have hne : (⟨q', γ'⟩ : AllModeOccupation k) ≠ ⟨q, γ⟩ := fun h => by
    have := congrArg Sigma.fst h
    simp only [] at this
    omega
  have h0 := (intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
    (nestedAddedFrame_orthonormal μ E hE)).orthonormal.inner_eq_zero hne
  simp only []
  rw [h0, mul_zero]

end LiebLiniger.FixedPeriod.Quantum
end
