import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Tau

/-! LLFP-Q2-010 support: Q2-001 environment coefficients are partial inner products of the state
(`⟪w, c_{m,α}⟫ = ⟪τ(b_α, w), ψ⟫`), and the fixed-N reduced operator has the basis-free quadratic form
`⟪v, R v⟫ = ∑_m ‖κ_m(v_m)‖²`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

section Generic
variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem finiteTensorBasisEquiv_inner_map (b : OrthonormalBasis ι ℂ E)
    (x y : UniformSpace.Completion (E ⊗[ℂ] F)) :
    inner ℂ (finiteTensorBasisEquiv b x) (finiteTensorBasisEquiv b y) = inner ℂ x y := by
  simp only [inner_eq_sum_norm_sq_div_four, ← map_add, ← map_sub, ← map_smul,
    (finiteTensorBasisEquiv b).norm_map]

end Generic

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

theorem fixedNModeCoefficients_inner {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (N : ℕ) (ψ : SymmetricSector μ N) (m : Fin (N + 1))
    (α : RealizedOccupation m.val d)
    (w : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
    inner ℂ w (fixedNModeCoefficients μ e he N ψ m α) =
      inner ℂ (fixedNTau μ e N m (modeFactorOccupationBasis (n := m.val) μ e he α) w) ψ := by
  classical
  let b := modeFactorOccupationBasis (n := m.val) μ e he
  let χ : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val) :=
    (fixedNModeTensorEquiv μ e N m).symm (fixedNModeCountEquiv μ e N ψ m)
  let y : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val) :=
    ((b α ⊗ₜ[ℂ] w : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
      symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
      ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val))
  have h1 : inner ℂ w (fixedNModeCoefficients μ e he N ψ m α) =
      inner ℂ (lp.single 2 α w) (finiteTensorBasisEquiv b χ) :=
    (lp.inner_single_left α w (finiteTensorBasisEquiv b χ)).symm
  have h2 : inner ℂ (lp.single 2 α w) (finiteTensorBasisEquiv b χ) = inner ℂ y χ := by
    have hy : (finiteTensorBasisEquiv b).symm (lp.single 2 α w) = y :=
      finiteTensorBasisEquiv_symm_single b α w
    have h5 := finiteTensorBasisEquiv_inner_map b
      ((finiteTensorBasisEquiv b).symm (lp.single 2 α w)) χ
    have e1 : finiteTensorBasisEquiv b ((finiteTensorBasisEquiv b).symm (lp.single 2 α w)) =
        lp.single 2 α w := LinearIsometryEquiv.apply_symm_apply _ _
    exact (congrArg (fun z => inner ℂ z (finiteTensorBasisEquiv b χ)) e1.symm).trans
      (h5.trans (congrArg (fun z => inner ℂ z χ) hy))
  have h3 : inner ℂ y χ = inner ℂ (fixedNModeTensorEquiv μ e N m y)
      (fixedNModeCountEquiv μ e N ψ m) := by
    have e2 : fixedNModeTensorEquiv μ e N m χ = fixedNModeCountEquiv μ e N ψ m :=
      LinearIsometryEquiv.apply_symm_apply _ _
    exact (fixedNModeTensorEquiv_inner_map μ e N m y χ).symm.trans
      (congrArg (fun z => inner ℂ (fixedNModeTensorEquiv μ e N m y) z) e2)
  have h4 := fixedNModeCountEquiv_inner μ e N ψ m (fixedNModeTensorEquiv μ e N m y)
  exact h1.trans (h2.trans (h3.trans h4.symm))

/-- `f ↦ τ(f, w)` is linear. -/
def fixedNTauLeft {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1))
    (w : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
    symmetricSubspace μ (oneParticleModeSpace μ e) m.val →ₗ[ℂ] SymmetricSector μ N where
  toFun f := fixedNTau μ e N m f w
  map_add' f f' := fixedNTau_add_left μ e N m f f' w
  map_smul' c f := fixedNTau_smul_left μ e N m c f w

/-- The conjugate-linear partial inner product of the state with a mode block `f`:
`κ_m(f) = ∑_α conj⟪b_α, f⟫ c_{m,α}`. -/
def fixedNKappa {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (ψ : SymmetricSector μ N) (m : Fin (N + 1))
    (f : symmetricSubspace μ (oneParticleModeSpace μ e) m.val) :
    symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val) :=
  ∑ α : RealizedOccupation m.val d,
    (starRingEnd ℂ) (inner ℂ (modeFactorOccupationBasis (n := m.val) μ e he α) f) •
      fixedNModeCoefficients μ e he N ψ m α

theorem fixedNKappa_inner {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (ψ : SymmetricSector μ N) (m : Fin (N + 1))
    (f : symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (w : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
    inner ℂ w (fixedNKappa μ e he N ψ m f) = inner ℂ (fixedNTau μ e N m f w) ψ := by
  classical
  let b := modeFactorOccupationBasis (n := m.val) μ e he
  have hf : f = ∑ α, inner ℂ (b α) f • b α := (b.sum_repr' f).symm
  have hτ : fixedNTau μ e N m f w = ∑ α, inner ℂ (b α) f • fixedNTau μ e N m (b α) w := by
    have := map_sum (fixedNTauLeft μ e N m w) (fun α => inner ℂ (b α) f • b α) Finset.univ
    simp only [map_smul] at this
    calc fixedNTau μ e N m f w = fixedNTauLeft μ e N m w f := rfl
      _ = fixedNTauLeft μ e N m w (∑ α, inner ℂ (b α) f • b α) := congrArg _ hf
      _ = _ := this
  unfold fixedNKappa
  rw [inner_sum, hτ, sum_inner]
  refine Finset.sum_congr rfl fun α _ => ?_
  calc inner ℂ w ((starRingEnd ℂ) (inner ℂ (b α) f) • fixedNModeCoefficients μ e he N ψ m α)
      = (starRingEnd ℂ) (inner ℂ (b α) f) * inner ℂ w (fixedNModeCoefficients μ e he N ψ m α) :=
        inner_smul_right _ _ _
    _ = (starRingEnd ℂ) (inner ℂ (b α) f) * inner ℂ (fixedNTau μ e N m (b α) w) ψ := by
        rw [fixedNModeCoefficients_inner]
    _ = inner ℂ (inner ℂ (b α) f • fixedNTau μ e N m (b α) w) ψ :=
        (inner_smul_left _ _ _).symm

theorem fixedNReduced_quadratic_re {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (ψ : SymmetricSector μ N) (v : IntrinsicFiniteModeFock μ e) :
    (inner ℂ v (intrinsicFixedNReducedOperator μ e he N ψ v)).re =
      ∑ m : Fin (N + 1), ‖fixedNKappa μ e he N ψ m (v m.val)‖ ^ 2 := by
  classical
  rw [intrinsicFixedNReducedOperator_quadratic, Complex.ofReal_re]
  set S := ∑ a : FixedNModeOccupationIndex N d,
    (starRingEnd ℂ) (inner ℂ (intrinsicFixedNOccupationVector μ e he N a) v) •
      fixedNEnvironmentCoefficient μ e he N ψ a with hS
  rw [← lp_fintype_sum_norm_sq S]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 2
  rw [hS]
  simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, fixedNKappa]
  rw [Fintype.sum_sigma, Finset.sum_eq_single m]
  · refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    · congr 1
      exact lp.inner_single_left (G := fun n : ℕ => symmetricSubspace μ (oneParticleModeSpace μ e) n)
        m.val _ v
    · exact lp.single_apply_self (E := fun k : Fin (N + 1) =>
        symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - k.val)) 2 m _
  · intro m' _ hm'
    refine Finset.sum_eq_zero fun α _ => ?_
    have : (fixedNEnvironmentCoefficient μ e he N ψ ⟨m', α⟩ : FixedNComplementEnvironment μ e N) m
        = 0 := lp.single_apply_ne (E := fun k : Fin (N + 1) =>
        symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - k.val)) 2 m' _ (Ne.symm hm') |>.symm ▸ rfl
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ m) h

end LiebLiniger.FixedPeriod.Quantum
end
