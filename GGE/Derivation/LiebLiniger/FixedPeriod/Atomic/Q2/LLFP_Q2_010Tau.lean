import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_008
import LiebLiniger.FixedPeriod.Quantum.NestedFixedNOccupationProduct
import LiebLiniger.FixedPeriod.Quantum.Q2003ConstructedPartialTraceDuality

/-! LLFP-Q2-010 support: the physical fixed-N tensor chart `τ` of a frame, the identification of
the Q2-001 environment coefficients with partial inner products of the state, and the resulting
quadratic form of the fixed-N reduced operator. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Cast between symmetric sectors of equal degree. -/
def symCast {a b : ℕ} (h : a = b) : SymmetricSector μ a ≃ₗᵢ[ℂ] SymmetricSector μ b := by
  subst h
  exact LinearIsometryEquiv.refl ℂ _

theorem eqMp_countEquiv_apply {m : ℕ} (K : Submodule ℂ (Lp ℂ 2 μ)) {n n' : ℕ} (h : n = n')
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    (Φ : T ≃ₗᵢ[ℂ] modeCountSector μ K n m) (x : T) :
    (((Eq.mp (congrArg (fun n : ℕ => T ≃ₗᵢ[ℂ] modeCountSector μ K n m) h) Φ) x :
        modeCountSector μ K n' m) : SymmetricSector μ n') =
      symCast μ h (Φ x : SymmetricSector μ n) := by
  subst h
  rfl

theorem modeComplementMultiplication_tmul (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ)
    (f : symmetricSubspace μ K p) (w : symmetricSubspace μ Kᗮ k) :
    modeComplementMultiplication μ K p k
        (((f ⊗ₜ[ℂ] w : symmetricSubspace μ K p ⊗[ℂ] symmetricSubspace μ Kᗮ k) :
          ModeComplementTensorSpace μ K p k)) =
      binomialSymmetricSectorMultiplication μ p k
        (((f : SymmetricSector μ p) ⊗ₜ[ℂ] (w : SymmetricSector μ k) :
          SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k) :
          UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k)) := by
  change binomialSymmetricSectorMultiplication μ p k
    ((TensorProduct.mapIsometry (𝕜 := ℂ) (symmetricSubspaceInclusion μ K p)
      (symmetricSubspaceInclusion μ Kᗮ k)).completion _) = _
  rw [LinearIsometry.completion_apply_coe, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul]
  rfl

theorem fixedNModeTensorEquiv_tmul {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1))
    (f : symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (w : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
    ((fixedNModeTensorEquiv μ e N m
        (((f ⊗ₜ[ℂ] w : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
          symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
          ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val))) :
        modeCountSector μ (oneParticleModeSpace μ e) N m.val) : SymmetricSector μ N) =
      symCast μ (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt))
        (binomialSymmetricSectorMultiplication μ m.val (N - m.val)
          (((f : SymmetricSector μ m.val) ⊗ₜ[ℂ] (w : SymmetricSector μ (N - m.val)) :
            SymmetricSector μ m.val ⊗[ℂ] SymmetricSector μ (N - m.val)) :
            UniformSpace.Completion (SymmetricSector μ m.val ⊗[ℂ]
              SymmetricSector μ (N - m.val)))) := by
  unfold fixedNModeTensorEquiv
  rw [eqMp_countEquiv_apply μ (oneParticleModeSpace μ e)
    (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt))]
  congr 1
  exact modeComplementMultiplication_tmul μ _ _ _ f w

theorem fixedNModeCountEquiv_inner_map {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ)
    (u v : SymmetricSector μ N) :
    inner ℂ (fixedNModeCountEquiv μ e N u) (fixedNModeCountEquiv μ e N v) = inner ℂ u v := by
  simp only [inner_eq_sum_norm_sq_div_four, ← map_add, ← map_sub, ← map_smul,
    (fixedNModeCountEquiv μ e N).norm_map]

theorem fixedNModeTensorEquiv_inner_map {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1))
    (u v : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val)) :
    inner ℂ (fixedNModeTensorEquiv μ e N m u) (fixedNModeTensorEquiv μ e N m v) =
      inner ℂ u v := by
  have hd : ∀ u v : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val),
      ‖fixedNModeTensorEquiv μ e N m u - fixedNModeTensorEquiv μ e N m v‖ = ‖u - v‖ := fun u v => by
    simpa only [dist_eq_norm] using (fixedNModeTensorEquiv μ e N m).isometry.dist_eq u v
  simp only [inner_eq_sum_norm_sq_div_four, ← map_add, ← map_smul,
    (fixedNModeTensorEquiv μ e N m).norm_map, hd]

/-- The fixed-N physical tensor chart `τ`: mode block `f` and complement block `w` give an
actual vector of the `N`-particle symmetric sector. -/
def fixedNTau {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1))
    (f : symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (w : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) : SymmetricSector μ N :=
  (fixedNModeTensorEquiv μ e N m
    (((f ⊗ₜ[ℂ] w : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
      symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
      ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val))) :
    modeCountSector μ (oneParticleModeSpace μ e) N m.val)

theorem fixedNTau_inner {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1))
    (f f' : symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (w w' : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
    inner ℂ (fixedNTau μ e N m f w) (fixedNTau μ e N m f' w') = inner ℂ f f' * inner ℂ w w' := by
  let x : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val) :=
    ((f ⊗ₜ[ℂ] w : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
      symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
      ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val))
  let y : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val) :=
    ((f' ⊗ₜ[ℂ] w' : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
      symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
      ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val))
  have h1 := fixedNModeTensorEquiv_inner_map μ e N m x y
  have h2 : inner ℂ x y =
      inner ℂ (f ⊗ₜ[ℂ] w : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
        symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val))
        (f' ⊗ₜ[ℂ] w' : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
        symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :=
    UniformSpace.Completion.inner_coe _ _
  have h3 : inner ℂ (f ⊗ₜ[ℂ] w : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
        symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val))
        (f' ⊗ₜ[ℂ] w' : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
        symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) =
      inner ℂ f f' * inner ℂ w w' := TensorProduct.inner_tmul _ _ _ _ _
  exact h1.trans (h2.trans h3)

theorem fixedNTau_orthogonal {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m m' : Fin (N + 1))
    (hm : m ≠ m')
    (f : symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (f' : symmetricSubspace μ (oneParticleModeSpace μ e) m'.val)
    (w : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val))
    (w' : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m'.val)) :
    inner ℂ (fixedNTau μ e N m f w) (fixedNTau μ e N m' f' w') = 0 := by
  have h := (modeCountSector_orthogonal μ (oneParticleModeSpace μ e) N) hm
    ((fixedNModeTensorEquiv μ e N m (((f ⊗ₜ[ℂ] w : _) : ModeComplementTensorSpace μ _ _ _))))
    ((fixedNModeTensorEquiv μ e N m' (((f' ⊗ₜ[ℂ] w' : _) : ModeComplementTensorSpace μ _ _ _))))
  exact h

theorem fixedNTau_add_left {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1))
    (f f' : symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (w : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
    fixedNTau μ e N m (f + f') w = fixedNTau μ e N m f w + fixedNTau μ e N m f' w := by
  unfold fixedNTau
  simp only [TensorProduct.add_tmul, UniformSpace.Completion.coe_add, map_add, Submodule.coe_add]

theorem fixedNTau_smul_left {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1)) (c : ℂ)
    (f : symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (w : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
    fixedNTau μ e N m (c • f) w = c • fixedNTau μ e N m f w := by
  unfold fixedNTau
  simp only [← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul, map_smul,
    Submodule.coe_smul]

theorem fixedNModeCountEquiv_inner {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ)
    (ψ : SymmetricSector μ N) (m : Fin (N + 1))
    (x : modeCountSector μ (oneParticleModeSpace μ e) N m.val) :
    inner ℂ (x : SymmetricSector μ N) ψ = inner ℂ x (fixedNModeCountEquiv μ e N ψ m) := by
  have h : (x : SymmetricSector μ N) = (fixedNModeCountEquiv μ e N).symm (lp.single 2 m x) := by
    unfold fixedNModeCountEquiv
    let _ := oneParticleModeSpace_hasOrthogonalProjection μ e
    exact ((modeCountSector_isHilbertSum μ (oneParticleModeSpace μ e) N).linearIsometryEquiv_symm_apply_single x).symm
  have hC : fixedNModeCountEquiv μ e N (x : SymmetricSector μ N) = lp.single 2 m x := by
    conv_lhs => rw [h]
    exact (fixedNModeCountEquiv μ e N).apply_symm_apply _
  calc inner ℂ (x : SymmetricSector μ N) ψ
      = inner ℂ (fixedNModeCountEquiv μ e N (x : SymmetricSector μ N))
          (fixedNModeCountEquiv μ e N ψ) := (fixedNModeCountEquiv_inner_map μ e N _ _).symm
    _ = inner ℂ (lp.single 2 m x) (fixedNModeCountEquiv μ e N ψ) := by rw [hC]
    _ = inner ℂ x (fixedNModeCountEquiv μ e N ψ m) := lp.inner_single_left _ _ _

end LiebLiniger.FixedPeriod.Quantum
end
