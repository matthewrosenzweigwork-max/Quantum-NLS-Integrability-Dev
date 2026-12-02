import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Nested

/-! LLFP-Q2-010 support: reconstruction of a fixed-N state from its physical chart,
`ψ = ∑_m ∑_α τ_m(b_α, c_{m,α})`, and the resulting orthogonality test. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

theorem lp_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)] (x : lp G 2) :
    x = ∑ i, lp.single 2 i (x i) := by
  apply lp.ext
  funext j
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

section Generic
variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem finiteTensorBasisEquiv_reconstruct (b : OrthonormalBasis ι ℂ E)
    (χ : UniformSpace.Completion (E ⊗[ℂ] F)) :
    χ = ∑ i, ((b i ⊗ₜ[ℂ] (finiteTensorBasisEquiv b χ i) : E ⊗[ℂ] F) :
      UniformSpace.Completion (E ⊗[ℂ] F)) := by
  have h2 : χ = (finiteTensorBasisEquiv b).symm (finiteTensorBasisEquiv b χ) :=
    ((finiteTensorBasisEquiv b).symm_apply_apply χ).symm
  refine h2.trans ?_
  refine (congrArg (finiteTensorBasisEquiv b).symm (lp_eq_sum_single (finiteTensorBasisEquiv b χ))).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => finiteTensorBasisEquiv_symm_single b a _

end Generic

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

theorem fixedNModeCountEquiv_symm_single {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1))
    (x : modeCountSector μ (oneParticleModeSpace μ e) N m.val) :
    (fixedNModeCountEquiv μ e N).symm (lp.single 2 m x) = (x : SymmetricSector μ N) := by
  unfold fixedNModeCountEquiv
  let _ := oneParticleModeSpace_hasOrthogonalProjection μ e
  exact (modeCountSector_isHilbertSum μ (oneParticleModeSpace μ e) N).linearIsometryEquiv_symm_apply_single x

theorem fixedNModeCountEquiv_sum {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (ψ : SymmetricSector μ N) :
    ψ = ∑ m : Fin (N + 1),
      ((fixedNModeCountEquiv μ e N ψ m : modeCountSector μ (oneParticleModeSpace μ e) N m.val) :
        SymmetricSector μ N) := by
  classical
  have h1 : ψ = (fixedNModeCountEquiv μ e N).symm (fixedNModeCountEquiv μ e N ψ) :=
    ((fixedNModeCountEquiv μ e N).symm_apply_apply ψ).symm
  conv_lhs => rw [h1, lp_eq_sum_single (fixedNModeCountEquiv μ e N ψ)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => fixedNModeCountEquiv_symm_single μ e N m _

/-- The chart `χ ↦ Θ_m χ ∈ Sym^N` as a continuous linear map. -/
def fixedNTauCLM {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1)) :
    ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val) →L[ℂ]
      SymmetricSector μ N :=
  (modeCountSector μ (oneParticleModeSpace μ e) N m.val).subtypeL.comp
    (fixedNModeTensorEquiv μ e N m).toContinuousLinearEquiv.toContinuousLinearMap

theorem fixedNTauCLM_apply {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1))
    (χ : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val)) :
    fixedNTauCLM μ e N m χ =
      ((fixedNModeTensorEquiv μ e N m χ : modeCountSector μ (oneParticleModeSpace μ e) N m.val) :
        SymmetricSector μ N) := rfl

theorem fixedNChart_reconstruct {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (ψ : SymmetricSector μ N) (m : Fin (N + 1)) :
    ((fixedNModeCountEquiv μ e N ψ m : modeCountSector μ (oneParticleModeSpace μ e) N m.val) :
        SymmetricSector μ N) =
      ∑ a : RealizedOccupation m.val d,
        fixedNTau μ e N m (modeFactorOccupationBasis (n := m.val) μ e he a)
          (fixedNModeCoefficients μ e he N ψ m a) := by
  classical
  obtain ⟨χ, hχ⟩ : ∃ χ : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val),
      χ = (fixedNModeTensorEquiv μ e N m).symm (fixedNModeCountEquiv μ e N ψ m) := ⟨_, rfl⟩
  have h1 := finiteTensorBasisEquiv_reconstruct
    (modeFactorOccupationBasis (n := m.val) μ e he) χ
  have h3 : fixedNModeCountEquiv μ e N ψ m = fixedNModeTensorEquiv μ e N m χ := by
    rw [hχ]
    exact ((fixedNModeTensorEquiv μ e N m).apply_symm_apply _).symm
  have h4 : ((fixedNModeTensorEquiv μ e N m χ : modeCountSector μ (oneParticleModeSpace μ e) N m.val) :
      SymmetricSector μ N) = ∑ a : RealizedOccupation m.val d,
        fixedNTau μ e N m (modeFactorOccupationBasis (n := m.val) μ e he a)
          (fixedNModeCoefficients μ e he N ψ m a) := by
    rw [← fixedNTauCLM_apply, h1, map_sum]
    subst hχ
    rfl
  exact (congrArg (fun z : modeCountSector μ (oneParticleModeSpace μ e) N m.val =>
    (z : SymmetricSector μ N)) h3).trans h4

theorem inner_state_eq_zero {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (ψ y : SymmetricSector μ N)
    (hy : ∀ (n : ℕ) (hn : n < N + 1) (a : RealizedOccupation n d)
      (c : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - n)),
      inner ℂ y (fixedNTau μ e N ⟨n, hn⟩ (modeFactorOccupationBasis (n := n) μ e he a) c) = 0) :
    inner ℂ y ψ = 0 := by
  classical
  rw [fixedNModeCountEquiv_sum μ e N ψ, inner_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [fixedNChart_reconstruct μ e he N ψ m, inner_sum]
  exact Finset.sum_eq_zero fun a _ => hy m.val m.isLt a _

end LiebLiniger.FixedPeriod.Quantum
end
