import LiebLiniger.FixedPeriod.Quantum.FixedNReducedMatrix
import LiebLiniger.FixedPeriod.Quantum.FiniteTensorContraction

/-! Actual spatial finite-mode matrix units and the same physical state's
reduced matrix. The operator is defined through the EXISTING physical count
and spatial tensor unitaries, independently of the new global tensor state.
UNCOMPILED author candidate. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

section ActualTensorAction
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Literal bounded A tensor identity on the actual completed Hilbert tensor. -/
def completedTensorLeftObservable (A : E →L[ℂ] E) :
    UniformSpace.Completion (E ⊗[ℂ] F) →L[ℂ]
      UniformSpace.Completion (E ⊗[ℂ] F) :=
  ((UniformSpace.Completion.toComplL : (E ⊗[ℂ] F) →L[ℂ]
      UniformSpace.Completion (E ⊗[ℂ] F)).comp
    (TensorProduct.mapL A (ContinuousLinearMap.id ℂ F))).fromCompletion

theorem completedTensorLeftObservable_tmul (A : E →L[ℂ] E) (u : E) (v : F) :
    completedTensorLeftObservable (F := F) A
      ((u ⊗ₜ[ℂ] v : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) =
      ((A u ⊗ₜ[ℂ] v : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) := by
  rw [completedTensorLeftObservable, ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

/-- Actual rank-one action on the spatial tensor state gives BOTH offdiagonal
complement correlations, with the source first-entry-conjugate convention. -/
theorem completedTensor_matrixUnit_expectation {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (χ : UniformSpace.Completion (E ⊗[ℂ] F)) (a c : ι) :
    inner ℂ χ (completedTensorLeftObservable (F := F) (InnerProductSpace.rankOne ℂ (b a) (b c)) χ) =
      inner ℂ (finiteTensorBasisEquiv b χ a) (finiteTensorBasisEquiv b χ c) := by
  classical
  have hχ := finiteTensorBasis_reconstruction b χ
  have heq := congrArg₂
    (fun u v : UniformSpace.Completion (E ⊗[ℂ] F) =>
      inner ℂ u (completedTensorLeftObservable (F := F)
        (InnerProductSpace.rankOne ℂ (b a) (b c)) v)) hχ hχ
  refine heq.trans ?_
  rw [map_sum, sum_inner]
  simp_rw [inner_sum, completedTensorLeftObservable_tmul,
    UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul,
    InnerProductSpace.rankOne_apply, inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal]
  simp
end ActualTensorAction

-- Prove the literal single-summand Gram identity on an arbitrary family,
-- before specializing to the large physical coefficient definitions.
private theorem lp_inner_single_same {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (i : ι) (a b : G i) :
    inner ℂ (lp.single (E := G) 2 i a) (lp.single (E := G) 2 i b) = inner ℂ a b := by
  rw [lp.inner_single_left]
  exact congrArg (fun v : G i => inner ℂ a v) (lp.single_apply_self (E := G) 2 i b)

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

-- Expose the dependent family instance once, rather than searching under the
-- nested continuous-map composition.
local instance countFamily_isBoundedSMul {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) :
    ∀ m : Fin (N + 1), IsBoundedSMul ℂ
      (modeCountSector μ (oneParticleModeSpace μ e) N m.val) :=
  fun m => IsBoundedSMul.of_norm_smul_le
    (α := ℂ) (β := modeCountSector μ (oneParticleModeSpace μ e) N m.val)
    (fun (c : ℂ) (x : modeCountSector μ (oneParticleModeSpace μ e) N m.val) => by
      change ‖c • (x : SymmetricSector μ N)‖ ≤ ‖c‖ * ‖(x : SymmetricSector μ N)‖
      exact norm_smul_le c (x : SymmetricSector μ N))

/-- Original-spatial-sector compression of the genuine mode observable
|alpha><beta| tensor identity on the complementary factor, in physical count m.
Its definition does NOT mention fixedNGlobalFactorState, the reduced matrix,
or any target expectation. The tensor unitary contains the source binomial
normalization already proved for spatial mode/complement multiplication. -/
def physicalFixedNModeMatrixUnit {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) (m : Fin (N + 1))
    (α β : RealizedOccupation m.val d) : SymmetricSector μ N →L[ℂ] SymmetricSector μ N :=
  (fixedNModeCountEquiv μ e N).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.singleContinuousLinearMap ℂ
      (fun k : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N k.val) 2 m).comp
      ((fixedNModeTensorEquiv μ e N m).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((completedTensorLeftObservable
          (F := symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val))
          (InnerProductSpace.rankOne ℂ (modeFactorOccupationBasis (n := m.val) μ e he α)
            (modeFactorOccupationBasis (n := m.val) μ e he β))).comp
          ((fixedNModeTensorEquiv μ e N m).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((lp.evalCLM ℂ
              (fun k : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N k.val) 2 m).comp
              (fixedNModeCountEquiv μ e N).toContinuousLinearEquiv.toContinuousLinearMap)))))

/-- The physical operator has exactly its independently specified count action. -/
theorem physicalFixedNModeMatrixUnit_count {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) (m : Fin (N + 1))
    (α β : RealizedOccupation m.val d) (ψ : SymmetricSector μ N) :
    fixedNModeCountEquiv μ e N (physicalFixedNModeMatrixUnit μ e he N m α β ψ) =
      lp.single 2 m (fixedNModeTensorEquiv μ e N m
        (completedTensorLeftObservable
          (F := symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val))
          (InnerProductSpace.rankOne ℂ (modeFactorOccupationBasis (n := m.val) μ e he α)
            (modeFactorOccupationBasis (n := m.val) μ e he β))
          ((fixedNModeTensorEquiv μ e N m).symm (fixedNModeCountEquiv μ e N ψ m)))) := by
  simp only [physicalFixedNModeMatrixUnit, ContinuousLinearMap.comp_apply]
  exact (fixedNModeCountEquiv μ e N).apply_symm_apply _

/-- SAME-COUNT OFFDIAGONAL physical mode matrix units compute the actual
complement coefficient correlations of original psi, not only number moments. -/
theorem physicalFixedNModeMatrixUnit_expectation {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) (m : Fin (N + 1))
    (α β : RealizedOccupation m.val d) (ψ : SymmetricSector μ N) :
    inner ℂ ψ (physicalFixedNModeMatrixUnit μ e he N m α β ψ) =
      fixedNReducedMatrix μ e he N ψ ⟨m, β⟩ ⟨m, α⟩ := by
  classical
  let χ : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val) :=
    (fixedNModeTensorEquiv μ e N m).symm (fixedNModeCountEquiv μ e N ψ m)
  let A := InnerProductSpace.rankOne ℂ (modeFactorOccupationBasis (n := m.val) μ e he α)
    (modeFactorOccupationBasis (n := m.val) μ e he β)
  have hcount (u v : SymmetricSector μ N) :
      inner ℂ (fixedNModeCountEquiv μ e N u) (fixedNModeCountEquiv μ e N v) =
        inner ℂ u v := by
    simp only [inner_eq_sum_norm_sq_div_four, ← map_add, ← map_sub, ← map_smul,
      (fixedNModeCountEquiv μ e N).norm_map]
  rw [← hcount ψ (physicalFixedNModeMatrixUnit μ e he N m α β ψ),
    physicalFixedNModeMatrixUnit_count, lp.inner_single_right]
  change inner ℂ (fixedNModeCountEquiv μ e N ψ m)
    (fixedNModeTensorEquiv μ e N m (completedTensorLeftObservable A χ)) = _
  have hc : fixedNModeCountEquiv μ e N ψ m = fixedNModeTensorEquiv μ e N m χ :=
    ((fixedNModeTensorEquiv μ e N m).apply_symm_apply _).symm
  have htensor (u v : ModeComplementTensorSpace μ (oneParticleModeSpace μ e)
      m.val (N - m.val)) :
      inner ℂ (fixedNModeTensorEquiv μ e N m u) (fixedNModeTensorEquiv μ e N m v) =
        inner ℂ u v := by
    have hdist (a b : ModeComplementTensorSpace μ (oneParticleModeSpace μ e)
        m.val (N - m.val)) :
        ‖fixedNModeTensorEquiv μ e N m a - fixedNModeTensorEquiv μ e N m b‖ = ‖a - b‖ := by
      simpa only [dist_eq_norm] using (fixedNModeTensorEquiv μ e N m).isometry.dist_eq a b
    simp only [inner_eq_sum_norm_sq_div_four, ← map_add, ← map_smul,
      (fixedNModeTensorEquiv μ e N m).norm_map, hdist]
  have hmatrix : inner ℂ χ (completedTensorLeftObservable A χ) =
      inner ℂ (fixedNModeCoefficients μ e he N ψ m α)
        (fixedNModeCoefficients μ e he N ψ m β) :=
    completedTensor_matrixUnit_expectation
      (modeFactorOccupationBasis (n := m.val) μ e he) χ α β
  have hreduced : fixedNReducedMatrix μ e he N ψ ⟨m, β⟩ ⟨m, α⟩ =
      inner ℂ (fixedNModeCoefficients μ e he N ψ m α)
        (fixedNModeCoefficients μ e he N ψ m β) := by
    change inner ℂ
      (lp.single (E := fun k : Fin (N + 1) =>
        symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - k.val))
        2 m (fixedNModeCoefficients μ e he N ψ m α))
      (lp.single (E := fun k : Fin (N + 1) =>
        symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - k.val))
        2 m (fixedNModeCoefficients μ e he N ψ m β)) = _
    exact lp_inner_single_same
      (G := fun k : Fin (N + 1) =>
        symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - k.val)) m
      (fixedNModeCoefficients μ e he N ψ m α) (fixedNModeCoefficients μ e he N ψ m β)
  calc
    inner ℂ (fixedNModeCountEquiv μ e N ψ m)
        (fixedNModeTensorEquiv μ e N m (completedTensorLeftObservable A χ)) =
      inner ℂ (fixedNModeTensorEquiv μ e N m χ)
        (fixedNModeTensorEquiv μ e N m (completedTensorLeftObservable A χ)) :=
      congrArg (fun u : modeCountSector μ (oneParticleModeSpace μ e) N m.val =>
        inner ℂ u (fixedNModeTensorEquiv μ e N m (completedTensorLeftObservable A χ))) hc
    _ = inner ℂ χ (completedTensorLeftObservable A χ) :=
      htensor χ (completedTensorLeftObservable A χ)
    _ = inner ℂ (fixedNModeCoefficients μ e he N ψ m α)
        (fixedNModeCoefficients μ e he N ψ m β) := hmatrix
    _ = fixedNReducedMatrix μ e he N ψ ⟨m, β⟩ ⟨m, α⟩ := hreduced.symm

/-- Different PH counts have orthogonal COMPLEMENT particle-number sectors in
this same fixed-N state; hence all cross-count reduced correlations vanish. -/
theorem fixedNReducedMatrix_off_count {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (a b : FixedNModeOccupationIndex N d) (h : a.1 ≠ b.1) :
    fixedNReducedMatrix μ e he N ψ a b = 0 := by
  change inner ℂ (fixedNEnvironmentCoefficient μ e he N ψ b)
    (fixedNEnvironmentCoefficient μ e he N ψ a) = 0
  unfold fixedNEnvironmentCoefficient
  rw [lp.inner_single_left, lp.single_apply_ne 2 a.1 _ (Ne.symm h), inner_zero_right]

end LiebLiniger.FixedPeriod.Quantum
