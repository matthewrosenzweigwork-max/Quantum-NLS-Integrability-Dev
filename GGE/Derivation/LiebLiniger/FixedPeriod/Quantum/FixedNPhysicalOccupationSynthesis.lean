import LiebLiniger.FixedPeriod.Quantum.FixedNPhysicalOccupationSynthesisCore
import LiebLiniger.FixedPeriod.Quantum.MappedTensorBasisReconstruction

/-! Same original physical state reconstruction using the exact synthesis core
and the checked mapped-tensor reconstruction. SOURCE ONLY / UNCOMPILED. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

-- Same source-earned inherited bound as checked PhysicalOccupationMatrixUnit.
local instance synthesisConsumerCountFamily_isBoundedSMul {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (N : ℕ) :
    ∀ m : Fin (N + 1), IsBoundedSMul ℂ
      (modeCountSector μ (oneParticleModeSpace μ e) N m.val) :=
  fun m => IsBoundedSMul.of_norm_smul_le
    (α := ℂ) (β := modeCountSector μ (oneParticleModeSpace μ e) N m.val)
    (fun (c : ℂ) (x : modeCountSector μ (oneParticleModeSpace μ e) N m.val) => by
      change ‖c • (x : SymmetricSector μ N)‖ ≤ ‖c‖ * ‖(x : SymmetricSector μ N)‖
      exact norm_smul_le c (x : SymmetricSector μ N))

/-- One fixed physical count block, proved in its own bounded context. -/
private theorem synthesis_count_block {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (ψ : SymmetricSector μ N) (m : Fin (N + 1)) :
    (∑ α : RealizedOccupation m.val d,
      fixedNPhysicalOccupationSynthesis μ e he N ⟨m, α⟩
        (fixedNModeCoefficients μ e he N ψ m α)) =
      (fixedNModeCountEquiv μ e N).symm
        (lp.single 2 m (fixedNModeCountEquiv μ e N ψ m)) := by
  classical
  let K : Submodule ℂ (Lp ℂ 2 μ) := oneParticleModeSpace μ e
  let E : Type := ↥(symmetricSubspace μ K m.val)
  let F : Type := ↥(symmetricSubspace μ Kᗮ (N - m.val))
  letI : InnerProductSpace ℂ E := Submodule.innerProductSpace (symmetricSubspace μ K m.val)
  letI : InnerProductSpace ℂ F := Submodule.innerProductSpace (symmetricSubspace μ Kᗮ (N - m.val))
  let b : OrthonormalBasis (RealizedOccupation m.val d) ℂ E :=
    modeFactorOccupationBasis (n := m.val) μ e he
  let χ : UniformSpace.Completion (E ⊗[ℂ] F) :=
    (fixedNModeTensorEquiv μ e N m).symm (fixedNModeCountEquiv μ e N ψ m)
  let T : UniformSpace.Completion (E ⊗[ℂ] F) →L[ℂ]
      modeCountSector μ (oneParticleModeSpace μ e) N m.val :=
    (fixedNModeTensorEquiv μ e N m).toContinuousLinearEquiv.toContinuousLinearMap
  let S : modeCountSector μ (oneParticleModeSpace μ e) N m.val →L[ℂ]
      lp (fun k : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N k.val) 2 :=
    lp.singleContinuousLinearMap ℂ
      (fun k : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N k.val) 2 m
  let U : lp (fun k : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N k.val) 2
      →L[ℂ] SymmetricSector μ N :=
    (fixedNModeCountEquiv μ e N).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hsum := fixedNPhysicalOccupationSynthesis_sum_composition μ e he N m
    (fun α => fixedNModeCoefficients μ e he N ψ m α)
  have hgeneric := finiteTensorBasis_mappedTriple_reconstruction
    (G := modeCountSector μ (oneParticleModeSpace μ e) N m.val)
    (H := lp (fun k : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N k.val) 2)
    (Z := SymmetricSector μ N) b χ T S U
  have hfinite :
      (∑ α : RealizedOccupation m.val d,
        (U.comp (S.comp (T.comp (finiteTensorBasisInclusion (E := E) (F := F) b α).toContinuousLinearMap)))
          (fixedNModeCoefficients μ e he N ψ m α)) = U (S (T χ)) := hgeneric
  have ht : T χ = fixedNModeCountEquiv μ e N ψ m :=
    (fixedNModeTensorEquiv μ e N m).apply_symm_apply _
  exact hsum.trans (hfinite.trans
    (congrArg (fun z : modeCountSector μ (oneParticleModeSpace μ e) N m.val => U (S z)) ht))

/-- The original spatial psi is recovered through the source-normalized physical
mode/complement multiplication, not through a newly assumed tensor identity. -/
theorem fixedNPhysicalOccupationSynthesis_reconstruct {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (ψ : SymmetricSector μ N) :
    (∑ a : FixedNModeOccupationIndex N d,
      fixedNPhysicalOccupationSynthesis μ e he N a
        (fixedNModeCoefficients μ e he N ψ a.1 a.2)) = ψ := by
  classical
  have hcount :
      (∑ m : Fin (N + 1), lp.single
        (E := fun k : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N k.val)
        2 m (fixedNModeCountEquiv μ e N ψ m)) = fixedNModeCountEquiv μ e N ψ := by
    apply lp.ext
    funext m
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
    simp
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ m : Fin (N + 1), (fixedNModeCountEquiv μ e N).symm
        (lp.single 2 m (fixedNModeCountEquiv μ e N ψ m)) := by
      apply Finset.sum_congr rfl
      intro m hm
      exact synthesis_count_block μ e he N ψ m
    _ = (fixedNModeCountEquiv μ e N).symm
        (∑ m : Fin (N + 1), lp.single 2 m (fixedNModeCountEquiv μ e N ψ m)) := by
      exact (map_sum
        (fixedNModeCountEquiv μ e N).symm.toContinuousLinearEquiv.toContinuousLinearMap
        (fun m : Fin (N + 1) => lp.single
          (E := fun k : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N k.val)
          2 m (fixedNModeCountEquiv μ e N ψ m)) Finset.univ).symm
    _ = ψ := by rw [hcount, LinearIsometryEquiv.symm_apply_apply]

end LiebLiniger.FixedPeriod.Quantum
