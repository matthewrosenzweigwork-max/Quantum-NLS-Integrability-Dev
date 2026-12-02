import LiebLiniger.FixedPeriod.Quantum.FixedNReducedMatrix
import LiebLiniger.FixedPeriod.Quantum.FiniteTensorContraction
import LiebLiniger.FixedPeriod.Quantum.MappedTensorBasisReconstruction

/-! Material mapped-tensor reconstruction consumer of the exact reviewed
67ce public synthesis/reconstruction ABI. The original public synthesis data
and apply command are retained byte-for-byte. The clean map and evaluation
bindings are source only until their direct artifact gates succeed. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

-- Same source-earned inherited bound as checked PhysicalOccupationMatrixUnit.
local instance synthesisCountFamily_isBoundedSMul {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (N : ℕ) :
    ∀ m : Fin (N + 1), IsBoundedSMul ℂ
      (modeCountSector μ (oneParticleModeSpace μ e) N m.val) :=
  fun m => IsBoundedSMul.of_norm_smul_le
    (α := ℂ) (β := modeCountSector μ (oneParticleModeSpace μ e) N m.val)
    (fun (c : ℂ) (x : modeCountSector μ (oneParticleModeSpace μ e) N m.val) => by
      change ‖c • (x : SymmetricSector μ N)‖ ≤ ‖c‖ * ‖(x : SymmetricSector μ N)‖
      exact norm_smul_le c (x : SymmetricSector μ N))

/-- Source physical synthesis of an occupation tensor and a complementary
(N-m)-particle vector. This map uses the already constructed spatial
mode/complement unitary and the inverse ACTUAL count decomposition. -/
def fixedNPhysicalOccupationSynthesis {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) (a : FixedNModeOccupationIndex N d) :
    symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - a.1.val) →L[ℂ]
      SymmetricSector μ N :=
  (fixedNModeCountEquiv μ e N).symm.toContinuousLinearEquiv.toContinuousLinearMap |>.comp
    ((lp.singleContinuousLinearMap ℂ
      (fun m : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N m.val) 2 a.1).comp
      ((fixedNModeTensorEquiv μ e N a.1).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (finiteTensorBasisInclusion (modeFactorOccupationBasis (n := a.1.val) μ e he) a.2).toContinuousLinearMap))

/-- Literal spatial meaning of that synthesis, before any state is chosen. -/
theorem fixedNPhysicalOccupationSynthesis_apply {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) (a : FixedNModeOccupationIndex N d)
    (c : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - a.1.val)) :
    fixedNPhysicalOccupationSynthesis μ e he N a c =
      (fixedNModeCountEquiv μ e N).symm (lp.single 2 a.1
        (fixedNModeTensorEquiv μ e N a.1
          (((modeFactorOccupationBasis (n := a.1.val) μ e he a.2 ⊗ₜ[ℂ] c :
            symmetricSubspace μ (oneParticleModeSpace μ e) a.1.val ⊗[ℂ]
              symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - a.1.val)) :
            ModeComplementTensorSpace μ (oneParticleModeSpace μ e) a.1.val (N - a.1.val))))) := rfl

/-- The physical synthesis map is the actual composition, before any state
or finite sum is introduced. -/
theorem fixedNPhysicalOccupationSynthesis_map_composition {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (a : FixedNModeOccupationIndex N d) :
    fixedNPhysicalOccupationSynthesis μ e he N a =
      (fixedNModeCountEquiv μ e N).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((lp.singleContinuousLinearMap ℂ
          (fun m : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N m.val)
          2 a.1).comp
          ((fixedNModeTensorEquiv μ e N a.1).toContinuousLinearEquiv.toContinuousLinearMap.comp
            (finiteTensorBasisInclusion
              (F := symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - a.1.val))
              (modeFactorOccupationBasis (n := a.1.val) μ e he) a.2).toContinuousLinearMap)) := rfl

/-- Transport a whole actual occupation sum through that same literal map;
coefficients are arbitrary physical complement vectors, with no chosen state. -/
theorem fixedNPhysicalOccupationSynthesis_sum_composition {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (m : Fin (N + 1))
    (c : RealizedOccupation m.val d →
      symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
    (∑ α : RealizedOccupation m.val d,
      fixedNPhysicalOccupationSynthesis μ e he N ⟨m, α⟩ (c α)) =
      ∑ α : RealizedOccupation m.val d,
        ((fixedNModeCountEquiv μ e N).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((lp.singleContinuousLinearMap ℂ
            (fun j : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N j.val)
            2 m).comp
            ((fixedNModeTensorEquiv μ e N m).toContinuousLinearEquiv.toContinuousLinearMap.comp
              (finiteTensorBasisInclusion
                (F := symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val))
                (modeFactorOccupationBasis (n := m.val) μ e he) α).toContinuousLinearMap))) (c α) := by
  rfl

end LiebLiniger.FixedPeriod.Quantum
end
