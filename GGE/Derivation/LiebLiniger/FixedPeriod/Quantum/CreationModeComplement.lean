import LiebLiniger.FixedPeriod.Quantum.WickCreationBinomialFactorization
import LiebLiniger.FixedPeriod.Quantum.WickSourceOccupationCreation
import LiebLiniger.FixedPeriod.Quantum.FixedNReducedMatrix

/-! Actual source creation on an occupation factor with an ARBITRARY complete
physical complement vector. This binds the original-state decomposition used by
Q2-014 to actual source Wick maps and retains the binomial source normalization.
No complement basis or polynomial transport is supplied. SOURCE ONLY. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- Scalar transfer through the genuine completed tensor inclusion, proved in
an independent context using the existing continuous tensor insertion map. -/
private theorem modeComplement_completed_tmul_smul_left {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (c : ℂ) (x : E) (y : F) :
    (((c • x) ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) =
      c • ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) := by
  let J : F →L[ℂ] UniformSpace.Completion (E ⊗[ℂ] F) :=
    (UniformSpace.Completion.toComplL : (E ⊗[ℂ] F) →L[ℂ]
      UniformSpace.Completion (E ⊗[ℂ] F)).comp (TensorProduct.mkL ℂ E F x)
  rw [TensorProduct.smul_tmul]
  change J (c • y) = c • J y
  exact map_smul J c y

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Literal mode/complement multiplication on arbitrary simple block tensors. -/
theorem modeComplementMultiplication_tmul (K : Submodule ℂ (Lp ℂ 2 μ)) (m k : ℕ)
    (x : symmetricSubspace μ K m) (y : symmetricSubspace μ Kᗮ k) :
    modeComplementMultiplication μ K m k
      ((x ⊗ₜ[ℂ] y : symmetricSubspace μ K m ⊗[ℂ] symmetricSubspace μ Kᗮ k) :
        ModeComplementTensorSpace μ K m k) =
      binomialSymmetricSectorMultiplication μ m k
        (((x : SymmetricSector μ m) ⊗ₜ[ℂ] (y : SymmetricSector μ k) :
          SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k) :
            UniformSpace.Completion (SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k)) := by
  change binomialSymmetricSectorMultiplication μ m k
    ((TensorProduct.mapIsometry (𝕜 := ℂ) (symmetricSubspaceInclusion μ K m)
      (symmetricSubspaceInclusion μ Kᗮ k)).completion _) = _
  rw [LinearIsometry.completion_apply_coe, TensorProduct.mapIsometry_apply,
    TensorProduct.map_tmul]
  rfl

/-- The basis used in SAME fixed-N reduced matrix is the literal normalized
spatial occupation tensor, after only proved equality-of-subspace transports. -/
theorem wickModeFactorOccupationBasis_coe {m d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (α : RealizedOccupation m d) :
    (modeFactorOccupationBasis (n := m) μ e he α : SymmetricSector μ m) =
      occupationBasisVector μ e α := by
  simp only [modeFactorOccupationBasis, intrinsicFiniteModeOccupationBasis,
    finiteModeOccupationBasis, OrthonormalBasis.map_apply, OrthonormalBasis.coe_mk,
    LinearIsometryEquiv.coe_ofEq_apply]

/-- Actual creation on the original physical mode/complement decomposition.
The occupation step is earned from full source Wick; y ranges over the complete
orthogonal-complement sector, including its vacuum. -/
theorem sourceWickCreation_mode_complement_occupation {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (ε : ℝ)
    (i : Fin d) (m k : ℕ) (α : RealizedOccupation m d)
    (y : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ k) :
    symmetricSectorCast μ (show m + k + 1 = (m + 1) + k by omega)
      (sourceWickCreation μ ε (e i) (m + k)
        (modeComplementMultiplication μ (oneParticleModeSpace μ e) m k
          (((modeFactorOccupationBasis (n := m) μ e he α) ⊗ₜ[ℂ] y :
            symmetricSubspace μ (oneParticleModeSpace μ e) m ⊗[ℂ]
              symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ k) :
                ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m k))) =
      ((Real.sqrt ε * Real.sqrt (α.val i + 1 : ℕ) : ℝ) : ℂ) •
        modeComplementMultiplication μ (oneParticleModeSpace μ e) (m + 1) k
          (((modeFactorOccupationBasis (n := m + 1) μ e he (occupationRaise i α)) ⊗ₜ[ℂ] y :
            symmetricSubspace μ (oneParticleModeSpace μ e) (m + 1) ⊗[ℂ]
              symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ k) :
                ModeComplementTensorSpace μ (oneParticleModeSpace μ e) (m + 1) k) := by
  have hb : sourceWickCreation μ ε (e i) m
      (modeFactorOccupationBasis (n := m) μ e he α : SymmetricSector μ m) =
      ((Real.sqrt ε * Real.sqrt (α.val i + 1 : ℕ) : ℝ) : ℂ) •
        (modeFactorOccupationBasis (n := m + 1) μ e he (occupationRaise i α) :
          SymmetricSector μ (m + 1)) := by
    rw [wickModeFactorOccupationBasis_coe, wickModeFactorOccupationBasis_coe]
    exact sourceWickCreation_occupationBasisVector μ ε e i α
  have hin := modeComplementMultiplication_tmul μ (oneParticleModeSpace μ e) m k
    (modeFactorOccupationBasis (n := m) μ e he α) y
  have hout := modeComplementMultiplication_tmul μ (oneParticleModeSpace μ e) (m + 1) k
    (modeFactorOccupationBasis (n := m + 1) μ e he (occupationRaise i α)) y
  have hjoin := sourceWickCreation_binomial_tmul μ ε (e i) m k
    (modeFactorOccupationBasis (n := m) μ e he α : SymmetricSector μ m)
    (y : SymmetricSector μ k)
  let c : ℂ := ((Real.sqrt ε * Real.sqrt (α.val i + 1 : ℕ) : ℝ) : ℂ)
  let x : SymmetricSector μ (m + 1) :=
    (modeFactorOccupationBasis (n := m + 1) μ e he (occupationRaise i α) :
      SymmetricSector μ (m + 1))
  let w : SymmetricSector μ k := (y : SymmetricSector μ k)
  let B := binomialSymmetricSectorMultiplication μ (m + 1) k
  have hterm := congrArg
    (fun z : SymmetricSector μ (m + 1) =>
      B ((z ⊗ₜ[ℂ] w : SymmetricSector μ (m + 1) ⊗[ℂ] SymmetricSector μ k) :
        UniformSpace.Completion (SymmetricSector μ (m + 1) ⊗[ℂ] SymmetricSector μ k))) hb
  have hscalar := congrArg
    (fun z : UniformSpace.Completion (SymmetricSector μ (m + 1) ⊗[ℂ] SymmetricSector μ k) => B z)
    (modeComplement_completed_tmul_smul_left c x w)
  have hmap := B.map_smul c
    ((x ⊗ₜ[ℂ] w : SymmetricSector μ (m + 1) ⊗[ℂ] SymmetricSector μ k) :
      UniformSpace.Completion (SymmetricSector μ (m + 1) ⊗[ℂ] SymmetricSector μ k))
  exact (congrArg
    (fun z : SymmetricSector μ (m + k) =>
      symmetricSectorCast μ (show m + k + 1 = (m + 1) + k by omega)
        (sourceWickCreation μ ε (e i) (m + k) z)) hin).trans
      (hjoin.trans (hterm.trans (hscalar.trans (hmap.trans (congrArg
        (fun z : SymmetricSector μ ((m + 1) + k) => c • z) hout.symm)))))

end LiebLiniger.FixedPeriod.Quantum
