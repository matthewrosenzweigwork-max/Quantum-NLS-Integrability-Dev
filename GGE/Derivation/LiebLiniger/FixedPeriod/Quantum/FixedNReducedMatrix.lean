import LiebLiniger.FixedPeriod.Quantum.ModeComplementUnitary
import LiebLiniger.FixedPeriod.Quantum.FiniteTensorReducedMatrix
import LiebLiniger.FixedPeriod.Quantum.ModeSectorIdentification

/-! Finite reduced matrices derived from actual physical fixed-particle states. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexOrder lp
namespace LiebLiniger.FixedPeriod.Quantum

/-- Finite Hilbert sums have the actual finite sum of squared coefficient norms. -/
theorem lp_fintype_sum_norm_sq {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] (x : lp F 2) :
    ∑ i, ‖x i‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype] using h.symm

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The actual fixed-N count decomposition, with projection existence earned from the finite mode span. -/
def fixedNModeCountEquiv {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) :
    SymmetricSector μ N ≃ₗᵢ[ℂ]
      lp (fun m : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N m.val) 2 := by
  letI := oneParticleModeSpace_hasOrthogonalProjection μ e
  exact (modeCountSector_isHilbertSum μ (oneParticleModeSpace μ e) N).linearIsometryEquiv

/-- Reindex the earned count-summand unitary by its complementary particle number N-m. -/
def fixedNModeTensorEquiv {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1)) :
    ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val) ≃ₗᵢ[ℂ]
      modeCountSector μ (oneParticleModeSpace μ e) N m.val := by
  have hm : m.val ≤ N := Nat.le_of_lt_succ m.isLt
  have hdeg : m.val + (N - m.val) = N := Nat.add_sub_of_le hm
  exact Eq.mp
    (congrArg (fun n : ℕ =>
      ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val) ≃ₗᵢ[ℂ]
        modeCountSector μ (oneParticleModeSpace μ e) n m.val) hdeg)
    (modeComplementTensorEquivCount μ (oneParticleModeSpace μ e) m.val (N - m.val))

/-- The checked occupation basis on precisely the finite-mode factor used by the tensor unitary. -/
def modeFactorOccupationBasis {n d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) :
    OrthonormalBasis (RealizedOccupation n d) ℂ
      (symmetricSubspace μ (oneParticleModeSpace μ e) n) :=
  (intrinsicFiniteModeOccupationBasis (n := n) μ e he).map
    (LinearIsometryEquiv.ofEq _ _ (symmetricSubspace_oneParticleModeSpace μ e n).symm)

/-- Literal complement vectors of a physical state after its proved count and tensor decompositions. -/
def fixedNModeCoefficients {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (N : ℕ) (ψ : SymmetricSector μ N) (m : Fin (N + 1)) :
    lp (fun _ : RealizedOccupation m.val d =>
      symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) 2 :=
  finiteTensorBasisEquiv (modeFactorOccupationBasis (n := m.val) μ e he)
    ((fixedNModeTensorEquiv μ e N m).symm (fixedNModeCountEquiv μ e N ψ m))

/-- Each block's actual complement coefficient energy is its physical count-component norm squared. -/
theorem fixedNModeCoefficients_energy {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (N : ℕ) (ψ : SymmetricSector μ N) (m : Fin (N + 1)) :
    ∑ α, ‖fixedNModeCoefficients μ e he N ψ m α‖ ^ 2 =
      ‖fixedNModeCountEquiv μ e N ψ m‖ ^ 2 := by
  rw [lp_fintype_sum_norm_sq]
  change ‖finiteTensorBasisEquiv (modeFactorOccupationBasis (n := m.val) μ e he)
    ((fixedNModeTensorEquiv μ e N m).symm (fixedNModeCountEquiv μ e N ψ m))‖ ^ 2 = _
  rw [(finiteTensorBasisEquiv _).norm_map, (fixedNModeTensorEquiv μ e N m).symm.norm_map]

/-- The finite reduced index includes every occupation of every mode count from zero through N. -/
abbrev FixedNModeOccupationIndex (N d : ℕ) := (m : Fin (N + 1)) × RealizedOccupation m.val d

/-- Orthogonal complement sectors form one concrete environment; different counts remain orthogonal. -/
abbrev FixedNComplementEnvironment {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) :=
  lp (fun m : Fin (N + 1) => symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) 2

/-- Actual complement coefficients embedded in their own particle-number environment summand. -/
def fixedNEnvironmentCoefficient {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (N : ℕ) (ψ : SymmetricSector μ N) (a : FixedNModeOccupationIndex N d) :
    FixedNComplementEnvironment μ e N := by
  classical
  exact lp.single 2 a.1 (fixedNModeCoefficients μ e he N ψ a.1 a.2)

/-- The finite matrix is the reversed Gram matrix of these actual complement coefficients. -/
def fixedNReducedMatrix {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (N : ℕ) (ψ : SymmetricSector μ N) :
    Matrix (FixedNModeOccupationIndex N d) (FixedNModeOccupationIndex N d) ℂ :=
  coefficientReducedMatrix (fixedNEnvironmentCoefficient μ e he N ψ)

/-- Positivity follows from the concrete physical complement coefficients. -/
theorem fixedNReducedMatrix_posSemidef {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (N : ℕ) (ψ : SymmetricSector μ N) : (fixedNReducedMatrix μ e he N ψ).PosSemidef :=
  coefficientReducedMatrix_posSemidef _

/-- All finite occupation blocks together have exactly the original physical state energy. -/
theorem fixedNEnvironmentCoefficient_energy {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (N : ℕ) (ψ : SymmetricSector μ N) :
    ∑ a : FixedNModeOccupationIndex N d, ‖fixedNEnvironmentCoefficient μ e he N ψ a‖ ^ 2 =
      ‖ψ‖ ^ 2 := by
  classical
  simp only [FixedNModeOccupationIndex, Fintype.sum_sigma, fixedNEnvironmentCoefficient,
    lp.norm_single (by norm_num : 0 < (2 : ENNReal))]
  simp_rw [fixedNModeCoefficients_energy]
  rw [lp_fintype_sum_norm_sq, (fixedNModeCountEquiv μ e N).norm_map]

/-- The actual finite reduced matrix trace is proved from physical norm preservation. -/
theorem fixedNReducedMatrix_trace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (N : ℕ) (ψ : SymmetricSector μ N) :
    Matrix.trace (fixedNReducedMatrix μ e he N ψ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [fixedNReducedMatrix, coefficientReducedMatrix_trace, fixedNEnvironmentCoefficient_energy]

/-- Every normalized fixed-N spatial state supplies a positive trace-one finite reduced matrix. -/
theorem fixedNReducedMatrix_density {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    (fixedNReducedMatrix μ e he N ψ).PosSemidef ∧ Matrix.trace (fixedNReducedMatrix μ e he N ψ) = 1 := by
  refine ⟨fixedNReducedMatrix_posSemidef μ e he N ψ, ?_⟩
  rw [fixedNReducedMatrix_trace, hψ]
  norm_num

/-- Specialization to the literal physical circle L², with its unnormalized volume and arbitrary period. -/
def physicalFixedNReducedMatrix (L : ℝ) [Fact (0 < L)] {d : ℕ}
    (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (he : Orthonormal ℂ e)
    (N : ℕ) (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) :=
  fixedNReducedMatrix (volume : Measure (AddCircle L)) e he N ψ

end LiebLiniger.FixedPeriod.Quantum
