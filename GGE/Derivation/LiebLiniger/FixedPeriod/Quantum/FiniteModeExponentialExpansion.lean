import LiebLiniger.FixedPeriod.Quantum.FixedNReducedMatrix

/-! Actual exponential-sector occupation expansion on the same spatial finite-mode factor. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The previously defined actual exponential sector, realized inside its genuine symmetric subspace. -/
def exponentialInSymmetricSubspace (K : Submodule ℂ (Lp ℂ 2 μ)) (n : ℕ) (u : K) :
    symmetricSubspace μ K n :=
  (factorialWeight n : ℂ) • pureSymmetricInSubspace μ K n u

/-- This is literally the established spatial exponential sector, including n=0. -/
theorem exponentialInSymmetricSubspace_coe (K : Submodule ℂ (Lp ℂ 2 μ)) (n : ℕ) (u : K) :
    (exponentialInSymmetricSubspace μ K n u : SymmetricSector μ n) =
      exponentialSector μ n (u : Lp ℂ 2 μ) := rfl

/-- The mode-factor occupation basis retains the checked normalized spatial occupation vector. -/
theorem modeFactorOccupationBasis_coe {n d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (α : RealizedOccupation n d) :
    ((modeFactorOccupationBasis (n := n) μ e he α :
      symmetricSubspace μ (oneParticleModeSpace μ e) n) : SymmetricSector μ n) =
      occupationBasisVector μ e α := by
  simp only [modeFactorOccupationBasis, intrinsicFiniteModeOccupationBasis,
    finiteModeOccupationBasis, OrthonormalBasis.map_apply, OrthonormalBasis.coe_mk,
    LinearIsometryEquiv.coe_ofEq_apply]

/-- Exact actual exponential-sector coefficient: the product factorial denominator is proved, not assumed. -/
theorem modeFactorOccupationBasis_inner_exponential {n d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (α : RealizedOccupation n d) (u : oneParticleModeSpace μ e) :
    inner ℂ (modeFactorOccupationBasis (n := n) μ e he α)
      (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) n u) =
      ((Real.sqrt (∏ j, (α.val j).factorial : ℝ))⁻¹ : ℂ) *
        ∏ j, (inner ℂ (e j) (u : Lp ℂ 2 μ)) ^ α.val j := by
  change inner ℂ
    ((modeFactorOccupationBasis (n := n) μ e he α :
      symmetricSubspace μ (oneParticleModeSpace μ e) n) : SymmetricSector μ n)
    (exponentialSector μ n (u : Lp ℂ 2 μ)) = _
  rw [modeFactorOccupationBasis_coe]
  unfold occupationBasisVector
  simpa only [occupationRepresentative_count] using
    normalizedOccupationWordVector_coherent_coefficient μ e (occupationRepresentative α)
      (u : Lp ℂ 2 μ)

/-- Actual complete occupation expansion of the established exponential sector on the genuine finite mode factor. -/
theorem finiteModeExponential_occupation_expansion {n d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (u : oneParticleModeSpace μ e) :
    exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) n u =
      ∑ α : RealizedOccupation n d,
        (((Real.sqrt (∏ j, (α.val j).factorial : ℝ))⁻¹ : ℂ) *
          ∏ j, (inner ℂ (e j) (u : Lp ℂ 2 μ)) ^ α.val j) •
          modeFactorOccupationBasis (n := n) μ e he α := by
  classical
  calc
    _ = ∑ α : RealizedOccupation n d,
        inner ℂ (modeFactorOccupationBasis (n := n) μ e he α)
          (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) n u) •
          modeFactorOccupationBasis (n := n) μ e he α :=
      ((modeFactorOccupationBasis (n := n) μ e he).sum_repr' _).symm
    _ = _ := by simp_rw [modeFactorOccupationBasis_inner_exponential]

end LiebLiniger.FixedPeriod.Quantum
