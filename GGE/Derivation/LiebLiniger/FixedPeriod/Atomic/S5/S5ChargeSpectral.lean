import LiebLiniger.FixedPeriod.Atomic.S5.S5ChargeLabels

/-! Support-only S5-014: the exact gge matrix weights of the joint charge law.
This candidate records the full measurable-set formula on the common Bethe basis.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Classical
open scoped BoundedContinuousFunction ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.S5Charge
open Spectral Quantum S5003 S5005 EXT
attribute [local instance] cfgMeasurableSpace cfgDiscreteMeasurableSpace

/-- The law's weights are the actual diagonal matrix entries of gge,
including the vacuum and every configuration of the complete Bethe basis. -/
theorem quantumChargeLaw_apply_gge
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)
    (F : Finset ℕ) (A : Set (F → ℝ)) (hA : MeasurableSet A) :
    quantumChargeLaw L ε hε c F A =
      ∑' n : ℤ →₀ ℕ, ENNReal.ofReal
        (⟪LLFPExtChargeFockBasis L ε hε (configLabel n),
          gge L ε hε c hc (LLFPExtChargeFockBasis L ε hε (configLabel n))⟫_ℂ).re *
        (if configChargeVector L ε hε F n ∈ A then 1 else 0) := by
  classical
  simp_rw [gge_diagonal L ε hε hc, Complex.ofReal_re]
  have hm := configChargeVector_measurable L ε hε F
  rw [quantumChargeLaw, Measure.map_apply hm hA]
  change (Measure.sum fun n : ℤ →₀ ℕ =>
    ENNReal.ofReal (ggeSymbol L ε hε c (labelConfigEquiv.symm n)) • Measure.dirac n)
      (configChargeVector L ε hε F ⁻¹' A) = _
  rw [Measure.sum_apply _ (hm hA)]
  apply tsum_congr
  intro n
  rw [Measure.smul_apply, Measure.dirac_apply' _ (hm hA)]
  rfl

section JointCalculus
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (F : Finset ℕ)

/-- Simultaneous eigenvalues of the original scaled Fock charge operators. -/
def jointChargeEigenvalues (i : FockIdx) : F → ℝ :=
  fun j => ε * LLFPExtChargeEigenvalue L ε hε j.val i.2

/-- The occupation vector is the same simultaneous eigenvalue tuple. -/
theorem jointChargeEigenvalues_config (n : ℤ →₀ ℕ) :
    jointChargeEigenvalues L ε hε F (configLabel n) =
      configChargeVector L ε hε F n := rfl

/-- Full-domain binding to the ORIGINAL charge operator, including its domain.
Each coefficient of ε Qhat_(2j) is the corresponding joint spectral coordinate. -/
theorem original_charge_coeff (j : F)
    (u : (LLFPExtChargeFockOp L ε hε j.val).domain) (i : FockIdx) :
    ⟪LLFPExtChargeFockBasis L ε hε i,
      (ε : ℂ) • LLFPExtChargeFockOp L ε hε j.val u⟫_ℂ =
      (jointChargeEigenvalues L ε hε F i j : ℂ) *
        ⟪LLFPExtChargeFockBasis L ε hε i, (u : FockSpace (volume : Measure (AddCircle L)))⟫_ℂ := by
  dsimp only [LLFPExtChargeFockOp] at u ⊢
  rw [inner_smul_right, LLFPExtDiag_coeff]
  simp only [jointChargeEigenvalues, Complex.ofReal_mul, mul_assoc]

/-- Each original operator has the SAME complete Bethe eigenbasis. -/
theorem original_charge_basis (j : F) (i : FockIdx) :
    ∃ hu : LLFPExtChargeFockBasis L ε hε i ∈ (LLFPExtChargeFockOp L ε hε j.val).domain,
      (ε : ℂ) • LLFPExtChargeFockOp L ε hε j.val
        ⟨LLFPExtChargeFockBasis L ε hε i, hu⟩ =
      (jointChargeEigenvalues L ε hε F i j : ℂ) • LLFPExtChargeFockBasis L ε hε i := by
  dsimp only [LLFPExtChargeFockOp]
  obtain ⟨hu, heq⟩ := LLFPExtDiag_eigen (LLFPExtChargeFockBasis L ε hε)
    (fun i => LLFPExtChargeEigenvalue L ε hε j.val i.2) i
  refine ⟨hu, ?_⟩
  rw [heq, smul_smul]
  simp only [jointChargeEigenvalues, Complex.ofReal_mul]

/-- The joint bounded functional calculus in the original simultaneous
spectral representation: multiplication by f of the complete eigenvalue tuple. -/
def jointChargeFunctionalCalculus (f : (F → ℝ) →ᵇ ℝ) :
    FockSpace (volume : Measure (AddCircle L)) →L[ℂ]
      FockSpace (volume : Measure (AddCircle L)) :=
  ((LLFPExtChargeFockBasis L ε hε).repr.symm.toContinuousLinearEquiv :
    lp (fun _ : FockIdx => ℂ) 2 →L[ℂ] FockSpace (volume : Measure (AddCircle L))) ∘L
    (EXT.HamN.mulCLM (fun i => f (jointChargeEigenvalues L ε hε F i)) ‖f‖
      (norm_nonneg _) (fun i => by
        simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm
          (jointChargeEigenvalues L ε hε F i))) ∘L
    ((LLFPExtChargeFockBasis L ε hε).repr.toContinuousLinearEquiv :
      FockSpace (volume : Measure (AddCircle L)) →L[ℂ] lp (fun _ : FockIdx => ℂ) 2)

/-- The exact simultaneous multiplier identity on every vector. -/
theorem jointChargeFunctionalCalculus_coeff (f : (F → ℝ) →ᵇ ℝ)
    (u : FockSpace (volume : Measure (AddCircle L))) (i : FockIdx) :
    ⟪LLFPExtChargeFockBasis L ε hε i, jointChargeFunctionalCalculus L ε hε F f u⟫_ℂ =
      (f (jointChargeEigenvalues L ε hε F i) : ℂ) *
        ⟪LLFPExtChargeFockBasis L ε hε i, u⟫_ℂ := by
  rw [← (LLFPExtChargeFockBasis L ε hε).repr_apply_apply,
    ← (LLFPExtChargeFockBasis L ε hε).repr_apply_apply]
  simp [jointChargeFunctionalCalculus]

/-- The joint test acts by f of the ORIGINAL scaled charge eigenvalues. -/
theorem jointChargeFunctionalCalculus_basis (f : (F → ℝ) →ᵇ ℝ) (i : FockIdx) :
    jointChargeFunctionalCalculus L ε hε F f (LLFPExtChargeFockBasis L ε hε i) =
      (f (jointChargeEigenvalues L ε hε F i) : ℂ) • LLFPExtChargeFockBasis L ε hε i := by
  classical
  apply basis_ext' (LLFPExtChargeFockBasis L ε hε)
  intro k
  rw [jointChargeFunctionalCalculus_coeff, inner_smul_right]
  by_cases h : k = i
  · subst k
    rfl
  · simp only [orthonormal_iff_ite.mp (LLFPExtChargeFockBasis L ε hε).orthonormal,
      ite_eq_right h, mul_zero]

/-- Completeness makes this joint functional calculus unique; no test operator
or spectral-law identification is assumed. -/
theorem jointChargeFunctionalCalculus_unique (f : (F → ℝ) →ᵇ ℝ)
    (T : FockSpace (volume : Measure (AddCircle L)) →L[ℂ]
      FockSpace (volume : Measure (AddCircle L)))
    (hT : ∀ i : FockIdx, T (LLFPExtChargeFockBasis L ε hε i) =
      (f (jointChargeEigenvalues L ε hε F i) : ℂ) • LLFPExtChargeFockBasis L ε hε i) :
    T = jointChargeFunctionalCalculus L ε hε F f := by
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (LLFPExtChargeFockBasis L ε hε).dense_span) ?_
  rintro _ ⟨i, rfl⟩
  rw [hT, jointChargeFunctionalCalculus_basis]

variable {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- Exact diagonal evaluation on the common lifted Bethe eigenstate. -/
theorem joint_test_betheDiagonal (f : (F → ℝ) →ᵇ ℝ) (E : ℤ → ℝ) :
    G001.betheDiagonal L ε hε hc (jointChargeFunctionalCalculus L ε hε F f) E =
      (f (labelChargeVector L hc F ε E) : ℂ) := by
  classical
  unfold G001.betheDiagonal G001.betheEigenstate
  rw [jointChargeFunctionalCalculus_basis, inner_smul_right]
  simp only [orthonormal_iff_ite.mp (LLFPExtChargeFockBasis L ε hε).orthonormal,
    ite_true, mul_one, jointChargeEigenvalues_config,
    labelChargeVector_of_pos L hc F ε hε]

/-- Exact-state spectral test: integrability, literal trace, and the
basis-independent trace pairing all bind to the same joint charge law. -/
theorem exactState_joint_test (f : (F → ℝ) →ᵇ ℝ) :
    Integrable (fun E => (S5Density.quantumDensity L hc ε E : ℂ) *
      (f (labelChargeVector L hc F ε E) : ℂ)) (fullWeightActionLaw hc L) ∧
    TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε)
      (gge L ε hε c hc * jointChargeFunctionalCalculus L ε hε F f) =
      ((∫ x, f x ∂quantumChargeLaw L ε hε c F : ℝ) : ℂ) ∧
    ∀ (ι : Type) (d : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))),
      positiveOperatorTracePair d (gge L ε hε c hc)
        (jointChargeFunctionalCalculus L ε hε F f) =
        ((∫ x, f x ∂quantumChargeLaw L ε hε c F : ℝ) : ℂ) := by
  have h := llfp_g_001 L ε hε hc (jointChargeFunctionalCalculus L ε hε F f)
  simp_rw [joint_test_betheDiagonal L ε hε F hc f,
    ← S5Density.quantumDensity_eq_labelDensity L hc ε hε] at h
  have hi : (∫ E, (S5Density.quantumDensity L hc ε E : ℂ) *
      (f (labelChargeVector L hc F ε E) : ℂ) ∂fullWeightActionLaw hc L) =
      ((∫ x, f x ∂quantumChargeLaw L ε hε c F : ℝ) : ℂ) := by
    rw [integral_quantumChargeLaw L hc ε hε F f]
    simp_rw [← Complex.ofReal_mul]
    exact integral_complex_ofReal
  exact ⟨h.1, h.2.1.trans hi, fun ι d => (h.2.2 ι d).trans hi⟩

end JointCalculus

end LiebLiniger.FixedPeriod.S5Charge
