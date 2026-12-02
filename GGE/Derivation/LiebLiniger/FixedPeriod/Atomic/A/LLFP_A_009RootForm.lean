import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009FourierCore

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace LiebLiniger.FixedPeriod
open LLFP.A009Reuse A009
variable (L : ℝ) [Fact (0 < L)]

omit [Fact (0 < L)] in
theorem physicalFourthWeight_nonneg (p : ℤ × ℤ) :
    0 ≤ physicalFreeFourthFourierWeight L p := by
  unfold physicalFreeFourthFourierWeight
  positivity

theorem physicalFourthOperator_coeff
    (u : (physicalFourthOperator L).domain) (p : ℤ × ℤ) :
    ⟪physicalTwoParticleFourierBasis L p, physicalFourthOperator L u⟫_ℂ =
      (physicalFreeFourthFourierWeight L p : ℂ) *
        ⟪physicalTwoParticleFourierBasis L p, (u : PhysicalTwoParticleL2 L)⟫_ℂ :=
  diagonalOperator_coeff _ _ u p

theorem physicalFourthRootOperator_coeff
    (u : (physicalFourthRootOperator L).domain) (p : ℤ × ℤ) :
    ⟪physicalTwoParticleFourierBasis L p, physicalFourthRootOperator L u⟫_ℂ =
      (Real.sqrt (physicalFreeFourthFourierWeight L p) : ℂ) *
        ⟪physicalTwoParticleFourierBasis L p, (u : PhysicalTwoParticleL2 L)⟫_ℂ :=
  diagonalOperator_coeff _ _ u p

theorem physicalFourthRoot_coeff_norm_sq
    (u : (physicalFourthRootOperator L).domain) (p : ℤ × ℤ) :
    ‖⟪physicalTwoParticleFourierModeLp L p, physicalFourthRootOperator L u⟫_ℂ‖ ^ 2 =
      physicalFreeFourthFourierWeight L p *
        ‖⟪physicalTwoParticleFourierModeLp L p, (u : PhysicalTwoParticleL2 L)⟫_ℂ‖ ^ 2 := by
  have h := physicalFourthRootOperator_coeff L u p
  simp only [physicalTwoParticleFourierBasis_apply] at h
  rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (physicalFourthWeight_nonneg L p)]

/-- The positive closed spectral form is exactly the squared Hilbert norm of
its square-root image, with finiteness established before real summation. -/
theorem physicalFourthEnergy_eq_root_norm_sq (u : (physicalFourthRootOperator L).domain) :
    physicalFourthEnergy L (u : PhysicalTwoParticleL2 L) =
      ENNReal.ofReal (‖physicalFourthRootOperator L u‖ ^ 2) := by
  have hn := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    ((physicalTwoParticleFourierBasis L).repr (physicalFourthRootOperator L u))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two,
    LinearIsometryEquiv.norm_map, HilbertBasis.repr_apply_apply,
    physicalTwoParticleFourierBasis_apply, physicalFourthRoot_coeff_norm_sq] at hn
  have hm : (u : PhysicalTwoParticleL2 L) ∈ physicalFourthFourierFormDomain L := by
    rw [physicalFourthFourierFormDomain_eq_rootDomain]
    exact u.property
  have hs := (physicalFourthEnergy_ne_top_iff L _).mp (ne_of_lt hm)
  unfold physicalFourthEnergy
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun p =>
    mul_nonneg (physicalFourthWeight_nonneg L p) (sq_nonneg _)) hs, ← hn]

/-- Operator-domain vectors have finite form energy; no such implication is
silently used before the weighted summability estimates. -/
theorem physicalFourthOperator_domain_subset_formDomain :
    ((physicalFourthOperator L).domain : Set (PhysicalTwoParticleL2 L)) ⊆
      physicalFourthFourierFormDomain L := by
  intro u hu
  change physicalFourthEnergy L u < ⊤
  rw [lt_top_iff_ne_top, physicalFourthEnergy_ne_top_iff]
  have hs := (physicalFourthOperator_mem_domain_iff L u).mp hu
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hs
  have hc := (lp.memℓp ((physicalTwoParticleFourierBasis L).repr u)).summable
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply,
    physicalTwoParticleFourierBasis_apply] at hc
  apply Summable.of_nonneg_of_le
    (fun p => mul_nonneg (physicalFourthWeight_nonneg L p) (sq_nonneg _))
    (fun p => ?_) (hc.add hs)
  have hw : physicalFreeFourthFourierWeight L p ≤
      1 + physicalFreeFourthFourierWeight L p ^ 2 := by
    nlinarith [sq_nonneg (physicalFreeFourthFourierWeight L p - 1 / 2)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hw
    (sq_nonneg ‖⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ‖)

/-- Squaring the positive root has exactly the fourth-operator image on the
fourth-operator domain. -/
theorem physicalFourthRoot_square (u : (physicalFourthOperator L).domain) :
    ∃ hu : (u : PhysicalTwoParticleL2 L) ∈ (physicalFourthRootOperator L).domain,
      ∃ hv : physicalFourthRootOperator L ⟨u, hu⟩ ∈ (physicalFourthRootOperator L).domain,
        physicalFourthRootOperator L ⟨physicalFourthRootOperator L ⟨u, hu⟩, hv⟩ =
          physicalFourthOperator L u := by
  have hm := physicalFourthOperator_domain_subset_formDomain L u.property
  rw [physicalFourthFourierFormDomain_eq_rootDomain] at hm
  refine ⟨hm, ?_⟩
  have he (p : ℤ × ℤ) :
      ⟪physicalTwoParticleFourierBasis L p, physicalFourthOperator L u⟫_ℂ =
      (Real.sqrt (physicalFreeFourthFourierWeight L p) : ℂ) *
        ⟪physicalTwoParticleFourierBasis L p,
          physicalFourthRootOperator L ⟨u, hm⟩⟫_ℂ := by
    rw [physicalFourthOperator_coeff, physicalFourthRootOperator_coeff, ← mul_assoc,
      ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (physicalFourthWeight_nonneg L p)]
  have hv : physicalFourthRootOperator L ⟨u, hm⟩ ∈
      (physicalFourthRootOperator L).domain := ⟨physicalFourthOperator L u, he⟩
  refine ⟨hv, ?_⟩
  apply basis_ext (physicalTwoParticleFourierBasis L)
  intro p
  rw [physicalFourthRootOperator_coeff, ← he]

end LiebLiniger.FixedPeriod
