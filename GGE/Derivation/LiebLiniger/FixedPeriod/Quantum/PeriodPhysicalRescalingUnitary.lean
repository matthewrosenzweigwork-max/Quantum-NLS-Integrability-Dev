import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalRescalingSurjective

/-! Normalize the SAME actual physical S_L by √L to obtain a unitary between
the physical period-L and unit Hilbert spaces. This is the exact tool for
transporting actual real Riesz gradients and the physical Poisson bracket. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Quantum NlsGge.Pilot
variable (L : ℝ) [Fact (0 < L)]

/-- The actual normalized dilation is an isometry, using the earned L factor. -/
private def periodPhysicalNormalizedIsometry :
    Lp ℂ 2 (volume : Measure (AddCircle L)) →ₗᵢ[ℂ] PhysicalL2 := by
  let c : ℂ := (Real.sqrt L : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne'
  let T : Lp ℂ 2 (volume : Measure (AddCircle L)) →L[ℂ] PhysicalL2 :=
    c⁻¹ • periodPhysicalRescalingCLM L
  refine ⟨T.toLinearMap, ?_⟩
  intro u
  have hnorm : ‖periodPhysicalRescalingCLM L u‖ = Real.sqrt L * ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg L) (norm_nonneg u))).mp
    rw [periodPhysicalRescalingCLM_norm_sq, mul_pow, Real.sq_sqrt (Fact.out : 0 < L).le]
  change ‖c⁻¹ • periodPhysicalRescalingCLM L u‖ = ‖u‖
  rw [norm_smul, norm_inv, hnorm]
  have hcn : ‖c‖ = Real.sqrt L := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L)]
  rw [hcn]
  have hs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne'
  field_simp

/-- The SAME normalized dilation is onto, hence the original physical and
unit Hilbert spaces are unitarily identified, without any extra premise. -/
def periodPhysicalNormalizedUnitary :
    Lp ℂ 2 (volume : Measure (AddCircle L)) ≃ₗᵢ[ℂ] PhysicalL2 := by
  apply LinearIsometryEquiv.ofSurjective (periodPhysicalNormalizedIsometry L)
  intro v
  obtain ⟨u, hu⟩ := periodPhysicalRescalingCLM_surjective L ((Real.sqrt L : ℂ) • v)
  refine ⟨u, ?_⟩
  change (Real.sqrt L : ℂ)⁻¹ • periodPhysicalRescalingCLM L u = v
  rw [hu, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne'), one_smul]

/-- The actual S_L is √L times that explicit unitary. -/
theorem periodPhysicalRescalingCLM_eq_sqrt_unitary
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    periodPhysicalRescalingCLM L u =
      (Real.sqrt L : ℂ) • periodPhysicalNormalizedUnitary L u := by
  change periodPhysicalRescalingCLM L u =
    (Real.sqrt L : ℂ) • ((Real.sqrt L : ℂ)⁻¹ • periodPhysicalRescalingCLM L u)
  rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne'), one_smul]
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
