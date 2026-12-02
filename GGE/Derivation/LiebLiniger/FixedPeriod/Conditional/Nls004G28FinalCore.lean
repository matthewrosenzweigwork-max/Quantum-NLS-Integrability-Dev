import LiebLiniger.FixedPeriod.Conditional.Nls004G28Carriers
import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalRescalingUnitary

/-! G28 final assembly, part 1. The frozen weighted coefficient carrier and its
period equivalence are reused literally. For nonnegative real order, Fourier
synthesis intertwines this equivalence with the same physical L² dilation and
with the normalized-unitary inverse used by F0006. Support only. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open MeasureTheory NlsGge.Pilot LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
local instance g28FinalCoreUnitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The literal period-L to period-one real Sobolev equivalence. -/
def SLr (L r : ℝ) [Fact (0 < L)] : PhysicalHr L r ≃L[ℝ] PhysicalHr 1 r :=
  physicalHrScale L r

theorem SLr_apply (L r : ℝ) [Fact (0 < L)] (x : PhysicalHr L r) (n : ℤ) :
    (SLr L r x : ℤ → ℂ) n = (Real.sqrt L : ℂ) * (x : ℤ → ℂ) n :=
  physicalHrScale_apply L r x n

theorem SLr_symm_apply (L r : ℝ) [Fact (0 < L)] (y : PhysicalHr 1 r) (n : ℤ) :
    ((SLr L r).symm y : ℤ → ℂ) n =
      (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * (y : ℤ → ℂ) n :=
  physicalHrScale_symm_apply L r y n

theorem SLr_norm_bounds (L r : ℝ) [Fact (0 < L)] (x : PhysicalHr L r) :
    Real.sqrt L * min 1 (L ^ r) * ‖x‖ ≤ ‖SLr L r x‖ ∧
    ‖SLr L r x‖ ≤ Real.sqrt L * max 1 (L ^ r) * ‖x‖ :=
  physicalHrScale_norm_bounds L r x

/-- The mode-independent frequency comparison retains the physical 2π/L. -/
theorem SLr_weight_ratio_bounds (L r : ℝ) [Fact (0 < L)] :
    0 < min (1 : ℝ) (L ^ r) ∧
    min (1 : ℝ) (L ^ r) ≤ max (1 : ℝ) (L ^ r) ∧
    ∀ n : ℤ, min (1 : ℝ) (L ^ r) ≤
      LLFPQ3009SobolevWeight 1 r n / LLFPQ3009SobolevWeight L r n ∧
      LLFPQ3009SobolevWeight 1 r n / LLFPQ3009SobolevWeight L r n ≤
        max (1 : ℝ) (L ^ r) :=
  sobolevWeight_ratio_bounds L r

theorem physicalHrSynthesis_ofSobolev (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r)
    (u : LLFPPeriodPhysicalL2 L) (hu : LLFPIsInSobolev L r u) :
    physicalHrSynthesis L r hr (physicalHrOfSobolev L r u hu) = u := by
  apply physicalHrOfSobolev_injective L r _ u
    (physicalHrSynthesis_mem_sobolev L r hr _) hu
  exact physicalHrOfSobolev_synthesis L r hr _

/-- Forward agreement, explicitly retaining the volume/Haar equality cast. -/
theorem SLr_synthesis_volume (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r)
    (x : PhysicalHr L r) :
    physicalHrSynthesis 1 r hr (SLr L r x) =
      (periodOne_volume_eq_haar.symm ▸
        periodRescaledPhysicalPotential L (physicalHrSynthesis L r hr x) :
          Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) := by
  have h := physicalHrScale_ofSobolev L r (physicalHrSynthesis L r hr x)
    (physicalHrSynthesis_mem_sobolev L r hr x)
  rw [physicalHrOfSobolev_synthesis] at h
  apply physicalHrOfSobolev_injective 1 r _ _
    (physicalHrSynthesis_mem_sobolev 1 r hr _)
    ((isInSobolev_rescaled_iff L r _).mp (physicalHrSynthesis_mem_sobolev L r hr x))
  rw [physicalHrOfSobolev_synthesis]
  exact h

private theorem castLp_symm_cancel {A : Type*} [MeasurableSpace A]
    {μ ν : Measure A} (h : μ = ν) (u : Lp ℂ 2 ν) :
    (h ▸ (h.symm ▸ u : Lp ℂ 2 μ) : Lp ℂ 2 ν) = u := by
  subst ν
  rfl

/-- Forward agreement with the literal bounded L² dilation, q(y)=L*u(L*y). -/
theorem SLr_synthesis (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r) (x : PhysicalHr L r) :
    periodPhysicalRescalingCLM L (physicalHrSynthesis L r hr x) =
      ((show (volume : Measure (AddCircle (1 : ℝ))) = spatialMeasure from periodOne_volume_eq_haar) ▸ physicalHrSynthesis 1 r hr (SLr L r x) :
        Lp ℂ 2 spatialMeasure) := by
  rw [SLr_synthesis_volume, periodPhysicalRescalingCLM_apply]
  exact (castLp_symm_cancel (show (volume : Measure (AddCircle (1 : ℝ))) = spatialMeasure from periodOne_volume_eq_haar) _).symm

/-- Inverse agreement with the same F0006 normalized-unitary inverse. -/
theorem SLr_symm_synthesis (L r : ℝ) [Fact (0 < L)] (hr : 0 ≤ r)
    (y : PhysicalHr 1 r) :
    physicalHrSynthesis L r hr ((SLr L r).symm y) =
      (periodPhysicalNormalizedUnitary L).symm
        ((Real.sqrt L : ℂ)⁻¹ •
          ((show (volume : Measure (AddCircle (1 : ℝ))) = spatialMeasure from periodOne_volume_eq_haar) ▸ physicalHrSynthesis 1 r hr y :
            Lp ℂ 2 spatialMeasure)) := by
  apply (periodPhysicalNormalizedUnitary L).injective
  rw [(periodPhysicalNormalizedUnitary L).apply_symm_apply]
  have h := SLr_synthesis L r hr ((SLr L r).symm y)
  rw [(SLr L r).apply_symm_apply, periodPhysicalRescalingCLM_eq_sqrt_unitary] at h
  have hc : (Real.sqrt L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne'
  calc
    _ = (Real.sqrt L : ℂ)⁻¹ •
        ((Real.sqrt L : ℂ) • periodPhysicalNormalizedUnitary L
          (physicalHrSynthesis L r hr ((SLr L r).symm y))) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = _ := congrArg (fun v : PhysicalL2 => (Real.sqrt L : ℂ)⁻¹ • v) h

theorem SLr_one (r : ℝ) (x : PhysicalHr 1 r) : SLr 1 r x = x := by
  apply Subtype.ext
  funext n
  rw [SLr_apply, Real.sqrt_one, Complex.ofReal_one, one_mul]

end LiebLiniger.FixedPeriod.Conditional.Nls004
