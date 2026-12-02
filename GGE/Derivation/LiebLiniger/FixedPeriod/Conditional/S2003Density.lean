/-
LLFP-S2-003, provider-free density core (CONDITIONAL node, support-only, no ledger credit): the normalized height
`rho(r) = (L/(pi M)) v_u(-r/2)` of a period-`L` field `u` is nonnegative, continuous and bounded (S2-002), and, given the
total mass `sigma_u(R) = M` of F0-012 (resp. the second moment of F0-013 for a smooth representative), it is a
probability density in `L^1 ∩ L^2 ∩ L^infty` with second moment `Q_2(u)/M`; the measure `rho dr` is atomless.

This module mentions no Birkhoff map and no contract.  Source `sp:prop:minimizer` (l.420-424), atomic record `LLFP-S2-003`,
`sp:eq:sigma`, `sp:eq:vbound`.  Frozen source SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.
Aux names `LLFPCond_aux_S2003_*`, headlines `LLFPS2003_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.F0013Moments
import LiebLiniger.FixedPeriod.Atomic.S2.LLFP_S2_002

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff
open NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain

section Density

variable (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))

/-- The normalized density `rho(r) = (L/(pi M)) v_u(-r/2)` of the source (`local_context` of the record; `sigma_E` divided by `M`). -/
def LLFPS2003Density (M : ℝ) (r : ℝ) : ℝ :=
  (L / (Real.pi * M)) * rescaledPeriodHeight L u (-r / 2)

theorem LLFPCond_aux_S2003_density_eq (M : ℝ) (r : ℝ) :
    LLFPS2003Density L u M r = M⁻¹ * ((L / Real.pi) * rescaledPeriodHeight L u (-r / 2)) := by
  unfold LLFPS2003Density
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hM : M = 0
  · simp [hM]
  · field_simp

variable {L u}

theorem LLFPCond_aux_S2003_density_nonneg {M : ℝ} (hM : 0 < M) (r : ℝ) :
    0 ≤ LLFPS2003Density L u M r := by
  have hL : 0 < L := Fact.out
  have h := LLFPCond_aux_F12_height_nonneg L u (-r / 2)
  unfold LLFPS2003Density
  positivity

theorem LLFPCond_aux_S2003_density_continuous (M : ℝ) : Continuous (LLFPS2003Density L u M) := by
  unfold LLFPS2003Density
  exact continuous_const.mul ((LLFPCond_aux_F12_height_continuous L u).comp
    ((continuous_neg).div_const 2))

/-- S2-002 (`sp:eq:vbound`) on the density, for ANY `u in L^2(T_L)`: `rho <= (1/(pi M)) int_0^L |u|`. -/
theorem LLFPS2003_density_le_L1 {M : ℝ} (hM : 0 < M) (r : ℝ) :
    LLFPS2003Density L u M r ≤
      (1 / (Real.pi * M)) * ∫ t in (0 : ℝ)..L, ‖periodRawPotential L u t‖ := by
  have hL : 0 < L := Fact.out
  have h := (LiebLiniger.FixedPeriod.SpectralHeightS2002.actualPeriodHeight_le_physicalL1 L u (-r / 2)).2
  unfold LLFPS2003Density
  have hc : 0 ≤ L / (Real.pi * M) := by positivity
  calc (L / (Real.pi * M)) * rescaledPeriodHeight L u (-r / 2)
      ≤ (L / (Real.pi * M)) * ((1 / L) * ∫ t in (0 : ℝ)..L, ‖periodRawPotential L u t‖) :=
        mul_le_mul_of_nonneg_left h hc
    _ = (1 / (Real.pi * M)) * ∫ t in (0 : ℝ)..L, ‖periodRawPotential L u t‖ := by
        field_simp

/-- S2-002 for the class of a continuous field `f` on the circle: `rho <= L ‖f‖_infty / (pi M)`
(the source bound `‖rho‖_infty <= L ‖u_E‖_infty / (pi M)`). -/
theorem LLFPS2003_density_le_sup (f : C(AddCircle L, ℂ)) {M : ℝ} (hM : 0 < M) (r : ℝ) :
    LLFPS2003Density L
      ((ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (AddCircle L)) ℂ) f) M r ≤
      L * ‖f‖ / (Real.pi * M) := by
  have hL : 0 < L := Fact.out
  have h := (LiebLiniger.FixedPeriod.SpectralHeightS2002.actualPeriodHeight_le_physicalSupNorm L f (-r / 2))
  have h2 := h.1
  have h3 : rescaledPeriodHeight L
      ((ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (AddCircle L)) ℂ) f) (-r / 2) ≤ ‖f‖ :=
    h.2.1.trans h.2.2
  unfold LLFPS2003Density
  have hc : 0 ≤ L / (Real.pi * M) := by positivity
  calc (L / (Real.pi * M)) * rescaledPeriodHeight L
        ((ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (AddCircle L)) ℂ) f) (-r / 2)
      ≤ (L / (Real.pi * M)) * ‖f‖ := mul_le_mul_of_nonneg_left h3 hc
    _ = L * ‖f‖ / (Real.pi * M) := by ring

/-! ### Measure-theoretic bookkeeping -/

/-- Total mass: `sigma_u(R) = M` gives `int rho = 1` in `[0, oo]`. -/
theorem LLFPCond_aux_S2003_lintegral_density {M : ℝ} (hM : 0 < M)
    (hmass : reflectedGapMeasure L u univ = ENNReal.ofReal M) :
    ∫⁻ r : ℝ, ENNReal.ofReal (LLFPS2003Density L u M r) = 1 := by
  have h1 : ∀ r : ℝ, ENNReal.ofReal (LLFPS2003Density L u M r) =
      ENNReal.ofReal M⁻¹ *
        ENNReal.ofReal ((L / Real.pi) * rescaledPeriodHeight L u (-r / 2)) := by
    intro r
    rw [LLFPCond_aux_S2003_density_eq]
    exact ENNReal.ofReal_mul (inv_nonneg.2 hM.le)
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : ∫⁻ r : ℝ, ENNReal.ofReal ((L / Real.pi) * rescaledPeriodHeight L u (-r / 2)) =
      reflectedGapMeasure L u univ := by
    unfold reflectedGapMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [h2, hmass, ← ENNReal.ofReal_mul (inv_nonneg.2 hM.le), inv_mul_cancel₀ hM.ne', ENNReal.ofReal_one]

/-- Generic density transfer: integrals against `volume.withDensity (ofReal f)` for a continuous nonnegative `f`. -/
theorem LLFPCond_aux_S2003_withDensity_integral {f : ℝ → ℝ} (hf0 : ∀ r, 0 ≤ f r) (hfc : Continuous f)
    (g : ℝ → ℝ) :
    (Integrable g (volume.withDensity fun r => ENNReal.ofReal (f r)) ↔
        Integrable (fun r => f r * g r)) ∧
      ∫ r, g r ∂(volume.withDensity fun r => ENNReal.ofReal (f r)) = ∫ r, f r * g r := by
  have hfm : Measurable (fun r => (f r).toNNReal) := hfc.measurable.real_toNNReal
  have hmeas : (volume.withDensity fun r => ENNReal.ofReal (f r)) =
      volume.withDensity (fun r => ((f r).toNNReal : ℝ≥0∞)) := rfl
  have hsmul : ∀ r : ℝ, (f r).toNNReal • g r = f r * g r := fun r => by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hf0 r), smul_eq_mul]
  have hfun : (fun r : ℝ => (f r).toNNReal • g r) = fun r => f r * g r := funext hsmul
  refine ⟨?_, ?_⟩
  · rw [hmeas, integrable_withDensity_iff_integrable_smul hfm, hfun]
  · rw [hmeas, integral_withDensity_eq_integral_smul hfm, hfun]

/-- A nonnegative continuous bounded density of mass one lies in `L^1 ∩ L^2 ∩ L^infty` and defines a probability measure. -/
theorem LLFPCond_aux_S2003_lebesgue_package {ρ : ℝ → ℝ} (hρ0 : ∀ r, 0 ≤ ρ r) (hρc : Continuous ρ)
    (hmass : ∫⁻ r : ℝ, ENNReal.ofReal (ρ r) = 1) {C : ℝ} (hC : ∀ r, ρ r ≤ C) :
    Integrable ρ ∧ ∫ r, ρ r = 1 ∧ IsProbabilityMeasure (volume.withDensity fun r => ENNReal.ofReal (ρ r)) ∧
      MemLp ρ 2 volume ∧ MemLp ρ ⊤ volume := by
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume] ρ := Filter.Eventually.of_forall hρ0
  have hint : Integrable ρ := by
    refine ⟨hρc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, hmass]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_, ?_, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hρc.aestronglyMeasurable, hmass]
    simp
  · refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hmass
  · rw [memLp_two_iff_integrable_sq hρc.aestronglyMeasurable]
    refine Integrable.mono' (hint.const_mul C) (hρc.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => ?_)
    have h0 := hρ0 r
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 2), pow_two]
    exact mul_le_mul_of_nonneg_right (hC r) h0
  · refine memLp_top_of_bound hρc.aestronglyMeasurable C (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hρ0 r)]
    exact hC r

/-- Atomlessness of an absolutely continuous measure `rho dr`: every singleton is null. -/
theorem LLFPCond_aux_S2003_singleton_null (ρ : ℝ → ℝ) (x : ℝ) :
    (volume.withDensity fun r => ENNReal.ofReal (ρ r)) {x} = 0 :=
  withDensity_absolutelyContinuous _ _ (measure_singleton x)

/-- Second moment: from F0-013 (`j = 1`) for a smooth representative `U`, `int r^2 rho = Q_2(u)/M`. -/
theorem LLFPS2003_second_moment (M : ℝ) (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (hper : Function.Periodic U L)
    (hu : (u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] AddCircle.liftIoc L 0 U) :
    Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u M r) ∧
      ∫ r : ℝ, r ^ 2 * LLFPS2003Density L u M r = periodLocalCharge L U 1 / M := by
  have hL : 0 < L := Fact.out
  obtain ⟨hI, hV⟩ := LLFPF0013_even_moment L U hU hper u hu 1
  set ρσ : ℝ → ℝ := fun r => (L / Real.pi) * rescaledPeriodHeight L u (-r / 2) with hρσ
  have hρσ0 : ∀ r, 0 ≤ ρσ r := fun r => by
    have := LLFPCond_aux_F12_height_nonneg L u (-r / 2)
    simp only [hρσ]; positivity
  have hρσc : Continuous ρσ := by
    simp only [hρσ]
    exact continuous_const.mul ((LLFPCond_aux_F12_height_continuous L u).comp
      ((continuous_neg).div_const 2))
  have hmeas : reflectedGapMeasure L u = volume.withDensity fun r => ENNReal.ofReal (ρσ r) := rfl
  obtain ⟨hiff, hint⟩ := LLFPCond_aux_S2003_withDensity_integral hρσ0 hρσc (fun r : ℝ => r ^ (2 * 1))
  rw [hmeas] at hI hV
  have hI' : Integrable (fun r : ℝ => ρσ r * r ^ (2 * 1)) := hiff.1 hI
  have hV' : ∫ r : ℝ, ρσ r * r ^ (2 * 1) = periodLocalCharge L U 1 := by rw [← hint]; exact hV
  have hkey : ∀ r : ℝ, r ^ 2 * LLFPS2003Density L u M r = M⁻¹ * (ρσ r * r ^ (2 * 1)) := fun r => by
    rw [LLFPCond_aux_S2003_density_eq]; simp only [hρσ]; ring
  simp_rw [hkey]
  refine ⟨hI'.const_mul _, ?_⟩
  rw [integral_const_mul, hV', div_eq_inv_mul]

end Density

end LiebLiniger.FixedPeriod.Conditional
