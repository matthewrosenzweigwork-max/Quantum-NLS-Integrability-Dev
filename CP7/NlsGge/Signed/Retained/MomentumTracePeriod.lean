import NlsGge.Signed.PhysicalPeriodMonodromy
import NlsGge.Signed.PhysicalPeriodIdentities
import NlsGge.Signed.Retained.MomentumTraceUnit
import NlsGge.Signed.PeriodicGaussian
import NlsGge.ThirdConsultation.G6.BirkhoffBasic
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Hierarchy.A01Spectral38
import NlsGge.Spectral.ActualFirstMomentE02_38
import NlsGge.Spectral.ActualComplexZsDysonProductHasSumV2
import NlsGge.Birkhoff.S01Translation38
import NlsGge.ThirdConsultation.G1.Round5

set_option autoImplicit false
open MeasureTheory NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Signed.Periodic
open NlsGge.HierarchyRiccati.Core NlsGge.Birkhoff
open scoped ContDiff
noncomputable section

namespace NlsGge.Signed.Periodic.CP7MomentumTraceProbe

/-- The literal period-one field `v(y) = L u(L y)`. -/
def periodUnitize (L : ℝ) (u : SmoothPeriodic L) : SmoothPeriodic 1 :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff
    (fun y => (L : ℂ) * u.val.toFun (L * y))
    (contDiff_const.mul ((smoothPeriodic_contDiff L u).comp
      (contDiff_const.mul contDiff_id))), by
    intro y
    change (L : ℂ) * u.val.toFun (L * (y + 1)) = (L : ℂ) * u.val.toFun (L * y)
    rw [mul_add, mul_one, u.property (L * y)]⟩

/-- Literal copy (IN-PHYSICAL-PERIOD probe): actual L² class of `L u(L ·)` with normalized Haar. -/
def unitL2 (L : ℝ) (u : SmoothPeriodic L) : PhysicalL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 (periodUnitize L u))

/-- Literal copy: the SAME concrete period-one Φ with the physical normalization. -/
def physicalPhi (L : ℝ) (u : SmoothPeriodic L) (n : ℤ) : ℂ :=
  (Real.sqrt L : ℂ)⁻¹ * physicalBirkhoff (unitL2 L u) n

/-- Literal copy: half trace of the actual ordered Dyson series on the physical interval `[0,L]`. -/
def physicalHalfTrace (L : ℝ) (u : SmoothPeriodic L) (ζ : ℂ) : ℂ :=
  Matrix.trace (actualComplexZsDysonTsum u.val.toFun ζ L) / 2

/-- Literal copy: physical gap height `v_L` (imaginary quasimomentum, `k_L(ζ) ∼ ζ`). -/
def physicalHeight (L : ℝ) (u : SmoothPeriodic L) (lam : ℝ) : ℝ :=
  L⁻¹ * Real.arcosh (max 1 ‖physicalHalfTrace L u (lam : ℂ)‖)

/-- NEW: physical momentum `P_L(u) = Im ∫₀ᴸ conj(u) u_x` (period-`L` analogue of `momentumE02_38`). -/
def physicalMomentum (L : ℝ) (u : SmoothPeriodic L) : ℝ :=
  (∫ x in (0 : ℝ)..L, star (u.val.toFun x) * deriv u.val.toFun x).im

/-- NEW: the translate `u(· + t)` as a smooth `L`-periodic field. -/
def periodTranslate (L t : ℝ) (u : SmoothPeriodic L) : SmoothPeriodic L :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff (fun x => u.val.toFun (x + t))
    ((smoothPeriodic_contDiff L u).comp (contDiff_id.add contDiff_const)), by
    intro x
    change u.val.toFun (x + L + t) = u.val.toFun (x + t)
    rw [add_right_comm, u.property (x + t)]⟩

end NlsGge.Signed.Periodic.CP7MomentumTraceProbe

namespace NlsGge.Signed.Retained.MomentumTracePeriod

open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7MomentumTraceProbe
open NlsGge.Signed.Retained.MomentumTraceUnit

/-- Equality of the literal period-one field with the nls scaling copy. -/
theorem mt_periodUnitize (L : ℝ) (u : SmoothPeriodic L) :
    CP7MomentumTraceProbe.periodUnitize L u = NlsGge.Signed.Periodic.periodUnitize L u := rfl

theorem mt_unitL2 (L : ℝ) (u : SmoothPeriodic L) :
    CP7MomentumTraceProbe.unitL2 L u = CP7PhysicalPeriodProbe.unitL2 L u := rfl

theorem mt_physicalHeight (L : ℝ) (u : SmoothPeriodic L) (lam : ℝ) :
    CP7MomentumTraceProbe.physicalHeight L u lam = CP7PhysicalPeriodProbe.physicalHeight L u lam := rfl

theorem mt_physicalPhi (L : ℝ) (u : SmoothPeriodic L) (n : ℤ) :
    CP7MomentumTraceProbe.physicalPhi L u n = CP7PhysicalPeriodProbe.physicalPhi L u n := rfl

theorem mt_periodTranslate (L t : ℝ) (u : SmoothPeriodic L) :
    CP7MomentumTraceProbe.periodTranslate L t u = NlsGge.Signed.Periodic.periodTranslate L t u := rfl

/-- The literal unitized field is the unit smooth class used by the unit-period development. -/
theorem unitL2_eq_smooth (L : ℝ) (u : SmoothPeriodic L) :
    CP7MomentumTraceProbe.unitL2 L u =
      smoothL2_38 (CP7MomentumTraceProbe.periodUnitize L u).val.toFun
        (smoothPeriodic_contDiff 1 (CP7MomentumTraceProbe.periodUnitize L u))
        (CP7MomentumTraceProbe.periodUnitize L u).property :=
  NlsGge.Signed.Periodic.physical_unitL2_eq_smoothL2 L u

/-- Unitized momentum: `P_1(v) = L² P_L(u)`. -/
theorem momentumE02_unitize (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    momentumE02_38 (CP7MomentumTraceProbe.periodUnitize L u).val.toFun =
      L ^ 2 * physicalMomentum L u :=
  momentum_periodUnitize L hL u

theorem height_scaling (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (lam : ℝ) :
    actualGapHeightE02_38 (CP7MomentumTraceProbe.unitL2 L u) (L * lam) =
      L * physicalHeight L u lam :=
  NlsGge.Signed.Periodic.physicalHeight_period_scaling L hL u lam

/-- Clause 6: finite first odd moment and `(2L/π)∫(2λ)v_L = -P_L`. -/
theorem period_odd_trace (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    Integrable (fun lam : ℝ => (2 * lam) * physicalHeight L u lam) ∧
      (2 * L / Real.pi) * ∫ lam : ℝ, (2 * lam) * physicalHeight L u lam = -physicalMomentum L u := by
  set V := CP7MomentumTraceProbe.periodUnitize L u with hV
  obtain ⟨hint, hval⟩ := unit_odd_trace V.val.toFun (smoothPeriodic_contDiff 1 V) V.property
  rw [← unitL2_eq_smooth L u] at hint hval
  rw [momentumE02_unitize L hL u] at hval
  set g : ℝ → ℝ := fun mu => (2 * mu) * actualGapHeightE02_38 (CP7MomentumTraceProbe.unitL2 L u) mu
    with hg
  have hfg : (fun lam : ℝ => (2 * lam) * physicalHeight L u lam) =
      fun lam => (L ^ 2)⁻¹ * g (L * lam) := by
    funext lam
    simp only [hg, height_scaling L hL u lam]
    field_simp
  have hint' : Integrable (fun lam : ℝ => g (L * lam)) :=
    hint.comp_mul_left' hL.ne'
  refine ⟨?_, ?_⟩
  · rw [hfg]; exact hint'.const_mul _
  · rw [hfg, integral_const_mul, Measure.integral_comp_mul_left g L,
      abs_of_pos (inv_pos.2 hL), smul_eq_mul]
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    have hL0 : L ≠ 0 := hL.ne'
    have : (2 / Real.pi) * ∫ mu, g mu = -(L ^ 2 * physicalMomentum L u) := hval
    calc (2 * L / Real.pi) * ((L ^ 2)⁻¹ * (L⁻¹ * ∫ mu, g mu))
        = (L ^ 2)⁻¹ * ((2 / Real.pi) * ∫ mu, g mu) := by field_simp
      _ = -physicalMomentum L u := by rw [this]; field_simp

/-- Clauses 7: action sum `∑ (2πn/L)|Φ_L(n)|² = -P_L`. -/
theorem period_action_sum (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    Summable (fun n : ℤ => 2 * Real.pi * (n : ℝ) / L * ‖physicalPhi L u n‖ ^ 2) ∧
    HasSum (fun n : ℤ => 2 * Real.pi * (n : ℝ) / L * ‖physicalPhi L u n‖ ^ 2)
      (-physicalMomentum L u) := by
  set V := CP7MomentumTraceProbe.periodUnitize L u with hV
  obtain ⟨-, hsum⟩ := momentum_hasSum_smooth V.val.toFun (smoothPeriodic_contDiff 1 V) V.property
  rw [← unitL2_eq_smooth L u] at hsum
  rw [momentumE02_unitize L hL u] at hsum
  have h2 := hsum.mul_left ((L ^ 2)⁻¹)
  have hterm : ∀ n : ℤ, 2 * Real.pi * (n : ℝ) / L * ‖physicalPhi L u n‖ ^ 2 =
      (L ^ 2)⁻¹ * (2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff (CP7MomentumTraceProbe.unitL2 L u) n‖ ^ 2) := by
    intro n
    have hL0 : L ≠ 0 := hL.ne'
    have hn : ‖physicalPhi L u n‖ ^ 2 = L⁻¹ * ‖physicalBirkhoff (CP7MomentumTraceProbe.unitL2 L u) n‖ ^ 2 := by
      unfold physicalPhi
      rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hL),
        inv_pow, Real.sq_sqrt hL.le]
    rw [hn]; field_simp
  have hres : (L ^ 2)⁻¹ * (-(L ^ 2 * physicalMomentum L u)) = -physicalMomentum L u := by
    field_simp
  rw [hres] at h2
  have h3 : HasSum (fun n : ℤ => 2 * Real.pi * (n : ℝ) / L * ‖physicalPhi L u n‖ ^ 2)
      (-physicalMomentum L u) := by
    refine h2.congr_fun ?_
    intro n; exact hterm n
  exact ⟨h3.summable, h3⟩

/-- Clause 8: phase factor `e^{-2πint/L}`. -/
theorem period_translate_phase (L : ℝ) (hL : 0 < L) (t : ℝ) (u : SmoothPeriodic L) (n : ℤ) :
    physicalPhi L (CP7MomentumTraceProbe.periodTranslate L t u) n =
      Complex.exp (-(2 * Real.pi * (n : ℝ) * t / L : ℝ) * Complex.I) * physicalPhi L u n := by
  have hT : CP7MomentumTraceProbe.periodTranslate L t u = NlsGge.Signed.Periodic.periodTranslate L t u := rfl
  have e1 : CP7MomentumTraceProbe.unitL2 L (CP7MomentumTraceProbe.periodTranslate L t u) =
      translateL2_38 (t / L) (CP7MomentumTraceProbe.unitL2 L u) := by
    rw [unitL2_eq_smooth L (CP7MomentumTraceProbe.periodTranslate L t u), unitL2_eq_smooth L u,
      translateL2_38_smoothL2_38]
    have e := periodUnitize_translate L hL t u
    simp only [hT]
    congr 1
    · exact congrArg (fun v : SmoothPeriodic 1 => v.val.toFun) e
  unfold physicalPhi
  rw [e1, physicalBirkhoff_translate]
  have : (2 * Real.pi * (n : ℝ) * (t / L) : ℝ) = 2 * Real.pi * (n : ℝ) * t / L := by ring
  rw [this]; ring

end NlsGge.Signed.Retained.MomentumTracePeriod
