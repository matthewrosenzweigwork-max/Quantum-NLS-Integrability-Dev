import LiebLiniger.FixedPeriod.Conditional.Nls004G03
import LiebLiniger.FixedPeriod.Conditional.Nls004G27Rem
import LiebLiniger.FixedPeriod.Conditional.Nls004G27Adm
import LiebLiniger.FixedPeriod.Conditional.NlsTwoInverse
import LiebLiniger.FixedPeriod.Quantum.PhysicalUnitDiscriminantAnalytic

 






set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory Set NlsGge NlsGge.Pilot NlsGge.Weights NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def G22T_Admissible (b : ℝ) (d : ℕ → ℝ) (E : ℤ → ℝ) : Prop :=
  (∀ m, 0 ≤ E m) ∧
    Summable (fun m => rate b d m * E m * jn m ^ (-(3 / 2 : ℝ)))

def G22T_polar (E : ℤ → ℝ) (θ : ℤ → Circle) : ℤ → ℂ :=
  fun n => (Real.sqrt (E (-n)) : ℂ) * (θ (-n) : ℂ)

def G22T_inverseActionAngle (E : ℤ → ℝ) (θ : ℤ → Circle) : PhysicalL2 :=
  NlsGge.ThirdConsultation.I.physicalOfSequence (G22T_polar E θ)

def G22T_discriminant (u : PhysicalL2) (ζ : ℂ) : ℂ :=
  NlsGge.GK38.discrim (NlsGge.GK38.realSlice u) ζ

def G22T_reflectedGapDifference (W : ℝ → ℝ) (u : PhysicalL2) (m : ℤ) : ℝ :=
  gapRemainderTermE02_38 W u (-m)

private theorem G22T_admissible_iff (b : ℝ) (d : ℕ → ℝ) (E : ℤ → ℝ) :
    G22T_Admissible b d E ↔ admissibleGeom b d E := by
  have hterms : (fun m => rate b d m * E m * jn m ^ (-(3 / 2 : ℝ))) =
      (fun m => rate b d m * E m / jn m ^ (3 / 2 : ℝ)) := by
    funext m
    have hjn : 0 ≤ jn m := Real.sqrt_nonneg _
    exact (congrArg (fun t : ℝ => rate b d m * E m * t)
      (Real.rpow_neg hjn (3 / 2 : ℝ))).trans (div_eq_mul_inv _ _).symm
  unfold G22T_Admissible admissibleGeom
  rw [hterms]

private theorem G22T_polar_eq_coords (E : ℤ → ℝ) (θ : ℤ → Circle) :
    G22T_polar E θ = LLFPS2001Coords E (fun m => Complex.arg (θ m : ℂ)) := by
  funext n
  change _ * (θ (-n) : ℂ) = _ * Complex.exp _
  rw [← Circle.coe_exp, Circle.exp_arg]

private theorem G22T_admissible_summable {b lo up : ℝ} (hb : 0 < b)
    (d : BoundedCoefficients lo up) (E : ℤ → ℝ) (hE : G22T_Admissible b d.val E) :
    Summable E := by
  have h := (G22T_admissible_iff b d.val E).mp hE
  obtain ⟨C, _, hC⟩ := polynomial_rate_dominates hb d.property.1 d.property.2.1 (3 / 2 : ℝ)
  refine (h.2.mul_left C).of_nonneg_of_le h.1 (fun m => ?_)
  have hp : 0 < jn m ^ (3 / 2 : ℝ) := by
    apply Real.rpow_pos_of_pos
    unfold jn
    exact Real.sqrt_pos.mpr (by positivity)
  calc
    E m = jn m ^ (3 / 2 : ℝ) * E m / jn m ^ (3 / 2 : ℝ) := by field_simp
    _ ≤ (C * rate b d.val m) * E m / jn m ^ (3 / 2 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hC d m) (h.1 m)) hp.le
    _ = C * (rate b d.val m * E m / jn m ^ (3 / 2 : ℝ)) := by ring

private theorem G22T_polar_mem {b lo up : ℝ} (hb : 0 < b)
    (d : BoundedCoefficients lo up) (E : ℤ → ℝ) (hE : G22T_Admissible b d.val E)
    (θ : ℤ → Circle) : Memℓp (G22T_polar E θ) 2 := by
  rw [G22T_polar_eq_coords]
  exact LLFPCond_aux_S2001_coords_mem E _ hE.1 (G22T_admissible_summable hb d E hE)

private theorem G22T_same_inverse (E : ℤ → ℝ) (θ : ℤ → Circle)
    (hp : Memℓp (G22T_polar E θ) 2) :
    G22T_inverseActionAngle E θ = Phi_actual.symm ⟨G22T_polar E θ, hp⟩ :=
  NlsTwo.inverseReflectedPolar_same_inverse (E, θ) hp

private theorem G22T_unit_inverse (E : ℤ → ℝ) (θ : ℤ → Circle)
    (hp : Memℓp (G22T_polar E θ) 2) :
    periodRescaledPhysicalPotential 1
      (LLFPS2001InverseBirkhoff 1 Phi_actual E (fun m => Complex.arg (θ m : ℂ))) =
      G22T_inverseActionAngle E θ := by
  have hm : Memℓp (LLFPS2001Coords E (fun m => Complex.arg (θ m : ℂ))) 2 :=
    G22T_polar_eq_coords E θ ▸ hp
  rw [LLFPS2001_inverseBirkhoff_eq 1 Phi_actual E _ hm,
    ← periodPhysicalRescalingCLM_apply]
  change LLFPCond_aux_F6_S 1 (LLFPCond_aux_F6_inv 1 Phi_actual _) = _
  rw [LLFPCond_aux_S2001_S_inv]
  simp only [Real.sqrt_one, Complex.ofReal_one, one_smul]
  rw [G22T_same_inverse E θ hp]
  congr 1
  exact Subtype.ext (G22T_polar_eq_coords E θ).symm

/-- Clause (i): the full physical discriminant is identical for all Circle
phases of every admissible action sequence. The inverse is the same actual map. -/
theorem G22T_discriminant_phase_independent {b lo up : ℝ} (hb : 0 < b)
    (d : BoundedCoefficients lo up) (E : ℤ → ℝ)
    (hE : G22T_Admissible b d.val E) (θ θ' : ℤ → Circle) (ζ : ℂ) :
    G22T_discriminant (G22T_inverseActionAngle E θ) ζ =
      G22T_discriminant (G22T_inverseActionAngle E θ') ζ := by
  have hmem := G22T_polar_mem hb d E hE
  have hact (η : ℤ → Circle) (n : ℤ) :
      periodGapAction 1 (LLFPS2001InverseBirkhoff 1 Phi_actual E
        (fun m => Complex.arg (η m : ℂ))) n = E (-n) := by
    have hm : Memℓp (LLFPS2001Coords E (fun m => Complex.arg (η m : ℂ))) 2 :=
      G22T_polar_eq_coords E η ▸ hmem η
    rw [LLFPS2001_inverseBirkhoff_eq 1 Phi_actual E _ hm,
      ← F0017.gapAction_eq_normSq 1 llfp_extBirkhoffContract_of_actual,
      LLFPCond_aux_F6_right_inv]
    exact LLFPCond_aux_S2001_coords_norm_sq E _ hE.1 n
  have hd := (F0017.LLFPF0017_conditional 1 Phi_actual
    llfp_extBirkhoffContract_of_actual
    (LLFPS2001InverseBirkhoff 1 Phi_actual E (fun m => Complex.arg (θ m : ℂ)))
    (LLFPS2001InverseBirkhoff 1 Phi_actual E (fun m => Complex.arg (θ' m : ℂ)))).2
    (fun n => (hact θ n).trans (hact θ' n).symm) ζ
  rw [periodRawDiscriminant_eq_unitGK, periodRawDiscriminant_eq_unitGK,
    G22T_unit_inverse E θ (hmem θ), G22T_unit_inverse E θ' (hmem θ')] at hd
  simpa only [Complex.ofReal_one, one_mul, G22T_discriminant] using hd

private theorem G22T_gap_integrable (W : ℝ → ℝ) (hW : Continuous W)
    (u : Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) (m : ℤ) :
    IntegrableOn (fun r => W r - W (2 * Real.pi * (m : ℝ)))
      (reflectedGap 1 u m) (reflectedGapMeasure 1 u) := by
  have hv := LLFPCond_aux_F12_height_continuous 1 u
  have hd : Measurable (fun r : ℝ => ENNReal.ofReal ((1 / Real.pi) * rescaledPeriodHeight 1 u (-r / 2))) := by
    fun_prop
  have hn (r : ℝ) : 0 ≤ (1 / Real.pi) * rescaledPeriodHeight 1 u (-r / 2) :=
    mul_nonneg (by positivity) (LLFPCond_aux_F12_height_nonneg 1 u _)
  unfold IntegrableOn reflectedGapMeasure
  rw [restrict_withDensity (measurableSet_reflectedGap 1 u m),
    integrable_withDensity_iff_integrable_smul' hd (by simp)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  rw [LLFPF0012_reflectedGap_eq_Icc]
  exact (((continuous_const.mul (hv.comp (continuous_id.neg.div_const 2))).mul
    (hW.sub continuous_const)).continuousOn).integrableOn_Icc

/-- r=-2ζ reverses endpoints, has absolute real Jacobian 2, and preserves the even weight. -/
private theorem G22T_gap_identity (W : ℝ → ℝ) (hW : Continuous W) (hEven : Function.Even W)
    (u : Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) (m : ℤ) :
    (∫ r in reflectedGap 1 u m,
      (W r - W (2 * Real.pi * (m : ℝ))) ∂reflectedGapMeasure 1 u) =
      gapRemainderTermE02_38 W (periodRescaledPhysicalPotential 1 u) (-m) := by
  have hint := G22T_gap_integrable W hW u m
  have hv := LLFPCond_aux_F12_height_continuous 1 u
  have hd : Measurable (fun r : ℝ => ENNReal.ofReal ((1 / Real.pi) * rescaledPeriodHeight 1 u (-r / 2))) := by
    fun_prop
  have hn (r : ℝ) : 0 ≤ (1 / Real.pi) * rescaledPeriodHeight 1 u (-r / 2) :=
    mul_nonneg (by positivity) (LLFPCond_aux_F12_height_nonneg 1 u _)
  have hN : IntegrableOn (fun x : ℝ =>
      (W (2*x) - W (2*Real.pi*((-m : ℤ) : ℝ))) *
        actualGapHeightE02_38 (periodRescaledPhysicalPotential 1 u) x)
      (rescaledPeriodGap 1 u (-m)) := by
    unfold rescaledPeriodGap
    exact (((hW.comp (continuous_const.mul continuous_id)).sub continuous_const).mul
      (continuous_actualGapHeightE02_38 _)).continuousOn.integrableOn_Icc
  rw [reflectedGapMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul hd
    (by simp) _ (measurableSet_reflectedGap 1 u m)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  unfold reflectedGap
  rw [integral_image_eq_integral_abs_deriv_smul
    (f := fun x : ℝ => -2 * x) (f' := fun _ => -2)
    (LLFPCond_aux_F12_measurableSet_gap 1 u (-m))
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul (-2 : ℝ)).hasDerivWithinAt)
    (fun x _ y _ hxy => by simpa using hxy)]
  have heq : (fun x : ℝ => |(-2 : ℝ)| •
      ((1 / Real.pi * rescaledPeriodHeight 1 u (-(-2*x)/2)) *
        (W (-2*x) - W (2*Real.pi*(m : ℝ))))) =
      fun x : ℝ => (2 / Real.pi) *
        ((W (2*x) - W (2*Real.pi*((-m : ℤ) : ℝ))) *
          actualGapHeightE02_38 (periodRescaledPhysicalPotential 1 u) x) := by
    funext x
    rw [show -(-2*x)/2 = x by ring, rescaledPeriodHeight_eq_unit]
    simp only [one_mul, div_one, Int.cast_neg, mul_neg,
      show -2*x = -(2*x) by ring, hEven.eq, abs_neg, abs_two, smul_eq_mul]
    ring
  rw [heq, integral_const_mul]
  unfold gapRemainderTermE02_38
  congr 1
  simp only [rescaledPeriodGap, div_one]
  have hab : actualGapLowerAllE02_38 (periodRescaledPhysicalPotential 1 u) (-m) ≤
      actualGapUpperAllE02_38 (periodRescaledPhysicalPotential 1 u) (-m) := by
    obtain ⟨y, hy⟩ := (actualGapLevelSet_eq_Icc_E02_38 (periodRescaledPhysicalPotential 1 u) (-m)).1
    have hyI : y ∈ Icc (actualGapLowerAllE02_38 (periodRescaledPhysicalPotential 1 u) (-m))
        (actualGapUpperAllE02_38 (periodRescaledPhysicalPotential 1 u) (-m)) := by
      rw [← (actualGapLevelSet_eq_Icc_E02_38 (periodRescaledPhysicalPotential 1 u) (-m)).2]
      exact hy
    exact le_trans hyI.1 hyI.2
  rw [intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc]


/-- Clause (ii): absolute convergence of the literal reflected physical gap
series for every admissible action sequence and every Circle phase sequence. -/
theorem G22T_summable_reflectedGapDifference {b lo up : ℝ} (hb : 0 < b)
    (d : BoundedCoefficients lo up) (E : ℤ → ℝ)
    (hE : G22T_Admissible b d.val E) (θ : ℤ → Circle) :
    Summable (fun m => |G22T_reflectedGapDifference (V b d.val)
      (G22T_inverseActionAngle E θ) m|) := by
  let L : ℝ := 1 / b
  have hL : 0 < L := one_div_pos.mpr hb
  letI : Fact (0 < L) := ⟨hL⟩
  let c : BoundedCoefficients (lo / b) (up / b) :=
    ⟨(fun j => d.val j / b), div_pos d.property.1 hb,
      div_le_div_of_nonneg_right d.property.2.1 hb.le,
      fun j => ⟨div_le_div_of_nonneg_right (d.property.2.2 j).1 hb.le,
        div_le_div_of_nonneg_right (d.property.2.2 j).2 hb.le⟩⟩
  have hscale : 1 / L = b := one_div_one_div b
  have hcoef : (fun j => c.val j / L) = d.val := by
    funext j
    dsimp only [c, L]
    field_simp [hb.ne']
  have hscaledE : (fun m => L * (E m / L)) = E :=
    funext fun m => mul_div_cancel₀ _ hL.ne'
  have hAdm : (fun m => E m / L) ∈ Spectral.admissibleActionSet c.val L := by
    apply (admissible_scale (NlsTwo.coefficientBounds c) (fun m => E m / L)).mp
    rw [hscale, hcoef, hscaledE]
    exact (G22T_admissible_iff b d.val E).mp hE
  let η : ℤ → ℝ := fun m => Complex.arg (θ m : ℂ)
  let D := actionsOfAdmissible (NlsTwo.coefficientBounds c) L hL (fun m => E m / L) hAdm
  obtain ⟨_, _, _, _, hsum⟩ := LLFPS4014_conditional_carrier Phi_actual D
    llfp_extBirkhoffContract_of_actual η
  have hlabel (m : ℤ) :
      unitLabelRemainder b d.val (LLFPS2001InverseBirkhoff 1 Phi_actual E η) m =
        classicalLabelRemainder Phi_actual D η m := by
    have h := unitLabelRemainder_eq_classicalLabelRemainder_actual
      (NlsTwo.coefficientBounds c) L hL E hAdm η m
    simpa only [hscale, hcoef] using h
  have hW : Continuous (V b d.val) :=
    (Spectral.fullWeight_contDiff (NlsTwo.coefficientBounds d)).continuous.comp
      (continuous_const.mul continuous_id)
  have hEven : Function.Even (V b d.val) := by
    intro r
    change weight d.val (b * -r) = weight d.val (b * r)
    rw [mul_neg, weight_even]
  have hp := G22T_polar_mem hb d E hE θ
  refine hsum.2.1.congr (fun m => ?_)
  congr 1
  rw [← hlabel m]
  have hgap := G22T_gap_identity (V b d.val) hW hEven
    (LLFPS2001InverseBirkhoff 1 Phi_actual E η) m
  rw [G22T_unit_inverse E θ hp] at hgap
  exact hgap

end LiebLiniger.FixedPeriod.Conditional.Nls004
