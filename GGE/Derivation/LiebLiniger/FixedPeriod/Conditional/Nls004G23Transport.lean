import LiebLiniger.FixedPeriod.Conditional.Nls004G23a
import LiebLiniger.FixedPeriod.Conditional.Nls004G27Adm
import LiebLiniger.FixedPeriod.Conditional.Nls004G27Rem
import LiebLiniger.FixedPeriod.Conditional.Nls004R5Scaling
import LiebLiniger.FixedPeriod.Conditional.NlsTwoRemainder

/-!
# G23 by physical-period transport (support only)

The literal admissibility uses the negative power from TASKS.md. `PW` is the
already defined product exponential law in G23a. Later clauses use the reflected
Circle polar map and the genuine Haar `PhysicalL2` carrier. No coefficient bound
on `geom b d` is introduced.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory NlsGge NlsGge.Pilot NlsGge.Weights
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal Topology
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

/-- The literal action condition, with no Sobolev strengthening. -/
def Admissible (b : ℝ) (d : ℕ → ℝ) (E : ℤ → ℝ) : Prop :=
  (∀ m, 0 ≤ E m) ∧
    Summable (fun m => rate b d m * E m * jn m ^ (-(3 / 2 : ℝ)))

theorem admissible_iff_geom (b : ℝ) (d : ℕ → ℝ) (E : ℤ → ℝ) :
    Admissible b d E ↔ admissibleGeom b d E := by
  have hterms : (fun m => rate b d m * E m * jn m ^ (-(3 / 2 : ℝ))) =
      fun m => rate b d m * E m / jn m ^ (3 / 2 : ℝ) := by
    funext m
    rw [Real.rpow_neg (show 0 ≤ jn m from Real.sqrt_nonneg _)]
    exact (div_eq_mul_inv _ _).symm
  unfold Admissible admissibleGeom
  rw [hterms]

theorem admissible_iff_scaled {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ) :
    Admissible (1 / L) (fun j => c j / L) E ↔
      (fun m => E m / L) ∈ Spectral.admissibleActionSet c L := by
  have : Fact (0 < L) := ⟨hL⟩
  have heq : (fun m => L * (E m / L)) = E :=
    funext fun m => mul_div_cancel₀ _ hL.ne'
  rw [admissible_iff_geom]
  simpa only [heq] using (admissible_scale (L := L) hc (fun m => E m / L))

/-- Borel measurability on all raw real actions, at the transported parameters. -/
theorem measurableSet_admissible_transport {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) :
    MeasurableSet {E | Admissible (1 / L) (fun j => c j / L) E} := by
  have heq : {E | Admissible (1 / L) (fun j => c j / L) E} =
      (fun E : ℤ → ℝ => fun m => E m / L) ⁻¹' Spectral.admissibleActionSet c L := by
    ext E
    exact admissible_iff_scaled hc L hL E
  rw [heq]
  exact (Spectral.admissibleActionSet_measurable c L).preimage (by fun_prop)

/-- The probability-one claim uses the actual action-law scaling, not G02. -/
theorem ae_admissible_transport {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) :
    ∀ᵐ E ∂Measure.infinitePi (fun m => expMeasure
      (rate (1 / L) (fun j => c j / L) m)),
      Admissible (1 / L) (fun j => c j / L) E := by
  have : Fact (0 < L) := ⟨hL⟩
  rw [← fullWeightActionLaw_map_mul L hL hc]
  apply (ae_map_iff (show Measurable (fun E : ℤ → ℝ => fun m => L * E m) by
    fun_prop).aemeasurable (measurableSet_admissible_transport hc L hL)).2
  filter_upwards [Spectral.admissibleActionSet_ae hc L] with E hE
  exact (admissible_iff_geom _ _ _).2 ((admissible_scale hc E).2 hE)

/-- Clause (i), including the existing literal PW name, for every bounded base. -/
theorem G23_i {lo up : ℝ} (b : ℝ) (d : BoundedCoefficients lo up) :
    MeasurableSet {E | Admissible b d.val E} ∧
      ∀ᵐ E ∂PW b d, Admissible b d.val E :=
  ⟨measurableSet_admissibleSet b d, ae_mem_admissibleSet b d⟩


local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Reflected physical labels, as required by F u n = -û(-n). -/
def polar (p : (ℤ → ℝ) × (ℤ → Circle)) : ℤ → ℂ :=
  fun n => (Real.sqrt (p.1 (-n)) : ℂ) * (p.2 (-n) : ℂ)

/-- The same actual NLS inverse on the whole raw product carrier. -/
def inverseActionAngle (p : (ℤ → ℝ) × (ℤ → Circle)) : PhysicalL2 :=
  NlsGge.ThirdConsultation.I.physicalOfSequence (polar p)

/-- Clause (ii) uses the reflected polar; hp imposes no sign restriction on E. -/
theorem G23_ii : Measurable inverseActionAngle ∧
    (∀ (p : (ℤ → ℝ) × (ℤ → Circle)) (hp : Memℓp (polar p) 2),
      inverseActionAngle p = Phi_actual.symm ⟨polar p, hp⟩) :=
  ⟨NlsTwo.measurable_inverseReflectedPolar, NlsTwo.inverseReflectedPolar_same_inverse⟩

/-- A measurable real representative of each Circle phase, including phase one. -/
def circlePhases (θ : ℤ → Circle) : ℤ → ℝ :=
  fun m => Complex.arg (θ m : ℂ)

/-- The Circle and real phases reconstruct identical coordinates, including
negative raw actions and zero actions. -/
theorem coords_circle (E : ℤ → ℝ) (θ : ℤ → Circle) :
    LLFPS2001Coords E (circlePhases θ) = polar (E, θ) := by
  funext n
  have hphase : Complex.exp ((Complex.arg (θ (-n) : ℂ) : ℂ) * Complex.I) =
      (θ (-n) : ℂ) := by
    simpa only [Circle.coe_exp] using
      congrArg (fun z : Circle => (z : ℂ)) (Circle.exp_arg (θ (-n)))
  exact congrArg (fun z : ℂ => (Real.sqrt (E (-n)) : ℂ) * z) hphase

/-- Exact period-one/Haar field equality; no comparison of just norms or actions. -/
theorem inverseActionAngle_eq_source (E : ℤ → ℝ) (θ : ℤ → Circle)
    (hp : Memℓp (polar (E, θ)) 2) :
    periodRescaledPhysicalPotential 1
      (LLFPS2001InverseBirkhoff 1 Phi_actual E (circlePhases θ)) =
        inverseActionAngle (E, θ) := by
  have hmem : Memℓp (LLFPS2001Coords E (circlePhases θ)) 2 := by
    rw [coords_circle]
    exact hp
  rw [LLFPS2001_inverseBirkhoff_eq _ _ _ _ hmem,
    ← periodPhysicalRescalingCLM_apply]
  change LLFPCond_aux_F6_S 1 (LLFPCond_aux_F6_inv 1 Phi_actual _) = _
  rw [LLFPCond_aux_S2001_S_inv]
  simp only [Real.sqrt_one, Complex.ofReal_one, one_smul]
  rw [G23_ii.2 (E, θ) hp]
  exact congrArg Phi_actual.symm (Subtype.ext (coords_circle E θ))


open Set NlsGge.SpectralFoundations F0007Chain
/-- The entire weight difference is integrable on each closed reflected gap. -/
theorem G23_gap_integrable (W : ℝ → ℝ) (hW : Continuous W)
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

/-- r=-2λ reverses endpoints, has absolute real Jacobian 2, and preserves the even weight. -/
theorem G23_gap_weight_identity (W : ℝ → ℝ) (hW : Continuous W) (hEven : Function.Even W)
    (u : Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) (m : ℤ) :
    (∫ r in reflectedGap 1 u m,
      (W r - W (2 * Real.pi * (m : ℝ))) ∂reflectedGapMeasure 1 u) =
      gapRemainderTermE02_38 (W) (periodRescaledPhysicalPotential 1 u) (-m) := by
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
      show -2*x = -(2*x) by ring, abs_neg, abs_two, smul_eq_mul]
    rw [hEven.eq (2 * x), hEven.eq (2 * Real.pi * (m : ℝ))]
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


/-- Literal NLS gap difference with the reflected label m ↦ -m and exact 2/π. -/
def reflectedGapDifference (W : ℝ → ℝ) (u : PhysicalL2) (m : ℤ) : ℝ :=
  gapRemainderTermE02_38 W u (-m)

/-- Bounds for dividing a bounded base by a positive physical period. -/
def G23_dividedBounds {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) : CoefficientBounds (fun j => c j / L) where
  lower := hc.lower / L
  upper := hc.upper / L
  lower_pos := div_pos hc.lower_pos hL
  lower_le_upper := div_le_div_of_nonneg_right hc.lower_le_upper hL.le
  lower_le j := div_le_div_of_nonneg_right (hc.lower_le j) hL.le
  le_upper j := div_le_div_of_nonneg_right (hc.le_upper j) hL.le

/-- Unit reflected-gap substitution for any bounded base and any geometric scale. -/
theorem reflectedGapDifference_eq_unitLabel {d : ℕ → ℝ} (hd : CoefficientBounds d)
    (b : ℝ) (u : PeriodL2 1) (m : ℤ) :
    reflectedGapDifference (V b d) (periodRescaledPhysicalPotential 1 u) m =
      unitLabelRemainder b d u m := by
  have hV : Continuous (V b d) :=
    (Spectral.fullWeight_contDiff hd).continuous.comp (continuous_const.mul continuous_id)
  exact (G23_gap_weight_identity (V b d) hV
    (fun r => (V_even b d r).symm) u m).symm

/-- Source admissibility implies ordinary action summability after scaling. -/
theorem summable_actions_transport {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ)
    (hE : Admissible (1 / L) (fun j => c j / L) E) : Summable E := by
  have hs := (Spectral.admissibleActionSet_mass_energy_summable hc L hL
    (fun m => E m / L) ((admissible_iff_scaled hc L hL E).1 hE)).1
  exact (hs.mul_left L).congr (fun m => mul_div_cancel₀ _ hL.ne')

/-- Every phase is square summable on the same literal admissible set. -/
theorem polar_mem_transport {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ)
    (hE : Admissible (1 / L) (fun j => c j / L) E) (θ : ℤ → Circle) :
    Memℓp (polar (E, θ)) 2 := by
  rw [← coords_circle]
  exact LLFPCond_aux_S2001_coords_mem E (circlePhases θ) hE.1
    (summable_actions_transport hc L hL E hE)

/-- Termwise transport to the original source classical remainder; the phase
is changed only by its exact Circle argument representative. -/
theorem G23_label_transport {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ)
    (hE : Admissible (1 / L) (fun j => c j / L) E) (θ : ℤ → Circle) (m : ℤ) :
    reflectedGapDifference (V (1 / L) (fun j => c j / L))
        (inverseActionAngle (E, θ)) m =
      classicalLabelRemainder Phi_actual
        (actionsOfAdmissible hc L hL (fun n => E n / L)
          ((admissible_iff_scaled hc L hL E).1 hE)) (circlePhases θ) m := by
  rw [← inverseActionAngle_eq_source E θ (polar_mem_transport hc L hL E hE θ),
    reflectedGapDifference_eq_unitLabel (G23_dividedBounds hc L hL)]
  exact unitLabelRemainder_eq_classicalLabelRemainder_actual hc L hL E
    ((admissible_iff_scaled hc L hL E).1 hE) (circlePhases θ) m

/-- The action-only remainder is the literal zero-phase label sum on the
admissible set; only its off-admissible extension is chosen to be zero. -/
def Rcl (b : ℝ) (d : ℕ → ℝ) (E : ℤ → ℝ) : ℝ := by
  classical
  exact if Admissible b d E then
    ∑' m : ℤ, reflectedGapDifference (V b d)
      (inverseActionAngle (E, fun _ => (1 : Circle))) m
  else 0

/-- Unit remainder, retaining exactly the literal definition of Rcl. -/
def Runit (b : ℝ) (d : ℕ → ℝ) : (ℤ → ℝ) → ℝ := Rcl b d

/-- Existing physical remainder, at zero real phase with its source extension. -/
def Rphysical {c : ℕ → ℝ} (hc : CoefficientBounds c) (L : ℝ) (hL : 0 < L) :
    (ℤ → ℝ) → ℝ :=
  classicalRemainderExt Phi_actual hc L hL (fun _ => 0)

/-- Equality with the transported expression is proved, not used as the
unit remainder's definition. It includes the entire off-admissible complement. -/
theorem Rcl_eq_physical {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ) :
    Rcl (1 / L) (fun j => c j / L) E = Rphysical hc L hL (fun m => E m / L) := by
  classical
  by_cases hE : Admissible (1 / L) (fun j => c j / L) E
  · have hs := (admissible_iff_scaled hc L hL E).1 hE
    have hzero : circlePhases (fun _ : ℤ => (1 : Circle)) = fun _ => 0 := by
      funext m
      simp only [circlePhases, Circle.coe_one, Complex.arg_one]
    simp only [Rcl, ite_eq_left hE, Rphysical, classicalRemainderExt, dite_eq_left hs,
      classicalRemainder]
    apply tsum_congr
    intro m
    simpa only [hzero] using G23_label_transport hc L hL E hE
      (fun _ => (1 : Circle)) m
  · have hs : (fun m => E m / L) ∉ Spectral.admissibleActionSet c L :=
      fun hs => hE ((admissible_iff_scaled hc L hL E).2 hs)
    simp only [Rcl, ite_eq_right hE, Rphysical, classicalRemainderExt, dite_eq_right hs]

/-- Measurability of the literal remainder follows from the proved full-carrier
identity and the source's measurable zero extension. -/
theorem measurable_Rcl_transport {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) :
    Measurable (Rcl (1 / L) (fun j => c j / L)) := by
  have heq : Rcl (1 / L) (fun j => c j / L) =
      fun E => S4024.classicalRemainderExt Phi_actual hc L hL
        (fun _ => 0) (fun m => E m / L) := by
    funext E
    rw [Rcl_eq_physical, Rphysical, NlsTwo.source_remainder_extensions_eq]
  rw [heq]
  exact (S4024.classicalRemainderExt_measurable Phi_actual
    llfp_extBirkhoffContract_of_actual hc L hL (fun _ => 0)).comp (by fun_prop)

/-- Nonnegativity, including the chosen zero extension. -/
theorem Rcl_nonneg_transport {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ) :
    0 ≤ Rcl (1 / L) (fun j => c j / L) E := by
  rw [Rcl_eq_physical]
  exact (LLFPS5006_conditional_ae Phi_actual llfp_extBirkhoffContract_of_actual
    hc L hL (fun _ => 0)).1 (fun m => E m / L)

/-- Absolute summability for every phase of every admissible action sequence. -/
theorem summable_abs_gap_transport {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ)
    (hE : Admissible (1 / L) (fun j => c j / L) E) (θ : ℤ → Circle) :
    Summable (fun m => |reflectedGapDifference (V (1 / L) (fun j => c j / L))
      (inverseActionAngle (E, θ)) m|) := by
  obtain ⟨C, hC, κ, hκ, h⟩ := LLFPS4014_conditional_carrier Phi_actual
    (actionsOfAdmissible hc L hL (fun m => E m / L)
      ((admissible_iff_scaled hc L hL E).1 hE))
    llfp_extBirkhoffContract_of_actual (circlePhases θ)
  exact h.2.1.congr (fun m => congrArg abs (G23_label_transport hc L hL E hE θ m).symm)

/-- Every phase has the same finite sum, by the source's phase independence. -/
theorem hasSum_gap_transport {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ)
    (hE : Admissible (1 / L) (fun j => c j / L) E) (θ : ℤ → Circle) :
    HasSum (reflectedGapDifference (V (1 / L) (fun j => c j / L))
      (inverseActionAngle (E, θ))) (Rcl (1 / L) (fun j => c j / L) E) := by
  have hs := (admissible_iff_scaled hc L hL E).1 hE
  have hR := Rcl_eq_physical hc L hL E
  simp only [Rphysical, classicalRemainderExt, dite_eq_left hs] at hR
  have hphase := NlsTwo.source_remainder_phase_independent
    (actionsOfAdmissible hc L hL (fun m => E m / L) hs) (circlePhases θ) (fun _ => 0)
  have hsum := (summable_abs_gap_transport hc L hL E hE θ).of_abs.hasSum
  convert hsum using 1
  rw [hR, ← hphase]
  exact (tsum_congr (fun m => G23_label_transport hc L hL E hE θ m)).symm

/-- Clause (iii) at the forced transport parameters, with no extra premise. -/
theorem G23_iii_transport {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) :
    Measurable (Rcl (1 / L) (fun j => c j / L)) ∧
      ∀ E, Admissible (1 / L) (fun j => c j / L) E →
        0 ≤ Rcl (1 / L) (fun j => c j / L) E ∧
          ∀ θ : ℤ → Circle,
            HasSum (reflectedGapDifference (V (1 / L) (fun j => c j / L))
              (inverseActionAngle (E, θ))) (Rcl (1 / L) (fun j => c j / L) E) :=
  ⟨measurable_Rcl_transport hc L hL, fun E hE =>
    ⟨Rcl_nonneg_transport hc L hL E, hasSum_gap_transport hc L hL E hE⟩⟩

/-- Every b>0 and bounded base d is covered: L=1/b and physical c=d/b. -/
theorem G23_iii {lo up : ℝ} (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) :
    Measurable (Rcl b d.val) ∧
      ∀ E, Admissible b d.val E → 0 ≤ Rcl b d.val E ∧
        ∀ θ : ℤ → Circle, HasSum (reflectedGapDifference (V b d.val)
          (inverseActionAngle (E, θ))) (Rcl b d.val E) := by
  have h := G23_iii_transport (G23_dividedBounds (NlsTwo.coefficientBounds d) b hb)
    (1 / b) (one_div_pos.mpr hb)
  have heq : (fun j => (d.val j / b) / (1 / b)) = d.val := by
    funext j
    field_simp
  simpa only [one_div_one_div, heq] using h

end LiebLiniger.FixedPeriod.Conditional.Nls004
