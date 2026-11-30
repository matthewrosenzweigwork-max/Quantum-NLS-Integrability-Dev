import NlsGge.Signed.Retained.PeriodicNlsFlowCharges
import NlsGge.Signed.PhysicalPeriodIdentities
import NlsGge.Signed.PhysicalPeriodClassical

/-! Exact positive-period transport of the actual smooth NLS38 flow.
The period-dependent frequencies act on physical actions, with no mode cutoff. -/
set_option autoImplicit false
open MeasureTheory
open NlsGge.Pilot NlsGge.Birkhoff NlsGge.NLS38
noncomputable section
namespace NlsGge.Signed.Periodic.NlsFlow

theorem unitize_eq_periodUnitize (L : ℝ) (u : SmoothPeriodic L) :
    unitize L u = periodUnitize L u := rfl

theorem unitL2_eq_unitClass (L : ℝ) (u : SmoothPeriodic L) :
    unitL2 L u = unitClass (periodUnitize L u) := rfl

/-- The physical flow is conjugated by the literal field scaling and time t/L². -/
def physicalFlow (L : ℝ) (hL : 0 < L) (t : ℝ) (u : SmoothPeriodic L) : SmoothPeriodic L :=
  periodPhysicalize L hL (smoothFlow (t / L ^ 2) (periodUnitize L u))

theorem periodUnitize_physicalFlow (L : ℝ) (hL : 0 < L) (t : ℝ) (u : SmoothPeriodic L) :
    periodUnitize L (physicalFlow L hL t u) =
      smoothFlow (t / L ^ 2) (periodUnitize L u) :=
  periodUnitize_physicalize L hL _

theorem physicalFlow_zero (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    physicalFlow L hL 0 u = u := by
  simp only [physicalFlow, zero_div, smoothFlow_zero, periodPhysicalize_unitize]

theorem physicalFlow_add (L : ℝ) (hL : 0 < L) (s t : ℝ) (u : SmoothPeriodic L) :
    physicalFlow L hL (s + t) u = physicalFlow L hL s (physicalFlow L hL t u) := by
  simp only [physicalFlow, periodUnitize_physicalize, add_div, smoothFlow_add]

theorem unitL2_physicalFlow (L : ℝ) (hL : 0 < L) (t : ℝ) (u : SmoothPeriodic L) :
    unitL2 L (physicalFlow L hL t u) = nlsFlowL2 (t / L ^ 2) (unitL2 L u) := by
  rw [unitL2_eq_unitClass, periodUnitize_physicalFlow, unitClass_smoothFlow,
    unitL2_eq_unitClass]

/-- Actual series representative, rather than a postulated PDE solution. -/
theorem physicalFlow_eq_serU (L : ℝ) (hL : 0 < L) (t : ℝ) (u : SmoothPeriodic L) :
    (physicalFlow L hL t u).val.toFun = fun x => (L : ℂ)⁻¹ *
      serU (nlsFlowSeq (t / L ^ 2) (physicalFourier (unitL2 L u))) (x / L) := by
  funext x
  change (L : ℂ)⁻¹ * (smoothFlow (t / L ^ 2) (periodUnitize L u)).val.toFun (x / L) = _
  rw [smoothFlow_eq_serU]
  rfl

/-- The exact classical regularity and PDE clauses at physical period L. -/
theorem physicalFlow_classical (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    (Continuous (fun p : ℝ × ℝ => (physicalFlow L hL p.1 u).val.toFun p.2) ∧
    Continuous (fun p : ℝ × ℝ => deriv (physicalFlow L hL p.1 u).val.toFun p.2) ∧
    Continuous (fun p : ℝ × ℝ => iteratedDeriv 2 (physicalFlow L hL p.1 u).val.toFun p.2) ∧
    Continuous (fun p : ℝ × ℝ => -Complex.I *
      (-iteratedDeriv 2 (physicalFlow L hL p.1 u).val.toFun p.2 +
        2 * ((‖(physicalFlow L hL p.1 u).val.toFun p.2‖ ^ 2 : ℝ) : ℂ) *
          (physicalFlow L hL p.1 u).val.toFun p.2))) ∧
    (∀ t x : ℝ, HasDerivAt (fun s => (physicalFlow L hL s u).val.toFun x)
      (-Complex.I * (-iteratedDeriv 2 (physicalFlow L hL t u).val.toFun x +
        2 * ((‖(physicalFlow L hL t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) *
          (physicalFlow L hL t u).val.toFun x)) t) := by
  have hu3 := (mem_seqSobolev38_iff _ _).2 (unitClass_sobolev (periodUnitize L u) 3)
  obtain ⟨Vx, Vxx, Vt, hc, hcx, hcxx, hct, hx, hxx, ht, hpde, _⟩ :=
    classical_solution_physical_period L hL (physicalFourier (unitL2 L u)) hu3
  have hdx (t : ℝ) : deriv (physicalFlow L hL t u).val.toFun = Vx t := by
    rw [physicalFlow_eq_serU]
    funext x
    exact (hx t x).deriv
  have hdxx (t : ℝ) : iteratedDeriv 2 (physicalFlow L hL t u).val.toFun = Vxx t := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hdx]
    funext x
    exact (hxx t x).deriv
  have htime (t x : ℝ) : Vt t x = -Complex.I *
      (-iteratedDeriv 2 (physicalFlow L hL t u).val.toFun x +
        2 * ((‖(physicalFlow L hL t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) *
          (physicalFlow L hL t u).val.toFun x) := by
    rw [hdxx, physicalFlow_eq_serU, ← hpde]
    simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact hc.congr (fun p => (congrFun (physicalFlow_eq_serU L hL p.1 u) p.2).symm)
    · exact hcx.congr (fun p => (congrFun (hdx p.1) p.2).symm)
    · exact hcxx.congr (fun p => (congrFun (hdxx p.1) p.2).symm)
    · exact hct.congr (fun p => htime p.1 p.2)
  · intro t x
    simpa only [physicalFlow_eq_serU] using (ht t x).congr_deriv (htime t x)

/-- Norm equivalence uses constants depending on L; no uniformity is asserted. -/
theorem physical_weight_to_unit (L : ℝ) (hL : 0 < L) (m : ℕ) (n : ℤ) :
    physicalSobolevWeight 1 m n ≤ (1 + L ^ 2) ^ m * physicalSobolevWeight L m n := by
  have he : physicalFrequency 1 n = L * physicalFrequency L n := by
    unfold physicalFrequency
    field_simp
  unfold physicalSobolevWeight
  rw [he, mul_pow]
  conv_rhs => rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith only [sq_nonneg L, sq_nonneg (physicalFrequency L n)]

theorem unit_weight_to_physical (L : ℝ) (_hL : 0 < L) (m : ℕ) (n : ℤ) :
    physicalSobolevWeight L m n ≤ (1 + L⁻¹ ^ 2) ^ m * physicalSobolevWeight 1 m n := by
  have he : physicalFrequency L n = L⁻¹ * physicalFrequency 1 n := by
    unfold physicalFrequency
    rw [div_one]
    ring
  unfold physicalSobolevWeight
  rw [he, mul_pow]
  conv_rhs => rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith only [sq_nonneg L⁻¹, sq_nonneg (physicalFrequency 1 n)]

/-- Physical orthonormal coefficients gain sqrt L on passing to the unit field. -/
def toPhysicalUnitSobolev (L : ℝ) (hL : 0 < L) (m : ℕ) :
    PeriodicSobolev L m →L[ℝ] PeriodicSobolev 1 m :=
  (Real.sqrt L) • weightedRealComparisonContinuous (physicalSobolevWeight L m)
    (physicalSobolevWeight 1 m) ((1 + L ^ 2) ^ m) (by positivity)
      (physical_weight_to_unit L hL m)

def fromPhysicalUnitSobolev (L : ℝ) (hL : 0 < L) (m : ℕ) :
    PeriodicSobolev 1 m →L[ℝ] PeriodicSobolev L m :=
  (Real.sqrt L)⁻¹ • weightedRealComparisonContinuous (physicalSobolevWeight 1 m)
    (physicalSobolevWeight L m) ((1 + L⁻¹ ^ 2) ^ m) (by positivity)
      (unit_weight_to_physical L hL m)

theorem toPhysicalUnitSobolev_embedding (L : ℝ) (hL : 0 < L) (m : ℕ) (u : SmoothPeriodic L) :
    toPhysicalUnitSobolev L hL m (physicalSobolevEmbedding L hL m u) =
      physicalSobolevEmbedding 1 one_pos m (periodUnitize L u) := by
  apply Subtype.ext
  funext n
  change (Real.sqrt L : ℂ) * smoothFourierCoefficients L u n =
    smoothFourierCoefficients 1 (periodUnitize L u) n
  exact (smoothFourierCoefficients_periodUnitize L hL u n).symm

theorem fromPhysicalUnitSobolev_embedding (L : ℝ) (hL : 0 < L) (m : ℕ) (v : SmoothPeriodic 1) :
    fromPhysicalUnitSobolev L hL m (physicalSobolevEmbedding 1 one_pos m v) =
      physicalSobolevEmbedding L hL m (periodPhysicalize L hL v) := by
  have he := smoothFourierCoefficients_periodUnitize L hL (periodPhysicalize L hL v)
  rw [periodUnitize_physicalize] at he
  apply Subtype.ext
  funext n
  change (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * smoothFourierCoefficients 1 v n = _
  have hs : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
  rw [he n, Complex.ofReal_inv, inv_mul_cancel_left₀ hs]
  rfl

def physicalSobolevFlow (L : ℝ) (hL : 0 < L) (m : ℕ) (hm : 1 ≤ m) (t : ℝ)
    (v : PeriodicSobolev L m) : PeriodicSobolev L m :=
  fromPhysicalUnitSobolev L hL m
    (unitSobolevFlow m hm (t / L ^ 2) (toPhysicalUnitSobolev L hL m v))

theorem physical_sobolev_clause (L : ℝ) (hL : 0 < L) (m : ℕ) (hm : 1 ≤ m) :
    ∃ F : ℝ → PeriodicSobolev L m → PeriodicSobolev L m,
      (∀ t, Continuous (F t)) ∧
      (∀ t u, F t (physicalSobolevEmbedding L hL m u) =
        physicalSobolevEmbedding L hL m (physicalFlow L hL t u)) := by
  refine ⟨physicalSobolevFlow L hL m hm, ?_, ?_⟩
  · intro t
    exact (fromPhysicalUnitSobolev L hL m).continuous.comp
      ((continuous_unitSobolevFlow m hm (t / L ^ 2)).comp
        (toPhysicalUnitSobolev L hL m).continuous)
  · intro t u
    unfold physicalSobolevFlow physicalFlow
    rw [toPhysicalUnitSobolev_embedding, unitSobolevFlow_embedding,
      fromPhysicalUnitSobolev_embedding]

/-- The unit action is L times the physical action, at every integer mode. -/
theorem unit_action_eq_physical (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (n : ℤ) :
    ‖phiL 1 (periodUnitize L u) n‖ ^ 2 = L * ‖phiL L u n‖ ^ 2 := by
  rw [phiL_one]
  unfold phiL
  rw [unitL2_eq_unitClass, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg L), mul_pow, inv_pow, Real.sq_sqrt hL.le]
  field_simp

/-- The physical frequencies evaluate the SAME unit frequency on actions L I. -/
def physicalOmega (L : ℝ) (n : ℤ) (I : ℤ → ℝ) : ℝ :=
  NlsGge.ThirdConsultation.PDE.actualOmega n (fun k => L * I k) / L ^ 2

theorem physical_phase_rotation (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (hu : NlsGge.ThirdConsultation.finiteGap (unitL2 L u)) (t : ℝ) (n : ℤ) :
    phiL L (physicalFlow L hL t u) n = Complex.exp (-Complex.I *
      ((t * physicalOmega L n (fun k => ‖phiL L u k‖ ^ 2) : ℝ) : ℂ)) * phiL L u n := by
  have hper : unitL2 1 (periodUnitize L u) = unitL2 L u := by
    rw [unitL2_one, unitL2_eq_unitClass]
  have hr := unit_phase_rotation (periodUnitize L u) (hper.symm ▸ hu) (t / L ^ 2) n
  have he : (fun k => ‖phiL 1 (periodUnitize L u) k‖ ^ 2) =
      fun k => L * ‖phiL L u k‖ ^ 2 := funext (unit_action_eq_physical L hL u)
  rw [he] at hr
  have hcoord : phiL L (physicalFlow L hL t u) n = (Real.sqrt L : ℂ)⁻¹ *
      phiL 1 (smoothFlow (t / L ^ 2) (periodUnitize L u)) n := by
    rw [phiL_one, unitClass_smoothFlow]
    unfold phiL
    rw [unitL2_physicalFlow]
    rfl
  rw [hcoord, hr]
  unfold physicalOmega
  rw [show t / L ^ 2 * NlsGge.ThirdConsultation.PDE.actualOmega n
      (fun k => L * ‖phiL L u k‖ ^ 2) =
    t * (NlsGge.ThirdConsultation.PDE.actualOmega n (fun k => L * ‖phiL L u k‖ ^ 2) / L ^ 2) by ring]
  rw [phiL_one]
  change _ = _ * ((Real.sqrt L : ℂ)⁻¹ *
    NlsGge.GKDefinitionDesign.physicalBirkhoff (unitClass (periodUnitize L u)) n)
  ring

theorem physical_action_conservation (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (hu : NlsGge.ThirdConsultation.finiteGap (unitL2 L u)) (t : ℝ) (n : ℤ) :
    ‖phiL L (physicalFlow L hL t u) n‖ ^ 2 = ‖phiL L u n‖ ^ 2 := by
  rw [physical_phase_rotation L hL u hu t n, norm_mul]
  have he : ‖Complex.exp (-Complex.I *
      ((t * physicalOmega L n (fun k => ‖phiL L u k‖ ^ 2) : ℝ) : ℂ))‖ = 1 := by
    simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self,
      neg_zero, Real.exp_zero]
  rw [he, one_mul]

theorem measurable_physicalOmega (L : ℝ) (n : ℤ) : Measurable (physicalOmega L n) :=
  ((NlsGge.ThirdConsultation.PDE.measurable_actualOmega n).comp
    (measurable_pi_iff.mpr fun k => measurable_const.mul (measurable_pi_apply k))).div_const _

theorem physical_rotation_volume (L : ℝ) (Λ : Finset ℤ) (t : ℝ) :
    MeasurePreserving (finiteRotation (physicalOmega L) Λ t)
      (volume : Measure (Λ → ℂ)) volume := by
  have he : finiteRotation (physicalOmega L) Λ t = twist (kappaΛ38 (physicalOmega L) Λ t) := by
    funext z i
    unfold finiteRotation twist kappaΛ38
    congr 2
    push_cast
    ring
  rw [he]
  exact measurePreserving_twist _
    (measurable_kappaΛ38 _ (measurable_physicalOmega L) Λ t) (kappaΛ38_rotate _ Λ t)

theorem physical_all_charge_conservation (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (hu : NlsGge.ThirdConsultation.finiteGap (unitL2 L u)) (t : ℝ) (j : ℕ) :
    NlsGge.Hierarchy.Positive.periodCharge j L (physicalFlow L hL t u).val.toFun =
      NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun := by
  have hper : unitL2 1 (periodUnitize L u) = unitL2 L u := by
    rw [unitL2_one, unitL2_eq_unitClass]
  have hc := unit_all_charge_conservation (periodUnitize L u) (hper.symm ▸ hu) (t / L ^ 2) j
  rw [← periodUnitize_physicalFlow L hL t u, periodCharge_periodUnitize L hL,
    periodCharge_periodUnitize L hL] at hc
  exact mul_left_cancel₀ (pow_ne_zero _ hL.ne') hc

end NlsGge.Signed.Periodic.NlsFlow
