import NlsGge.Signed.ChargeInterpolationProofAux
import NlsGge.Signed.PeriodicGaussian
import NlsGge.Hierarchy.Positive.Densities
import NlsGge.Hierarchy.A01Spectral38
import NlsGge.Spectral.ActualTraceFormulaE02_38
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison

/-!
# IN-CHARGE-INTERPOLATION proof, part 1: scaling and unit-period spectral interpolation

Copies (read-only, sha recorded): `gradedComponent_unit_scaling`, `density_unit_scaling`,
`periodCharge_unit_scaling` from `wt/q2/NlsGge/Signed/PhysicalPeriodIdentities.lean`
(sha256 4c54e01214d11d551f9a8bc937d0b3b47a29c131e2da7f31e68a6b9852c9f9f4), and `charge_integrand_eq` from
`wt/q1/NlsGge/Signed/Retained/SpectralTrace.lean` (sha256 0052ee19...), in namespace `NlsGge.Signed.CIProof`.
-/
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff ComplexConjugate
noncomputable section
namespace NlsGge.Signed.CIProof
open NlsGge.Hierarchy.Positive
open NlsGge.InfiniteVolume.PositiveEnergy.Comparison
open NlsGge.SpectralFoundations

/-- Scaling of every component, including grade zero. -/
theorem gradedComponent_unit_scaling (L : ℝ) (u : ℝ → ℂ) (j m : ℕ) (y : ℝ) :
    gradedComponent j m (fun x => (L : ℂ) * u (L * x)) y =
      (L : ℂ) ^ (j + 1) * gradedComponent j m u (L * y) := by
  induction j generalizing m y with
  | zero =>
      by_cases hm : m = 1
      · subst m
        simp only [gradedComponent_zero_one, map_mul, Complex.conj_ofReal, Nat.zero_add, pow_one]
      · simp only [gradedComponent_zero_of_ne _ m hm, mul_zero]
  | succ j ih =>
      by_cases hm : m = 0
      · subst m
        simp only [gradedComponent_grade_zero, mul_zero]
      · rw [gradedComponent_succ j m (by omega), gradedComponent_succ j m (by omega)]
        have heq : (fun x => gradedComponent j m (fun x => (L : ℂ) * u (L * x)) x) =
            fun x => (L : ℂ) ^ (j + 1) * gradedComponent j m u (L * x) := funext (ih m)
        rw [heq, deriv_const_mul_field, deriv_comp_mul_left]
        simp only [ih, Complex.real_smul, map_mul, Complex.conj_ofReal, pow_succ]
        ring

/-- Pointwise density scaling, valid before integrating. -/
theorem density_unit_scaling (L : ℝ) (hL : 0 < L) (u : ℝ → ℂ) (j : ℕ) (y : ℝ) :
    density j (fun x => (L : ℂ) * u (L * x)) y =
      L ^ (2 * j + 2) * density j u (L * y) := by
  unfold density
  simp only [gradedComponent_unit_scaling, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hL, mul_pow, ← pow_mul]
  rw [← Finset.mul_sum]
  congr 1
  congr 1
  omega

/-- Exact charge factor for every hierarchy index; both integrands are integrable. -/
theorem periodCharge_unit_scaling (L : ℝ) (hL : 0 < L) (u : ℝ → ℂ)
    (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    IntervalIntegrable (density j u) volume 0 L ∧
    IntervalIntegrable (density j (fun y => (L : ℂ) * u (L * y))) volume 0 1 ∧
    periodCharge j 1 (fun y => (L : ℂ) * u (L * y)) =
      L ^ (2 * j + 1) * periodCharge j L u := by
  have hv : ContDiff ℝ ∞ (fun y => (L : ℂ) * u (L * y)) :=
    contDiff_const.mul (hu.comp (contDiff_const.mul contDiff_id))
  refine ⟨(density_continuous hu j).intervalIntegrable _ _,
    (density_continuous hv j).intervalIntegrable _ _, ?_⟩
  unfold periodCharge
  simp_rw [density_unit_scaling L hL u j]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (density j u) hL.ne']
  simp only [mul_zero, mul_one, smul_eq_mul]
  rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, pow_succ]
  field_simp


open NlsGge.HierarchyRiccati.Core in
theorem charge_integrand_eq (U : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    riccatiJetEvaluation U x (formalChargeIntegrand j) =
      (-1 : ℂ) ^ (j + 1) * (U x * NlsGge.Hierarchy.Positive.riccatiCoefficient U (2 * j + 1) x) := by
  simp [formalChargeIntegrand, NlsGge.Hierarchy.Positive.riccatiCoefficient, riccatiJetEvaluation,
    polynomialEvaluation, mul_assoc]
  left
  simp [riccatiJetFunction]

/-- Unit-period spectral trace of every charge of a smooth periodic field. -/
theorem unit_trace (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U 1) (j : ℕ) :
    Integrable (fun t : ℝ => (2 * t) ^ (2 * j) *
        actualGapHeightE02_38 (NlsGge.HierarchyRiccati.Core.smoothL2_38 U hU hper) t) ∧
    periodCharge j 1 U = (2 / Real.pi) * ∫ t : ℝ, (2 * t) ^ (2 * j) *
        actualGapHeightE02_38 (NlsGge.HierarchyRiccati.Core.smoothL2_38 U hU hper) t := by
  set u := NlsGge.HierarchyRiccati.Core.smoothL2_38 U hU hper with hu
  obtain ⟨hint, hq⟩ := actualTraceFormula_E02_38 u
    (NlsGge.HierarchyRiccati.Core.smoothL2_38_sobolev U hU hper) U hU hper
    (NlsGge.HierarchyRiccati.Core.smoothL2_38_cover_ae U hU hper) j
  have hP := NlsGge.Hierarchy.Positive.periodCharge_eq_riccati (j := j) (L := 1) (u := U)
    one_pos hU hper
  refine ⟨hint, ?_⟩
  rw [← hq]
  have : (∫ x in (0 : ℝ)..1, NlsGge.HierarchyRiccati.Core.riccatiJetEvaluation U x
      (NlsGge.HierarchyRiccati.Core.formalChargeIntegrand j)) =
      (-1 : ℂ) ^ (j + 1) * ∫ x in (0 : ℝ)..1,
        U x * NlsGge.Hierarchy.Positive.riccatiCoefficient U (2 * j + 1) x := by
    simp_rw [charge_integrand_eq]
    rw [intervalIntegral.integral_const_mul]
  rw [this, ← hP, Complex.ofReal_re]

/-- Hölder interpolation of the unit-period charges via the positive spectral measure. -/
theorem unit_interp (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U 1) (j k : ℕ)
    (hjk : j < k) :
    periodCharge j 1 U ≤ (periodCharge 0 1 U) ^ (1 - (j : ℝ) / k) *
      (periodCharge k 1 U) ^ ((j : ℝ) / k) := by
  set v : ℝ → ℝ := fun t => actualGapHeightE02_38
    (NlsGge.HierarchyRiccati.Core.smoothL2_38 U hU hper) t with hv
  have hI : ∀ n : ℕ, Integrable (fun t : ℝ => (2 * t) ^ (2 * n) * v t) :=
    fun n => (unit_trace U hU hper n).1
  have hvm : AEMeasurable v volume := by
    have := (hI 0).1.aemeasurable
    simpa using this
  have hh := NlsGge.Signed.CIProof.weighted_moment_interp v
    (fun t => actualGapHeightE02_38_nonneg _ _) hvm hI j k hjk
  have h0 : (∫ t, v t) = ∫ t, (2 * t) ^ (2 * 0) * v t := by simp
  set c : ℝ := 2 / Real.pi with hc
  have hc0 : 0 < c := by positivity
  have hQ : ∀ n : ℕ, periodCharge n 1 U = c * ∫ t, (2 * t) ^ (2 * n) * v t :=
    fun n => (unit_trace U hU hper n).2
  have hIn : ∀ n : ℕ, 0 ≤ ∫ t, (2 * t) ^ (2 * n) * v t := fun n =>
    integral_nonneg fun t => mul_nonneg ((even_two_mul n).pow_nonneg _)
      (actualGapHeightE02_38_nonneg _ _)
  have ha : 0 ≤ 1 - (j : ℝ) / k := by
    have : (j : ℝ) / k ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < k by omega))]; exact_mod_cast hjk.le
    linarith
  have hb : 0 ≤ (j : ℝ) / k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hQ j, hQ 0, hQ k, Real.mul_rpow hc0.le (hIn 0), Real.mul_rpow hc0.le (hIn k)]
  rw [h0] at hh
  have hab : (1 - (j : ℝ) / k) + (j : ℝ) / k = 1 := by ring
  have hcc : c = c ^ (1 - (j : ℝ) / k) * c ^ ((j : ℝ) / k) := by
    rw [← Real.rpow_add hc0, hab, Real.rpow_one]
  calc c * ∫ t, (2 * t) ^ (2 * j) * v t
      ≤ c * ((∫ t, (2 * t) ^ (2 * 0) * v t) ^ (1 - (j : ℝ) / k) *
          (∫ t, (2 * t) ^ (2 * k) * v t) ^ ((j : ℝ) / k)) :=
        mul_le_mul_of_nonneg_left hh hc0.le
    _ = _ := by
        nth_rewrite 1 [hcc]; ring

end NlsGge.Signed.CIProof
