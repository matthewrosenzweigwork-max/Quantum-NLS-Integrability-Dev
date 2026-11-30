import NlsGge.InfiniteVolume.Hierarchy.UniquenessLowOrder
import NlsGge.InfiniteVolume.Hierarchy.UniquenessComparison
import NlsGge.InfiniteVolume.Hierarchy.UniquenessExponent

/-!
# HI-01 helpers (hard-chain, round 55): measurability of `E_L`, integrability of `X_L` and `λ_L`


`J`; finite partial sums are continuous before monotone convergence") — Terra r50 item.

* `pd`, `iteratedDeriv_slice`, `continuous_slice_jet`: for jointly smooth `F(t,x)`, the spatial jets
  `(t,x) ↦ ∂_x^m F(t,x)` are the iterated partial derivatives `pd^[m] F`, hence jointly continuous.
* `continuous_slice_density`, `measurable_slice_positiveEnergy`: `(t,x) ↦ ρ_{2k}(F(t,·))(x)` is continuous
  (certified IN-POSITIVE-DENSITIES clause (1)); `(t,x) ↦ e^H(F(t,·))(x)` is measurable.
* `measurable_slice_energy`: `t ↦ ∫⁻_I e^H(F(t,·))` is measurable (Tonelli, `Measurable.lintegral_prod_right'`).
* `integrableOn_toReal_of_lintegral_le`, `integral_toReal_le`: a measurable `E` with `∫⁻_J E ≤ B` has
  integrable real part with `∫_J E.toReal ≤ B`; `X_L = 1 + L + E.toReal` (`integrableOn_X`, `integral_X_le`).
* `lambda_le_affine`, `integrableOn_lambda`: the Grönwall coefficient `λ_L` is measurable and bounded by an
  affine function of `X_L`, hence integrable on `J`.
* `sobolevBaseline_eq_sqrt` (item 3): `sobolevBaseline j f = √(Σ_{a ≤ j} ∫ |f^{(a)}|²)` (`rfl`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

open NlsGge.InfiniteVolume.Hierarchy

/-! ## spatial jets of a jointly smooth function -/

/-- partial derivative in the second variable -/
def pd (F : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := fun p => fderiv ℝ F p (0, 1)

theorem contDiff_pd {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pd F) :=
  (hF.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by exact_mod_cast le_top)).clm_apply contDiff_const

theorem hasDerivAt_slice {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (t x : ℝ) :
    HasDerivAt (fun y => F (t, y)) (pd F (t, x)) x := by
  have hc : HasDerivAt (fun y : ℝ => (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact ((hF.differentiable (by exact_mod_cast WithTop.coe_ne_zero.mpr (by simp))) (t, x)).hasFDerivAt.comp_hasDerivAt x hc

theorem iteratedDeriv_slice (m : ℕ) : ∀ (F : ℝ × ℝ → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F →
    ∀ t, iteratedDeriv m (fun y => F (t, y)) = fun y => (pd^[m] F) (t, y) := by
  induction m with
  | zero => intro F _ t; simp
  | succ m ih =>
    intro F hF t
    rw [iteratedDeriv_succ']
    have hd : deriv (fun y => F (t, y)) = fun y => pd F (t, y) :=
      funext fun x => (hasDerivAt_slice hF t x).deriv
    rw [hd, ih (pd F) (contDiff_pd hF) t, Function.iterate_succ_apply]

theorem contDiff_iterate_pd {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (m : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pd^[m] F) := by
  induction m with
  | zero => simpa using hF
  | succ m ih => rw [Function.iterate_succ_apply']; exact contDiff_pd ih

theorem continuous_slice_jet {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (m : ℕ) :
    Continuous (fun p : ℝ × ℝ => iteratedDeriv m (fun y => F (p.1, y)) p.2) := by
  have : (fun p : ℝ × ℝ => iteratedDeriv m (fun y => F (p.1, y)) p.2) = pd^[m] F := by
    funext p; rw [iteratedDeriv_slice m F hF p.1]
  rw [this]; exact (contDiff_iterate_pd hF m).continuous

theorem contDiff_slice {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (t : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => F (t, y)) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

/-! ## densities and the positive energy -/

theorem continuous_slice_density {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (k : ℕ) :
    Continuous (fun p : ℝ × ℝ => NlsGge.Hierarchy.Positive.density k (fun y => F (p.1, y)) p.2) := by
  obtain ⟨R, -, hR⟩ := NlsGge.Hierarchy.Positive.positive_density_charge_identity.1 k
  have heq : (fun p : ℝ × ℝ => NlsGge.Hierarchy.Positive.density k (fun y => F (p.1, y)) p.2) =
      fun p => MvPolynomial.eval (fun v : Fin (k + 1) × Bool =>
        if v.2 then (iteratedDeriv v.1 (fun y => F (p.1, y)) p.2).im
        else (iteratedDeriv v.1 (fun y => F (p.1, y)) p.2).re) R :=
    funext fun p => hR _ (contDiff_slice hF p.1) p.2
  rw [heq]
  refine (MvPolynomial.continuous_eval R).comp (continuous_pi fun v => ?_)
  split_ifs
  · exact Complex.continuous_im.comp (continuous_slice_jet hF v.1)
  · exact Complex.continuous_re.comp (continuous_slice_jet hF v.1)

theorem measurable_slice_positiveEnergy {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (c : ℕ → NNReal) (aH r : ℝ) :
    Measurable (fun p : ℝ × ℝ => positiveEnergy c aH r (fun y => F (p.1, y)) p.2) := by
  have heq : (fun p : ℝ × ℝ => positiveEnergy c aH r (fun y => F (p.1, y)) p.2) = fun p => ∑' k : ℕ,
      ENNReal.ofReal (energyCoeff c aH r k * NlsGge.Hierarchy.Positive.density k (fun y => F (p.1, y)) p.2) :=
    funext fun p => positiveEnergy_eq c aH r _ p.2
  rw [heq]
  exact Measurable.ennreal_tsum fun k => ENNReal.measurable_ofReal.comp
    (measurable_const.mul (continuous_slice_density hF k).measurable)

/-- `t ↦ ∫⁻_I e^H(F(t,·))` is measurable -/
theorem measurable_slice_energy {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (c : ℕ → NNReal) (aH r : ℝ) (I : Set ℝ) :
    Measurable (fun t => ∫⁻ x in I, positiveEnergy c aH r (fun y => F (t, y)) x) :=
  (measurable_slice_positiveEnergy hF c aH r).lintegral_prod_right'

/-! ## integrability of `E.toReal`, `X`, `λ` -/

theorem integrableOn_toReal_of_lintegral_le {E : ℝ → ENNReal} (hE : Measurable E) {J : Set ℝ} {B : ℝ}
    (hB : ∫⁻ t in J, E t ≤ ENNReal.ofReal B) : IntegrableOn (fun t => (E t).toReal) J :=
  integrable_toReal_of_lintegral_ne_top hE.aemeasurable (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB)

theorem integral_toReal_le {E : ℝ → ENNReal} (hE : Measurable E) {J : Set ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∫⁻ t in J, E t ≤ ENNReal.ofReal B) : ∫ t in J, (E t).toReal ≤ B := by
  have hfin : ∀ᵐ t ∂(volume.restrict J), E t < ⊤ :=
    ae_lt_top hE (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB)
  rw [integral_toReal hE.aemeasurable hfin]
  exact ENNReal.toReal_le_of_le_ofReal hB0 hB

/-- `X_L = 1 + L + E_L` -/
theorem integrableOn_X {E : ℝ → ENNReal} (hE : Measurable E) {a b B L : ℝ}
    (hB : ∫⁻ t in Icc a b, E t ≤ ENNReal.ofReal B) :
    IntegrableOn (fun t => 1 + L + (E t).toReal) (Icc a b) :=
  (integrableOn_const measure_Icc_lt_top.ne).add (integrableOn_toReal_of_lintegral_le hE hB)

theorem integral_X_le {E : ℝ → ENNReal} (hE : Measurable E) {a b B L : ℝ} (hab : a ≤ b) (hB0 : 0 ≤ B)
    (hB : ∫⁻ t in Icc a b, E t ≤ ENNReal.ofReal B) :
    ∫ t in Icc a b, (1 + L + (E t).toReal) ≤ (1 + L) * (b - a) + B := by
  have hc : IntegrableOn (fun _ : ℝ => 1 + L) (Icc a b) := integrableOn_const measure_Icc_lt_top.ne
  rw [integral_add hc (integrableOn_toReal_of_lintegral_le hE hB),
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]
  have := integral_toReal_le hE hB0 hB
  linarith

/-- the Grönwall coefficient is bounded by an affine function of `X ≥ 1` -/
theorem lambda_le_affine (d : ℕ) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ (CL S H κ Linv X : ℝ), 0 ≤ CL → 0 < S → 0 ≤ H → 0 ≤ Linv → 1 ≤ X →
      CL * (1 + Real.sqrt X / S * ((1 + Real.log X) ^ (2 * d) + H ^ (2 * d)) +
        Linv * Real.exp (-(1 - κ) * H)) ≤
      CL * (1 + Linv * Real.exp (-(1 - κ) * H)) + CL * ((Cη + H ^ (2 * d)) / S) * X := by
  obtain ⟨Cη, hCη0, hCη⟩ := one_add_log_pow_le d (η := 1 / 2) (by norm_num)
  refine ⟨Cη, hCη0, fun CL S H κ Linv X hCL hS hH hL hX => ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hsq : Real.sqrt X ≤ X := by
    rw [Real.sqrt_le_left hX0]; nlinarith
  have hsq0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  have hlog := hCη X hX
  have hA : Real.sqrt X * (1 + Real.log X) ^ (2 * d) ≤ Cη * X := by
    calc Real.sqrt X * (1 + Real.log X) ^ (2 * d) ≤ Real.sqrt X * (Cη * X ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog hsq0
      _ = Cη * X := by
          rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add (by linarith)]; norm_num
  have hB : Real.sqrt X * H ^ (2 * d) ≤ X * H ^ (2 * d) :=
    mul_le_mul_of_nonneg_right hsq (pow_nonneg hH _)
  have e : Real.sqrt X / S * ((1 + Real.log X) ^ (2 * d) + H ^ (2 * d)) =
      (Real.sqrt X * (1 + Real.log X) ^ (2 * d) + Real.sqrt X * H ^ (2 * d)) / S := by ring
  rw [e]
  have h1 : (Real.sqrt X * (1 + Real.log X) ^ (2 * d) + Real.sqrt X * H ^ (2 * d)) / S ≤
      (Cη + H ^ (2 * d)) / S * X := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hCL]

/-- `λ_L(t)` built from a measurable `X ≥ 1` with `X` integrable is integrable on `J` -/
theorem integrableOn_lambda {X : ℝ → ℝ} (hXm : Measurable X) {J : Set ℝ} (hJ : volume J ≠ ⊤)
    (hX1 : ∀ t, 1 ≤ X t) (hXi : IntegrableOn X J) (d : ℕ) {CL S H κ Linv : ℝ} (hCL : 0 ≤ CL) (hS : 0 < S)
    (hH : 0 ≤ H) (hL : 0 ≤ Linv) :
    IntegrableOn (fun t => CL * (1 + Real.sqrt (X t) / S * ((1 + Real.log (X t)) ^ (2 * d) + H ^ (2 * d)) +
      Linv * Real.exp (-(1 - κ) * H))) J := by
  obtain ⟨Cη, -, hle⟩ := lambda_le_affine d
  have hmeas : Measurable (fun t => CL * (1 + Real.sqrt (X t) / S *
      ((1 + Real.log (X t)) ^ (2 * d) + H ^ (2 * d)) + Linv * Real.exp (-(1 - κ) * H))) := by
    fun_prop
  have hg : IntegrableOn (fun t => CL * (1 + Linv * Real.exp (-(1 - κ) * H)) +
      CL * ((Cη + H ^ (2 * d)) / S) * X t) J :=
    (integrableOn_const hJ).add (hXi.const_mul (CL * ((Cη + H ^ (2 * d)) / S)))
  refine Integrable.mono' hg hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have hX := hX1 t
  have hl0 : 0 ≤ 1 + Real.log (X t) := by linarith [Real.log_nonneg hX]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hle CL S H κ Linv (X t) hCL hS hH hL hX

/-! ## item 3: `sobolevBaseline` vs the HI-14 Sobolev square -/

theorem sobolevBaseline_eq_sqrt (j : ℕ) (f : ℝ → ℂ) :
    sobolevBaseline j f = Real.sqrt (∑ a ∈ Finset.range (j + 1), ∫ x : ℝ, ‖iteratedDeriv a f x‖ ^ 2) := rfl

theorem sobolevBaseline_sq (j : ℕ) (f : ℝ → ℂ) :
    sobolevBaseline j f ^ 2 = ∑ a ∈ Finset.range (j + 1), ∫ x : ℝ, ‖iteratedDeriv a f x‖ ^ 2 := by
  rw [sobolevBaseline_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun a _ => integral_nonneg fun x => by positivity)]

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
