import NlsGge.Probability.NoncenteredCameronMartin

/-!
# L² differentiability of Cameron--Martin translation densities

This is an analytic input for H-C¹ Banach cutoffs. The variance is one in
the SAME canonical CM norm, and the density is the forward-translation

-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal RealInnerProductSpace

namespace NlsGge.Probability.RamerJacobiCutoffDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (γ : Measure E) [IsGaussian γ]
  (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)

/-- The genuine variance-one Cameron--Martin forward-translation density. -/
def translationDensity (h : CameronMartinSpace γ) (x : E) : ℝ :=
  Real.exp (cameronMartinScore γ h x - cameronMartinNormSq γ h / 2)

/-- It is packaged in L² only after the exact exponential moments are known. -/
def densityL2 (h : CameronMartinSpace γ) : Lp ℝ 2 γ :=
  (cameronMartin_expScore_moments γ hcenter h).2.2.1.toLp (translationDensity γ h)

theorem densityL2_ae (h : CameronMartinSpace γ) :
    (densityL2 γ hcenter h : E → ℝ) =ᵐ[γ] translationDensity γ h :=
  (cameronMartin_expScore_moments γ hcenter h).2.2.1.coeFn_toLp

include hcenter in
/-- Square-integrable factors give integrability before the tilted moment
identity is used. -/
theorem integrable_score_mul_density (h : CameronMartinSpace γ) :
    Integrable (fun x => cameronMartinScore γ h x * translationDensity γ h x) γ :=
  (cameronMartinScore_memLp γ h).integrable_mul
    (cameronMartin_expScore_moments γ hcenter h).2.2.1

include hcenter in
/-- The first moment under the SAME exponential tilt follows from the
proved Gaussian MGF and its actual derivative, not from a supplied tilt law. -/
theorem integral_score_mul_density (h : CameronMartinSpace γ) :
    (∫ x, cameronMartinScore γ h x * translationDensity γ h x ∂γ) =
      cameronMartinNormSq γ h := by
  have hset : integrableExpSet (cameronMartinScore γ h) γ = Set.univ :=
    Set.eq_univ_of_forall (fun t => cameronMartinScore_integrable_exp_mul γ hcenter h t)
  have hinterior : (1 : ℝ) ∈ interior (integrableExpSet (cameronMartinScore γ h) γ) := by
    rw [hset, interior_univ]
    trivial
  have hmgf : mgf (cameronMartinScore γ h) γ =
      fun t => Real.exp (cameronMartinNormSq γ h * t ^ 2 / 2) :=
    funext (cameronMartinScore_integral_exp_mul γ hcenter h)
  have hderiv : HasDerivAt (mgf (cameronMartinScore γ h) γ)
      (cameronMartinNormSq γ h * Real.exp (cameronMartinNormSq γ h / 2)) 1 := by
    rw [hmgf]
    have hh := (((hasDerivAt_id (1 : ℝ)).pow 2).const_mul (cameronMartinNormSq γ h)).div_const 2
    convert hh.exp using 1 <;> norm_num
    ring
  have hm := (hasDerivAt_mgf hinterior).unique hderiv
  simp only [one_mul] at hm
  simp_rw [translationDensity, Real.exp_sub, ← mul_div_assoc]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, hm]
  simp only [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]

/-- A constant-one L² vector, with its integrability proved by finiteness
of the Gaussian probability measure. -/
def oneL2 : Lp ℝ 2 γ := (memLp_const (1 : ℝ)).toLp (fun _ : E => (1 : ℝ))

omit [BorelSpace E] in
theorem oneL2_ae : (oneL2 γ : E → ℝ) =ᵐ[γ] fun _ => (1 : ℝ) :=
  MemLp.coeFn_toLp _

theorem densityL2_zero : densityL2 γ hcenter 0 = oneL2 γ := by
  apply Lp.ext
  filter_upwards [densityL2_ae γ hcenter 0, oneL2_ae γ, cameronMartinScore_zero_ae γ] with x hx h1 hs
  simp only [hx, translationDensity, hs, cameronMartinNormSq, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    zero_div, sub_zero, Real.exp_zero, h1]

/-- The L² density has precisely the exponential squared norm. -/
theorem norm_densityL2_sq (h : CameronMartinSpace γ) :
    ‖densityL2 γ hcenter h‖ ^ 2 = Real.exp (cameronMartinNormSq γ h) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have heq : (fun x => inner ℝ (densityL2 γ hcenter h x) (densityL2 γ hcenter h x)) =ᵐ[γ]
      fun x => translationDensity γ h x ^ 2 := by
    filter_upwards [densityL2_ae γ hcenter h] with x hx
    simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae heq]
  exact (cameronMartin_expScore_moments γ hcenter h).2.2.2

theorem inner_densityL2_oneL2 (h : CameronMartinSpace γ) :
    inner ℝ (densityL2 γ hcenter h) (oneL2 γ) = 1 := by
  rw [L2.inner_def]
  have heq : (fun x => inner ℝ (densityL2 γ hcenter h x) (oneL2 γ x)) =ᵐ[γ]
      translationDensity γ h := by
    filter_upwards [densityL2_ae γ hcenter h, oneL2_ae γ] with x hx h1
    simp only [hx, h1, Real.inner_apply, mul_one]
  rw [integral_congr_ae heq]
  exact (cameronMartin_expScore_moments γ hcenter h).2.1

theorem inner_densityL2_score (h : CameronMartinSpace γ) :
    inner ℝ (densityL2 γ hcenter h) (h : Lp ℝ 2 γ) = cameronMartinNormSq γ h := by
  rw [L2.inner_def]
  have heq : (fun x => inner ℝ (densityL2 γ hcenter h x) ((h : Lp ℝ 2 γ) x)) =ᵐ[γ]
      fun x => cameronMartinScore γ h x * translationDensity γ h x := by
    filter_upwards [densityL2_ae γ hcenter h, cameronMartinScore_ae γ h] with x hx hs
    simp only [Real.inner_apply, hx, hs, mul_comm]
  rw [integral_congr_ae heq]
  exact integral_score_mul_density γ hcenter h

include hcenter in
theorem inner_oneL2_score (h : CameronMartinSpace γ) :
    inner ℝ (oneL2 γ) (h : Lp ℝ 2 γ) = 0 := by
  rw [L2.inner_def]
  have heq : (fun x => inner ℝ (oneL2 γ x) ((h : Lp ℝ 2 γ) x)) =ᵐ[γ]
      cameronMartinScore γ h := by
    filter_upwards [oneL2_ae γ, cameronMartinScore_ae γ h] with x h1 hs
    simp only [Real.inner_apply, h1, hs, one_mul]
  rw [integral_congr_ae heq]
  exact cameronMartinScore_integral_eq_zero γ hcenter h

/-- Exact remainder identity. This proves the uniform quadratic remainder
needed for CM Fréchet differentiation of a Gaussian-smoothed Banach cutoff. -/
theorem norm_densityL2_remainder_sq (h : CameronMartinSpace γ) :
    ‖densityL2 γ hcenter h - densityL2 γ hcenter 0 - (h : Lp ℝ 2 γ)‖ ^ 2 =
      Real.exp (‖h‖ ^ 2) - 1 - ‖h‖ ^ 2 := by
  rw [densityL2_zero, norm_sub_sq_real, norm_sub_sq_real, inner_sub_left,
    norm_densityL2_sq, inner_densityL2_oneL2, inner_densityL2_score,
    inner_oneL2_score γ hcenter]
  have hone : ‖oneL2 γ‖ ^ 2 = 1 := by
    rw [← densityL2_zero γ hcenter, norm_densityL2_sq]
    simp only [cameronMartinNormSq, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Real.exp_zero]
  rw [hone]
  change Real.exp (‖h‖ ^ 2) - 2 * 1 + 1 - 2 * (‖h‖ ^ 2 - 0) + ‖h‖ ^ 2 = _
  ring

/-- The remainder is bounded uniformly over all CM directions in the unit
ball. No pointwise supremum of Gaussian scores is used. -/
theorem norm_densityL2_remainder_le (h : CameronMartinSpace γ) (hh : ‖h‖ ≤ 1) :
    ‖densityL2 γ hcenter h - densityL2 γ hcenter 0 - (h : Lp ℝ 2 γ)‖ ≤ ‖h‖ ^ 2 := by
  have hsq : ‖h‖ ^ 2 ≤ 1 := by nlinarith only [norm_nonneg h, hh]
  have he := Real.norm_exp_sub_one_sub_id_le (x := ‖h‖ ^ 2)
    (by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)]; exact hsq)
  have hb : Real.exp (‖h‖ ^ 2) - 1 - ‖h‖ ^ 2 ≤ (‖h‖ ^ 2) ^ 2 :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, sq_abs] using he)
  rw [← norm_densityL2_remainder_sq γ hcenter] at hb
  exact (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp hb

/-- The derivative is the SAME canonical first-chaos score isometry. -/
theorem hasFDerivAt_densityL2_zero :
    HasFDerivAt (densityL2 γ hcenter)
      (cameronMartinScoreIsometry γ).toContinuousLinearMap 0 := by
  apply hasFDerivAt_iff_tendsto.mpr
  simp only [sub_zero, LinearIsometry.coe_toContinuousLinearMap]
  apply squeeze_zero' (g := fun h : CameronMartinSpace γ => ‖h‖) (Filter.Eventually.of_forall fun h =>
    mul_nonneg (inv_nonneg.mpr (norm_nonneg h)) (norm_nonneg _))
  · filter_upwards [Metric.ball_mem_nhds (0 : CameronMartinSpace γ) zero_lt_one] with h hh
    have hle : ‖h‖ ≤ 1 := (show ‖h‖ < 1 from by
      simpa only [Metric.mem_ball, dist_zero_right] using hh).le
    have hb := norm_densityL2_remainder_le γ hcenter h hle
    apply (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (norm_nonneg h))).trans
    by_cases hz : ‖h‖ = 0
    · simp only [hz, inv_zero, zero_mul]; exact le_rfl
    · rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  · simpa only [norm_zero] using (continuous_norm.tendsto (0 : CameronMartinSpace γ))

end NlsGge.Probability.RamerJacobiCutoffDensity
