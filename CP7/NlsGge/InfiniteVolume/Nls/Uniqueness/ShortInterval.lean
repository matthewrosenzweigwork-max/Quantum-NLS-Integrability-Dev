import NlsGge.InfiniteVolume.Nls.Difference
import NlsGge.InfiniteVolume.Nls.Uniqueness.Decay

set_option autoImplicit false

/-!
# NS-15, the short-interval step

Source: `proof:NS-15`.  On a compact interval `J` with `|J| + ∫_J (g_u + g_v) < δ`, agreement at
one time of `J` implies agreement on all of `J` (`agree_on_short_interval`).  The averaged upper
bound at spatial radius `2R²` gives `∫_J E_R ≤ 4R²G'` for large `R` (`eventually_window_bound`),
`fixed_radius_decay` gives `sup_J y_R → 0`, and the cutoff lower bound on a compact spatial set
(`eventually_lower_bound`) forces equality.  Agreement at an arbitrary point of `J` is used, so the
same lemma covers both time directions (the integrated logarithmic inequality is two-sided).
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NlsGge.InfiniteVolume.Nls.Uniqueness

/-- Averaged upper bound at spatial radius `2R²`: eventually
`∫_J ∫_{[-2R²,2R²]} D ≤ 4R² G'` for every `G' > ∫_J g`. -/
theorem eventually_window_bound {D : ℝ × ℝ → ℝ≥0∞} {g : ℝ → ℝ} (hg : AveragedUpperBound D g)
    {τ₀ τ₁ G' : ℝ} (hτ : τ₀ < τ₁) (hG' : ∫ t in Icc τ₀ τ₁, g t < G') :
    ∀ᶠ R : ℝ in atTop, (∫⁻ t in Icc τ₀ τ₁, ∫⁻ x in Icc (-2 * R ^ 2) (2 * R ^ 2), D (t, x)) ≤
      ENNReal.ofReal (4 * R ^ 2 * G') := by
  have hG0 : 0 ≤ ∫ t in Icc τ₀ τ₁, g t := setIntegral_nonneg measurableSet_Icc fun t _ => hg.1 t
  have hlt : ENNReal.ofReal (∫ t in Icc τ₀ τ₁, g t) < ENNReal.ofReal G' :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hG'
  have hev := eventually_lt_of_limsup_lt (lt_of_le_of_lt (hg.2.2 τ₀ τ₁ hτ) hlt)
  have htend : Tendsto (fun R : ℝ => 2 * R ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop two_pos
  filter_upwards [htend.eventually hev, eventually_gt_atTop (0 : ℝ)] with R hR hR0
  set X := ∫⁻ t in Icc τ₀ τ₁, ∫⁻ x in Icc (-2 * R ^ 2) (2 * R ^ 2), D (t, x) with hX
  have hwin : Icc (-(2 * R ^ 2)) (2 * R ^ 2) = Icc (-2 * R ^ 2) (2 * R ^ 2) := by rw [neg_mul]
  rw [hwin, ← hX] at hR
  set a := ENNReal.ofReal (2 * (2 * R ^ 2)) with ha
  have ha0 : a ≠ 0 := by rw [ha]; exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  calc X = a * (a⁻¹ * X) := by rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hat, one_mul]
    _ ≤ a * ENNReal.ofReal G' := by gcongr
    _ = ENNReal.ofReal (4 * R ^ 2 * G') := by
        rw [ha, ← ENNReal.ofReal_mul (by positivity)]; ring_nf

/-- Splitting the summed window integral. -/
theorem window_add {D₁ D₂ : ℝ × ℝ → ℝ≥0∞} (h₁ : AEMeasurable D₁ volume)
    (h₂ : AEMeasurable D₂ volume) (s : Set ℝ) (a b : ℝ) :
    ∫⁻ t in s, ∫⁻ x in Icc a b, (D₁ (t, x) + D₂ (t, x)) =
      (∫⁻ t in s, ∫⁻ x in Icc a b, D₁ (t, x)) + ∫⁻ t in s, ∫⁻ x in Icc a b, D₂ (t, x) := by
  have h := lintegral_window_eq (D := fun z => D₁ z + D₂ z) (h₁.add h₂) s a b
  rw [h, lintegral_window_eq h₁, lintegral_window_eq h₂, lintegral_add_left' h₁.restrict]

/-- The localized weight `a_R(x) χ(x/R²)` of NS-19. -/
def weight (χ : ℝ → ℝ) (R x : ℝ) : ℝ :=
  Real.exp (-Real.sqrt (1 + (x / R) ^ 2) / 2) * χ (x / R ^ 2)

theorem weight_mono {χ : ℝ → ℝ} (hχs : ∀ x, x ∉ Icc (-2 : ℝ) 2 → χ x = 0)
    (hχ1 : ∀ x ∈ Icc (-1 : ℝ) 1, χ x = 1) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : R₀ ≤ R) (hR2 : 2 * R₀ ^ 2 ≤ R ^ 2) (x : ℝ) :
    0 ≤ weight χ R₀ x ∧ weight χ R₀ x ≤ weight χ R x := by
  have hR0 : 0 < R := lt_of_lt_of_le hR₀ hR
  refine ⟨mul_nonneg (Real.exp_pos _).le (hχ01 _).1, ?_⟩
  have he : Real.exp (-Real.sqrt (1 + (x / R₀) ^ 2) / 2) ≤
      Real.exp (-Real.sqrt (1 + (x / R) ^ 2) / 2) := by
    apply Real.exp_le_exp.mpr
    have h1 : (x / R) ^ 2 ≤ (x / R₀) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
        (pow_le_pow_left₀ hR₀.le hR 2)
    have h2 := Real.sqrt_le_sqrt (by linarith : 1 + (x / R) ^ 2 ≤ 1 + (x / R₀) ^ 2)
    linarith
  have hc : χ (x / R₀ ^ 2) ≤ χ (x / R ^ 2) := by
    by_cases hx : x / R₀ ^ 2 ∈ Icc (-2 : ℝ) 2
    · have hRR : 0 < R ^ 2 := by positivity
      have hax : |x| ≤ 2 * R₀ ^ 2 := by
        have := abs_le.mpr ⟨hx.1, hx.2⟩
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < R₀ ^ 2), div_le_iff₀ (by positivity)]
          at this
        linarith
      have hin : x / R ^ 2 ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hRR, div_le_iff₀ hRR]
        linarith
      rw [hχ1 _ hin]; exact (hχ01 _).2
    · rw [hχs _ hx]; exact (hχ01 _).1
  exact mul_le_mul he hc (hχ01 _).1 (Real.exp_pos _).le

theorem weight_vanish {χ : ℝ → ℝ} (hχs : ∀ x, x ∉ Icc (-2 : ℝ) 2 → χ x = 0) {R : ℝ}
    (hR : 0 < R) (x : ℝ) (hx : x ∉ Icc (-(2 * R ^ 2)) (2 * R ^ 2)) : weight χ R x = 0 := by
  have : x / R ^ 2 ∉ Icc (-2 : ℝ) 2 := by
    intro h
    apply hx
    have hRR : 0 < R ^ 2 := by positivity
    have h1 := h.1; have h2 := h.2
    rw [le_div_iff₀ hRR] at h1; rw [div_le_iff₀ hRR] at h2
    exact ⟨by linarith, by linarith⟩
  simp only [weight, hχs _ this, mul_zero]

theorem weighted_integrand_integrable {χ : ℝ → ℝ} (hχc : Continuous χ)
    (hχs : ∀ x, x ∉ Icc (-2 : ℝ) 2 → χ x = 0) {R : ℝ} (hR : 0 < R) {w : ℝ → ℂ}
    (hw : Continuous w) :
    Continuous (fun x => ‖((weight χ R x : ℝ) : ℂ) * w x‖ ^ 2) ∧
      HasCompactSupport (fun x => ‖((weight χ R x : ℝ) : ℂ) * w x‖ ^ 2) := by
  have hwc : Continuous (weight χ R) := by
    unfold weight
    fun_prop
  refine ⟨by fun_prop, HasCompactSupport.intro (isCompact_Icc (a := -(2 * R ^ 2))
    (b := 2 * R ^ 2)) fun x hx => ?_⟩
  simp [weight_vanish hχs hR x hx]

/-- Lower bound on a compact spatial set: if the fields differ at `(t, x₀)` then the localized
difference stays bounded below for all large `R`. -/
theorem eventually_lower_bound {χ : ℝ → ℝ} (hχc : Continuous χ)
    (hχs : ∀ x, x ∉ Icc (-2 : ℝ) 2 → χ x = 0)
    (hχ1 : ∀ x ∈ Icc (-1 : ℝ) 1, χ x = 1) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {w : ℝ → ℂ} (hw : Continuous w) {x₀ : ℝ} (hx₀ : w x₀ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, c ≤ ∫ x : ℝ, ‖((weight χ R x : ℝ) : ℂ) * w x‖ ^ 2 := by
  set R₀ := |x₀| + 1 with hR₀
  have hR₀1 : 1 ≤ R₀ := by have := abs_nonneg x₀; linarith
  have hR₀0 : 0 < R₀ := by linarith
  obtain ⟨hc₀, hs₀⟩ := weighted_integrand_integrable hχc hχs hR₀0 hw
  refine ⟨∫ x : ℝ, ‖((weight χ R₀ x : ℝ) : ℂ) * w x‖ ^ 2, ?_, ?_⟩
  · refine hc₀.integral_pos_of_hasCompactSupport_nonneg_nonzero hs₀ (fun x => by positivity)
      (x := x₀) ?_
    have hin : x₀ / R₀ ^ 2 ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos (by positivity : (0 : ℝ) < R₀ ^ 2),
        div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg x₀]
    have hwt : weight χ R₀ x₀ ≠ 0 := by
      simp only [weight, hχ1 _ hin, mul_one]; exact (Real.exp_pos _).ne'
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact pow_ne_zero 2 (mul_ne_zero (abs_ne_zero.mpr hwt) (norm_ne_zero_iff.mpr hx₀))
  · filter_upwards [eventually_ge_atTop (2 * R₀ ^ 2)] with R hR
    have hR1 : 1 ≤ R := by nlinarith
    have hR0 : 0 < R := by linarith
    have hRR : R₀ ≤ R := by nlinarith
    have hR2 : 2 * R₀ ^ 2 ≤ R ^ 2 := by nlinarith
    obtain ⟨_, hs⟩ := weighted_integrand_integrable hχc hχs hR0 hw
    refine integral_mono (hc₀.integrable_of_hasCompactSupport hs₀)
      ((weighted_integrand_integrable hχc hχs hR0 hw).1.integrable_of_hasCompactSupport hs)
      fun x => ?_
    obtain ⟨h0, h1⟩ := weight_mono hχs hχ1 hχ01 hR₀0 hRR hR2 x
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)

/-- The short-interval step of `proof:NS-15`: one `δ > 0`, depending only on `p, a` (through the
NS-19 constant), such that agreement at one time of a compact interval `J` with
`|J| + ∫_J g_u + ∫_J g_v < δ` implies agreement on `J`. -/
theorem agree_on_short_interval (p a : ℝ) (hp : 4 ≤ p) (ha : 0 ≤ a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : SmoothNlsPath, IsSolution u → IsSolution v →
      LocalEnergyIntegrable (fun z => PositiveEnergy.energy p a 1 (evaluate z.1 u) z.2) →
      LocalEnergyIntegrable (fun z => PositiveEnergy.energy p a 1 (evaluate z.1 v) z.2) →
      ∀ gu gv : ℝ → ℝ,
        AveragedUpperBound (fun z => PositiveEnergy.energy p a 1 (evaluate z.1 u) z.2) gu →
        AveragedUpperBound (fun z => PositiveEnergy.energy p a 1 (evaluate z.1 v) z.2) gv →
        ∀ τ₀ τ₁ s : ℝ, τ₀ < τ₁ → s ∈ Icc τ₀ τ₁ → evaluate s u = evaluate s v →
          (τ₁ - τ₀) + (∫ t in Icc τ₀ τ₁, gu t) + (∫ t in Icc τ₀ τ₁, gv t) < δ →
          ∀ t ∈ Icc τ₀ τ₁, evaluate t u = evaluate t v := by
  set m := ⌊p⌋₊ with hmdef
  have hm : p - 2 < (m : ℝ) + 1 := by have := Nat.lt_floor_add_one p; linarith
  obtain ⟨χ, C, Cχ, A, hC, -, -, hχ, -, hsupp, hχ1, hχ01, -, hmain⟩ :=
    localized_difference_differential_inequality p a hp ha m hm
  have hχs : ∀ x, x ∉ Icc (-2 : ℝ) 2 → χ x = 0 := fun x hx => by
    by_contra h; exact hx (hsupp h)
  refine ⟨1 / (80 * C), by positivity, ?_⟩
  intro u v hu hv hEu hEv gu gv hgu hgv τ₀ τ₁ s hτ hs hus hδ t ht
  obtain ⟨hθ0, -, -, -, -, -, -, h2d, -⟩ := exponent_facts hp hm
  set Gu := ∫ t in Icc τ₀ τ₁, gu t with hGudef
  set Gv := ∫ t in Icc τ₀ τ₁, gv t with hGvdef
  have hGu : 0 ≤ Gu := setIntegral_nonneg measurableSet_Icc fun t _ => hgu.1 t
  have hGv : 0 ≤ Gv := setIntegral_nonneg measurableSet_Icc fun t _ => hgv.1 t
  set η := (1 / (80 * C) - ((τ₁ - τ₀) + Gu + Gv)) / 3 with hηdef
  have hη : 0 < η := div_pos (by linarith) three_pos
  have hbu := eventually_window_bound hgu hτ (by linarith : Gu < Gu + η)
  have hbv := eventually_window_bound hgv hτ (by linarith : Gv < Gv + η)
  have hfs : ∀ x, u.toFun (s, x) = v.toFun (s, x) := fun x =>
    congrArg (fun f : SmoothLocal => f.toFun x) hus
  by_contra hne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, u.toFun (t, x₀) ≠ v.toFun (t, x₀) := by
    by_contra h
    push Not at h
    exact hne (SmoothField.ext (funext h))
  set w : ℝ → ℂ := fun x => u.toFun (t, x) - v.toFun (t, x) with hwdef
  have hw : Continuous w :=
    (u.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (v.contDiff.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨c, hc, hlow⟩ :=
    eventually_lower_bound hχ.continuous hχs hχ1 hχ01 hw (sub_ne_zero.mpr hx₀)
  have htθ : Tendsto (fun R : ℝ => R ^ (2 / (p - 2))) atTop atTop := tendsto_rpow_atTop hθ0
  have hsmall : Tendsto (fun R : ℝ => R ^ (-(2 / (p - 2) - 2 * (1 / ((m : ℝ) + 1)))))
      atTop (𝓝 0) := tendsto_rpow_neg_atTop (by linarith)
  have hexp : Tendsto (fun R : ℝ => Real.exp (-(R ^ (2 / (p - 2)) / 8))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (htθ.atTop_div_const (by norm_num))
  obtain ⟨R, ⟨hu', hv'⟩, hR2, hRk, hRθ2, hRs, hRe, hRc⟩ :=
    ((hbu.and hbv).and ((eventually_ge_atTop (2 : ℝ)).and
      ((htθ.eventually (eventually_ge_atTop (2 * p))).and
        ((htθ.eventually (eventually_ge_atTop 2)).and
          ((hsmall.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
            ((hexp.eventually (gt_mem_nhds hc)).and hlow)))))).exists
  have hR0 : 0 < R := by linarith
  obtain ⟨hy1, hEm, hEint, hae⟩ := hmain u v hu hv hEu hEv R hR2
  have hRd : R ^ (2 * (1 / ((m : ℝ) + 1))) ≤ R ^ (2 / (p - 2)) / 2 := by
    have e := Real.rpow_add hR0 (2 / (p - 2)) (-(2 / (p - 2) - 2 * (1 / ((m : ℝ) + 1))))
    have e2 : 2 / (p - 2) + -(2 / (p - 2) - 2 * (1 / ((m : ℝ) + 1))) =
        2 * (1 / ((m : ℝ) + 1)) := by ring
    rw [e2] at e
    rw [e]
    have := mul_le_mul_of_nonneg_left hRs (Real.rpow_nonneg hR0.le (2 / (p - 2)))
    linarith
  have hsplit := window_add
    (D₁ := fun z => PositiveEnergy.energy p a 1 (evaluate z.1 u) z.2)
    (D₂ := fun z => PositiveEnergy.energy p a 1 (evaluate z.1 v) z.2) hEu.1 hEv.1
    (Icc τ₀ τ₁) (-2 * R ^ 2) (2 * R ^ 2)
  have hI : (∫⁻ t in Icc τ₀ τ₁, ∫⁻ x in Icc (-2 * R ^ 2) (2 * R ^ 2),
      (PositiveEnergy.energy p a 1 (evaluate t u) x +
        PositiveEnergy.energy p a 1 (evaluate t v) x)) ≤
      ENNReal.ofReal (4 * R ^ 2 * ((Gu + η) + (Gv + η))) := by
    calc _ = _ := hsplit
      _ ≤ ENNReal.ofReal (4 * R ^ 2 * (Gu + η)) + ENNReal.ofReal (4 * R ^ 2 * (Gv + η)) :=
          add_le_add hu' hv'
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hy0 : ∀ r, 0 ≤ ∫ x : ℝ,
      ‖((Real.exp (-Real.sqrt (1 + (x / R) ^ 2) / 2) * χ (x / R ^ 2) : ℝ) : ℂ) *
        (u.toFun (r, x) - v.toFun (r, x))‖ ^ 2 := fun r => integral_nonneg fun x => by positivity
  have hys : ∫ x : ℝ,
      ‖((Real.exp (-Real.sqrt (1 + (x / R) ^ 2) / 2) * χ (x / R ^ 2) : ℝ) : ℂ) *
        (u.toFun (s, x) - v.toFun (s, x))‖ ^ 2 = 0 := by simp [hfs]
  have hδ' : (τ₁ - τ₀) + ((Gu + η) + (Gv + η)) < 1 / (80 * C) := by
    simp only [hηdef]; linarith
  have hdec := fixed_radius_decay
    (E := fun t => ∫⁻ x in Icc (-2 * R ^ 2) (2 * R ^ 2),
      (PositiveEnergy.energy p a 1 (evaluate t u) x +
        PositiveEnergy.energy p a 1 (evaluate t v) x))
    (y := fun r => ∫ x : ℝ,
      ‖((Real.exp (-Real.sqrt (1 + (x / R) ^ 2) / 2) * χ (x / R ^ 2) : ℝ) : ℂ) *
        (u.toFun (r, x) - v.toFun (r, x))‖ ^ 2)
    hp hm hC hR2 (by linarith) hRd hRθ2 hy1 hEm hEint hae hy0 hτ hs hys
    (by positivity) hδ' hI t ht
  have h1 : c ≤ Real.exp (-(R ^ (2 / (p - 2)) / 8)) := le_trans hRc hdec
  linarith

end NlsGge.InfiniteVolume.Nls.Uniqueness
