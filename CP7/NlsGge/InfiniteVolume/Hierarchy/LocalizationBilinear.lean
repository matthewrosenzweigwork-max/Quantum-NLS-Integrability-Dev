import NlsGge.InfiniteVolume.Hierarchy.LocalizationOperator

/-! CP7 HI-14 (static): the bilinear version of the integration-by-parts scheme.  For smooth compactly supported `F, f`:
`|⟨R f, F⟩| ≤ C_j K ‖f‖_{H^{j-1}} ‖F‖_{H^{j-1}}`, `⟨(-1)^j ∂^{2j} f, F⟩ = ⟨∂^j f, ∂^j F⟩` and hence
`|⟨(A+M) f, F⟩| ≤ (C_j K + 1 + M) ‖f‖_{H^j}‖F‖_{H^j}`, `A = (-1)^j ∂^{2j} + R`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

theorem opPair_ibp_gen (D : ℝ → ℂ →L[ℝ] ℂ) (hD : ContDiff ℝ ∞ D) (φ ψ : ℝ → ℂ) (hφs : ContDiff ℝ ∞ φ)
    (hψs : ContDiff ℝ ∞ ψ) (hφc : HasCompactSupport φ) :
    opPair D φ (deriv ψ) = -opPair (deriv D) φ ψ - opPair D (deriv φ) ψ := by
  have hφd : ∀ x, HasDerivAt φ (deriv φ x) x := fun x => ((hφs.differentiable (by simp)) x).hasDerivAt
  have hψd : ∀ x, HasDerivAt ψ (deriv ψ x) x := fun x => ((hψs.differentiable (by simp)) x).hasDerivAt
  have hDd : ∀ x, HasDerivAt D (deriv D x) x := fun x => ((hD.differentiable (by simp)) x).hasDerivAt
  set F : ℝ → ℝ := fun x => (starRingEnd ℂ (φ x) * D x (ψ x)).re with hF
  set F' : ℝ → ℝ := fun x =>
    (starRingEnd ℂ (deriv φ x) * D x (ψ x)).re +
    (starRingEnd ℂ (φ x) * deriv D x (ψ x)).re +
    (starRingEnd ℂ (φ x) * D x (deriv ψ x)).re with hF'
  have hFd : ∀ x, HasDerivAt F (F' x) x := by
    intro x
    have h1 := (hφd x).star
    have h2 := (hDd x).clm_apply (hψd x)
    have h3 := h1.mul h2
    have h4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h3
    refine h4.congr_deriv ?_
    simp only [hF', Complex.reCLM_apply, mul_add, Complex.add_re, Complex.star_def]
    ring
  have hDc : Continuous D := hD.continuous
  have hD'c : Continuous (deriv D) := (contDiff_infty_iff_deriv.mp hD).2.continuous
  have hφ'c : Continuous (deriv φ) := (contDiff_infty_iff_deriv.mp hφs).2.continuous
  have hψ'c : Continuous (deriv ψ) := (contDiff_infty_iff_deriv.mp hψs).2.continuous
  have hconj : ∀ {h : ℝ → ℂ}, Continuous h → Continuous (fun x => starRingEnd ℂ (h x)) :=
    fun hh => Complex.continuous_conj.comp hh
  have hFc : Continuous F := Complex.continuous_re.comp
    ((hconj hφs.continuous).mul (hDc.clm_apply hψs.continuous))
  have hF'c : Continuous F' :=
    ((Complex.continuous_re.comp ((hconj hφ'c).mul (hDc.clm_apply hψs.continuous))).add
      (Complex.continuous_re.comp ((hconj hφs.continuous).mul (hD'c.clm_apply hψs.continuous)))).add
      (Complex.continuous_re.comp ((hconj hφs.continuous).mul (hDc.clm_apply hψ'c)))
  have hK : IsCompact (tsupport φ ∪ tsupport (deriv φ)) := hφc.union hφc.deriv
  have hout : ∀ x, x ∉ tsupport φ ∪ tsupport (deriv φ) → φ x = 0 ∧ deriv φ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inl h)),
     image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inr h))⟩
  have hFcs : HasCompactSupport F := HasCompactSupport.intro hK fun x hx => by
    obtain ⟨h1, -⟩ := hout x hx
    simp [hF, h1]
  have hF'cs : HasCompactSupport F' := HasCompactSupport.intro hK fun x hx => by
    obtain ⟨h1, h2⟩ := hout x hx
    simp [hF', h1, h2]
  have hzero : ∫ x, F' x = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hFd (hF'c.integrable_of_hasCompactSupport hF'cs)
      (hFc.integrable_of_hasCompactSupport hFcs)
  have hint1 : Integrable (fun x => (starRingEnd ℂ (deriv φ x) * D x (ψ x)).re) := by
    refine Continuous.integrable_of_hasCompactSupport
      (Complex.continuous_re.comp ((hconj hφ'c).mul (hDc.clm_apply hψs.continuous))) ?_
    exact HasCompactSupport.intro hK fun x hx => by
      obtain ⟨-, h2⟩ := hout x hx
      simp [h2]
  have hint2 : Integrable (fun x => (starRingEnd ℂ (φ x) * deriv D x (ψ x)).re) := by
    refine Continuous.integrable_of_hasCompactSupport
      (Complex.continuous_re.comp ((hconj hφs.continuous).mul (hD'c.clm_apply hψs.continuous))) ?_
    exact HasCompactSupport.intro hK fun x hx => by
      obtain ⟨h1, -⟩ := hout x hx
      simp [h1]
  have hint3 : Integrable (fun x => (starRingEnd ℂ (φ x) * D x (deriv ψ x)).re) := by
    refine Continuous.integrable_of_hasCompactSupport
      (Complex.continuous_re.comp ((hconj hφs.continuous).mul (hDc.clm_apply hψ'c))) ?_
    exact HasCompactSupport.intro hK fun x hx => by
      obtain ⟨h1, -⟩ := hout x hx
      simp [h1]
  have hsplit : ∫ x, F' x = opPair D (deriv φ) ψ + opPair (deriv D) φ ψ + opPair D φ (deriv ψ) := by
    simp only [hF', opPair]
    rw [integral_add (f := fun x => (starRingEnd ℂ (deriv φ x) * D x (ψ x)).re +
      (starRingEnd ℂ (φ x) * deriv D x (ψ x)).re) (hint1.add hint2) hint3, integral_add hint1 hint2]
  rw [hsplit] at hzero
  linarith

theorem sqrt_amgm (X P Q K : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (h : ∀ l : ℝ, 0 < l → |X| ≤ K * (l * P + Q / l) / 2) : |X| ≤ K * Real.sqrt P * Real.sqrt Q := by
  by_contra hlt
  push_neg at hlt
  have hX : 0 < |X| := lt_of_le_of_lt (by positivity) hlt
  set s := Real.sqrt P with hs
  set t := Real.sqrt Q with ht
  have hs2 : s ^ 2 = P := Real.sq_sqrt hP
  have ht2 : t ^ 2 = Q := Real.sq_sqrt hQ
  by_cases hs0 : s = 0
  · have hP0 : P = 0 := by have h := hs2; rw [hs0] at h; simpa using h.symm
    set l : ℝ := (K * Q + 1) / |X| with hl
    have hl0 : 0 < l := by positivity
    have := h l hl0
    rw [hP0] at this
    have e : K * (l * 0 + Q / l) / 2 = K * Q * |X| / (2 * (K * Q + 1)) := by
      rw [hl]; field_simp; ring
    rw [e] at this
    have h2 : K * Q * |X| / (2 * (K * Q + 1)) < |X| := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hK hQ]
    linarith
  · by_cases ht0 : t = 0
    · have hQ0 : Q = 0 := by have h := ht2; rw [ht0] at h; simpa using h.symm
      set l : ℝ := |X| / (K * P + 1) with hl
      have hl0 : 0 < l := by positivity
      have := h l hl0
      rw [hQ0] at this
      have e : K * (l * P + 0 / l) / 2 = K * P * |X| / (2 * (K * P + 1)) := by
        rw [hl]; field_simp; ring
      rw [e] at this
      have h2 : K * P * |X| / (2 * (K * P + 1)) < |X| := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [mul_nonneg hK hP]
      linarith
    · have hs1 : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      have ht1 : 0 < t := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ht0)
      have := h (t / s) (by positivity)
      have e : K * (t / s * P + Q / (t / s)) / 2 = K * s * t := by
        rw [← hs2, ← ht2]; field_simp; ring
      rw [e] at this
      linarith

theorem opPair_weighted (D : ℝ → ℂ →L[ℝ] ℂ) (K : ℝ) (hDb : ∀ x, ‖D x‖ ≤ K) (F f : ℝ → ℂ)
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (i l : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    |opPair D (iteratedDeriv i F) (iteratedDeriv l f)| ≤
      K * (lam * (∫ x, ‖iteratedDeriv i F x‖ ^ 2) + (∫ x, ‖iteratedDeriv l f x‖ ^ 2) / lam) / 2 := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hDb 0)
  unfold opPair
  refine (abs_integral_le_integral_abs).trans ?_
  have hint := ((integrable_sqnorm_iter hF hFc i).const_mul lam).add
    ((integrable_sqnorm_iter hf hfc l).div_const lam) |>.const_mul (K / 2)
  have : K * (lam * (∫ x, ‖iteratedDeriv i F x‖ ^ 2) + (∫ x, ‖iteratedDeriv l f x‖ ^ 2) / lam) / 2 =
      ∫ x, K / 2 * (lam * ‖iteratedDeriv i F x‖ ^ 2 + ‖iteratedDeriv l f x‖ ^ 2 / lam) := by
    rw [integral_const_mul, integral_add ((integrable_sqnorm_iter hF hFc i).const_mul lam)
      ((integrable_sqnorm_iter hf hfc l).div_const lam), integral_const_mul, integral_div]
    ring
  rw [this]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _) hint
    (Filter.Eventually.of_forall fun x => ?_)
  set a := iteratedDeriv i F x
  set b := iteratedDeriv l f x
  have h1 : |(starRingEnd ℂ a * D x b).re| ≤ ‖a‖ * (K * ‖b‖) := by
    calc |(starRingEnd ℂ a * D x b).re| ≤ ‖starRingEnd ℂ a * D x b‖ := Complex.abs_re_le_norm _
      _ = ‖a‖ * ‖D x b‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖a‖ * (K * ‖b‖) := mul_le_mul_of_nonneg_left
          (((D x).le_opNorm b).trans (mul_le_mul_of_nonneg_right (hDb x) (norm_nonneg _))) (norm_nonneg _)
  have key : 2 * (‖a‖ * ‖b‖) ≤ lam * ‖a‖ ^ 2 + ‖b‖ ^ 2 / lam := by
    rw [← sub_nonneg]
    have : lam * ‖a‖ ^ 2 + ‖b‖ ^ 2 / lam - 2 * (‖a‖ * ‖b‖) = (lam * ‖a‖ - ‖b‖) ^ 2 / lam := by
      field_simp; ring
    rw [this]; positivity
  refine h1.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left key hK]

theorem opPair_cs (D : ℝ → ℂ →L[ℝ] ℂ) (K : ℝ) (hDb : ∀ x, ‖D x‖ ≤ K) (F f : ℝ → ℂ)
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (i l : ℕ) :
    |opPair D (iteratedDeriv i F) (iteratedDeriv l f)| ≤
      K * Real.sqrt (∫ x, ‖iteratedDeriv i F x‖ ^ 2) * Real.sqrt (∫ x, ‖iteratedDeriv l f x‖ ^ 2) :=
  sqrt_amgm _ _ _ K (integral_nonneg fun x => by positivity) (integral_nonneg fun x => by positivity)
    ((norm_nonneg _).trans (hDb 0)) fun lam hlam => opPair_weighted D K hDb F f hF hFc hf hfc i l lam hlam

theorem integrable_pairing (D : ℝ → ℂ →L[ℝ] ℂ) (hD : Continuous D) (φ ψ : ℝ → ℂ) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hψ : Continuous ψ) :
    Integrable (fun x => (starRingEnd ℂ (φ x) * D x (ψ x)).re) := by
  refine Continuous.integrable_of_hasCompactSupport
    (Complex.continuous_re.comp ((Complex.continuous_conj.comp hφ).mul (hD.clm_apply hψ))) ?_
  exact HasCompactSupport.intro hφc fun x hx => by
    have : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [this]

theorem opPair_iter2 (j : ℕ) (hj : 1 ≤ j) (F f : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (K : ℝ) (hK : 0 ≤ K) :
    ∀ s : ℕ, ∀ D : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ D → (∀ b, b ≤ s → ∀ x, ‖iteratedDeriv b D x‖ ≤ K) →
      ∀ i : ℕ, i + s ≤ j - 1 →
        |opPair D (iteratedDeriv i F) (iteratedDeriv (j - 1 + s) f)| ≤
          2 ^ s * K * Real.sqrt (lineSobolevNormSq (j - 1) F) * Real.sqrt (lineSobolevNormSq (j - 1) f) := by
  intro s
  induction s with
  | zero =>
    intro D hD hb i hi
    have hDb : ∀ x, ‖D x‖ ≤ K := fun x => by simpa using hb 0 le_rfl x
    refine (opPair_cs D K hDb F f hF hFc hf hfc i (j - 1 + 0)).trans ?_
    have h1 := sq_le_lineSobolev hF hFc (j - 1) i (by omega)
    have h2 := sq_le_lineSobolev hf hfc (j - 1) (j - 1 + 0) (by omega)
    simp only [pow_zero, one_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hK) (Real.sqrt_le_sqrt h2)
      (Real.sqrt_nonneg _) (by positivity)
  | succ s ih =>
    intro D hD hb i hi
    have hibp := opPair_ibp_gen D hD (iteratedDeriv i F) (iteratedDeriv (j - 1 + s) f)
      (iteratedDeriv_smooth hF i) (iteratedDeriv_smooth hf _) (iteratedDeriv_compact hFc i)
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ] at hibp
    have hD' : ContDiff ℝ ∞ (deriv D) := (contDiff_infty_iff_deriv.mp hD).2
    have hb' : ∀ b, b ≤ s → ∀ x, ‖iteratedDeriv b (deriv D) x‖ ≤ K := fun b hbs x => by
      rw [← iteratedDeriv_succ']; exact hb (b + 1) (by omega) x
    have e1 := ih (deriv D) hD' hb' i (by omega)
    have e2 := ih D hD (fun b hbs x => hb b (by omega) x) (i + 1) (by omega)
    rw [show j - 1 + (s + 1) = j - 1 + s + 1 by ring, hibp]
    calc |-opPair (deriv D) (iteratedDeriv i F) (iteratedDeriv (j - 1 + s) f) -
          opPair D (iteratedDeriv (i + 1) F) (iteratedDeriv (j - 1 + s) f)|
        ≤ |opPair (deriv D) (iteratedDeriv i F) (iteratedDeriv (j - 1 + s) f)| +
          |opPair D (iteratedDeriv (i + 1) F) (iteratedDeriv (j - 1 + s) f)| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_neg]
      _ ≤ 2 ^ s * K * Real.sqrt (lineSobolevNormSq (j - 1) F) * Real.sqrt (lineSobolevNormSq (j - 1) f) +
          2 ^ s * K * Real.sqrt (lineSobolevNormSq (j - 1) F) * Real.sqrt (lineSobolevNormSq (j - 1) f) :=
          add_le_add e1 e2
      _ = 2 ^ (s + 1) * K * Real.sqrt (lineSobolevNormSq (j - 1) F) *
          Real.sqrt (lineSobolevNormSq (j - 1) f) := by ring

theorem remainder_bilinear_bound (j : ℕ) (hj : 1 ≤ j) :
    ∃ Cj : ℝ, 0 < Cj ∧ ∀ K : ℝ, 0 ≤ K → ∀ Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ,
      (∀ ν, ContDiff ℝ ∞ (Cf ν)) →
      (∀ ν, ν + 2 ≤ 2 * j → ∀ b, b ≤ j - 1 → ∀ x, ‖iteratedDeriv b (Cf ν) x‖ ≤ K) →
      ∀ F f : ℝ → ℂ, ContDiff ℝ ∞ F → HasCompactSupport F → ContDiff ℝ ∞ f → HasCompactSupport f →
        |∫ x, (starRingEnd ℂ (F x) * remainderOp j Cf f x).re| ≤
          Cj * K * Real.sqrt (lineSobolevNormSq (j - 1) F) * Real.sqrt (lineSobolevNormSq (j - 1) f) := by
  refine ⟨((2 * j - 1 : ℕ) : ℝ) * 2 ^ (j - 1), by
    have : (1 : ℝ) ≤ ((2 * j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * j - 1)
    positivity, fun K hK Cf hCf hb F f hF hFc hf hfc => ?_⟩
  set NF := lineSobolevNormSq (j - 1) F
  set Nf := lineSobolevNormSq (j - 1) f
  have hterm : ∀ ν ∈ Finset.range (2 * j - 1),
      Integrable (fun x => (starRingEnd ℂ (F x) * Cf ν x (iteratedDeriv ν f x)).re) := fun ν _ =>
    integrable_pairing (Cf ν) (hCf ν).continuous F _ hF.continuous hFc (iteratedDeriv_smooth hf ν).continuous
  have hsum : ∫ x, (starRingEnd ℂ (F x) * remainderOp j Cf f x).re =
      ∑ ν ∈ Finset.range (2 * j - 1), opPair (Cf ν) F (iteratedDeriv ν f) := by
    unfold remainderOp opPair
    rw [← integral_finset_sum _ hterm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.mul_sum, Complex.re_sum]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hP : 0 ≤ K * Real.sqrt NF * Real.sqrt Nf := by positivity
  have hterm_le : ∀ ν ∈ Finset.range (2 * j - 1),
      |opPair (Cf ν) F (iteratedDeriv ν f)| ≤ 2 ^ (j - 1) * K * Real.sqrt NF * Real.sqrt Nf := by
    intro ν hν
    have hν' : ν + 2 ≤ 2 * j := by have := Finset.mem_range.mp hν; omega
    have hbν := hb ν hν'
    have hDb : ∀ x, ‖Cf ν x‖ ≤ K := fun x => by simpa using hbν 0 (by omega) x
    have hp : (1 : ℝ) ≤ 2 ^ (j - 1) := one_le_pow₀ (by norm_num)
    by_cases hlow : ν ≤ j - 1
    · have h1 := opPair_cs (Cf ν) K hDb F f hF hFc hf hfc 0 ν
      simp only [iteratedDeriv_zero] at h1
      have e0 := sq_le_lineSobolev hF hFc (j - 1) 0 (by omega)
      have e1 := sq_le_lineSobolev hf hfc (j - 1) ν hlow
      simp only [iteratedDeriv_zero] at e0
      have : K * Real.sqrt (∫ x, ‖F x‖ ^ 2) * Real.sqrt (∫ x, ‖iteratedDeriv ν f x‖ ^ 2) ≤
          K * Real.sqrt NF * Real.sqrt Nf :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt e0) hK) (Real.sqrt_le_sqrt e1)
          (Real.sqrt_nonneg _) (by positivity)
      calc _ ≤ _ := h1
        _ ≤ K * Real.sqrt NF * Real.sqrt Nf := this
        _ ≤ 2 ^ (j - 1) * K * Real.sqrt NF * Real.sqrt Nf := by nlinarith [hP]
    · set s := ν - (j - 1) with hs
      have hsj : s ≤ j - 1 := by omega
      have h := opPair_iter2 j hj F f hF hFc hf hfc K hK s (Cf ν) (hCf ν)
        (fun b hbs x => hbν b (by omega) x) 0 (by omega)
      have hνe : j - 1 + s = ν := by omega
      rw [hνe] at h
      simp only [iteratedDeriv_zero] at h
      refine h.trans ?_
      have : (2 : ℝ) ^ s ≤ 2 ^ (j - 1) := pow_le_pow_right₀ (by norm_num) hsj
      nlinarith [hP]
  calc ∑ ν ∈ Finset.range (2 * j - 1), |opPair (Cf ν) F (iteratedDeriv ν f)|
      ≤ ∑ ν ∈ Finset.range (2 * j - 1), 2 ^ (j - 1) * K * Real.sqrt NF * Real.sqrt Nf :=
        Finset.sum_le_sum hterm_le
    _ = ((2 * j - 1 : ℕ) : ℝ) * 2 ^ (j - 1) * K * Real.sqrt NF * Real.sqrt Nf := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Constant identity coefficient (`D(x) = id`). -/
def idCoeff : ℝ → ℂ →L[ℝ] ℂ := fun _ => ContinuousLinearMap.id ℝ ℂ

theorem idCoeff_smooth : ContDiff ℝ ∞ idCoeff := contDiff_const

theorem deriv_idCoeff : deriv idCoeff = fun _ => 0 := deriv_const' _

theorem opPair_idCoeff_shift (F f : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ∀ i l : ℕ, opPair idCoeff (iteratedDeriv i F) (iteratedDeriv (l + m) f) =
      (-1) ^ m * opPair idCoeff (iteratedDeriv (i + m) F) (iteratedDeriv l f) := by
  induction m with
  | zero => intro i l; simp
  | succ m ih =>
    intro i l
    have hibp := opPair_ibp_gen idCoeff idCoeff_smooth (iteratedDeriv i F) (iteratedDeriv (l + m) f)
      (iteratedDeriv_smooth hF i) (iteratedDeriv_smooth hf _) (iteratedDeriv_compact hFc i)
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ] at hibp
    rw [show l + (m + 1) = l + m + 1 by ring, hibp, deriv_idCoeff]
    have h0 : opPair (fun _ => (0 : ℂ →L[ℝ] ℂ)) (iteratedDeriv i F) (iteratedDeriv (l + m) f) = 0 := by
      simp [opPair]
    rw [h0, ih (i + 1) l, show i + 1 + m = i + (m + 1) by ring]
    ring

/-- principal part `(-1)^j ∂^{2j}` -/
def principalOp (j : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ := (((-1 : ℝ) ^ j : ℝ) : ℂ) * iteratedDeriv (2 * j) f x

/-- `A = (-1)^j ∂^{2j} + R` -/
def hiOperator (j : ℕ) (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  principalOp j f x + remainderOp j Cf f x

theorem lineSobolev_mono (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (j : ℕ) :
    lineSobolevNormSq (j - 1) g ≤ lineSobolevNormSq j g := by
  unfold lineSobolevNormSq
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega)) fun m _ _ =>
    integral_nonneg fun x => by positivity

theorem pairing_re_const_mul (c : ℝ) (F g : ℝ → ℂ) :
    (fun x => (starRingEnd ℂ (F x) * ((c : ℂ) * g x)).re) =
      fun x => c * (starRingEnd ℂ (F x) * idCoeff x (g x)).re := by
  funext x
  simp only [idCoeff, ContinuousLinearMap.id_apply]
  rw [show starRingEnd ℂ (F x) * ((c : ℂ) * g x) = (c : ℂ) * (starRingEnd ℂ (F x) * g x) by ring,
    Complex.re_ofReal_mul]

/-- **`|⟨(A + M) f, F⟩| ≤ (C_j K + 1 + M) ‖f‖_{H^j} ‖F‖_{H^j}`** for `A = (-1)^j ∂^{2j} + R`
(`R` with coefficient derivatives through order `j-1` bounded by `K`), smooth compactly supported `f, F`;
`⟨A f, F⟩ = Re ∫ conj F · A f`.  The principal part pairs as `⟨∂^j f, ∂^j F⟩` (`j` integrations by parts). -/
theorem hiOperator_pairing_bound (j : ℕ) (hj : 1 ≤ j) :
    ∃ Cj : ℝ, 0 < Cj ∧ ∀ K : ℝ, 0 ≤ K → ∀ M : ℝ, 0 ≤ M → ∀ Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ,
      (∀ ν, ContDiff ℝ ∞ (Cf ν)) →
      (∀ ν, ν + 2 ≤ 2 * j → ∀ b, b ≤ j - 1 → ∀ x, ‖iteratedDeriv b (Cf ν) x‖ ≤ K) →
      ∀ F f : ℝ → ℂ, ContDiff ℝ ∞ F → HasCompactSupport F → ContDiff ℝ ∞ f → HasCompactSupport f →
        |∫ x, (starRingEnd ℂ (F x) * (hiOperator j Cf f x + (M : ℂ) * f x)).re| ≤
          (Cj * K + 1 + M) * Real.sqrt (lineSobolevNormSq j F) * Real.sqrt (lineSobolevNormSq j f) := by
  obtain ⟨Cj, hCj, hrem⟩ := remainder_bilinear_bound j hj
  refine ⟨Cj, hCj, fun K hK M hM Cf hCf hb F f hF hFc hf hfc => ?_⟩
  set NF := lineSobolevNormSq j F
  set Nf := lineSobolevNormSq j f
  have hFpair : ∀ (D : ℝ → ℂ →L[ℝ] ℂ), Continuous D → ∀ g : ℝ → ℂ, Continuous g →
      Integrable (fun x => (starRingEnd ℂ (F x) * D x (g x)).re) := fun D hD g hg =>
    integrable_pairing D hD F g hF.continuous hFc hg
  have hint_p : Integrable (fun x => (starRingEnd ℂ (F x) * principalOp j f x).re) := by
    have := (hFpair idCoeff idCoeff_smooth.continuous (iteratedDeriv (2 * j) f)
      (iteratedDeriv_smooth hf _).continuous).const_mul (((-1 : ℝ) ^ j : ℝ))
    have e := pairing_re_const_mul (((-1 : ℝ) ^ j : ℝ)) F (iteratedDeriv (2 * j) f)
    unfold principalOp
    rw [e]; exact this
  have hterm : ∀ ν ∈ Finset.range (2 * j - 1),
      Integrable (fun x => (starRingEnd ℂ (F x) * Cf ν x (iteratedDeriv ν f x)).re) := fun ν _ =>
    hFpair (Cf ν) (hCf ν).continuous _ (iteratedDeriv_smooth hf ν).continuous
  have hint_r : Integrable (fun x => (starRingEnd ℂ (F x) * remainderOp j Cf f x).re) := by
    have := integrable_finset_sum _ hterm
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [remainderOp, Finset.mul_sum, Complex.re_sum]
  have hint_m : Integrable (fun x => (starRingEnd ℂ (F x) * ((M : ℂ) * f x)).re) := by
    have := (hFpair idCoeff idCoeff_smooth.continuous f hf.continuous).const_mul M
    rw [pairing_re_const_mul M F f]; exact this
  have hsplit : ∫ x, (starRingEnd ℂ (F x) * (hiOperator j Cf f x + (M : ℂ) * f x)).re =
      (∫ x, (starRingEnd ℂ (F x) * principalOp j f x).re) +
      (∫ x, (starRingEnd ℂ (F x) * remainderOp j Cf f x).re) +
      (∫ x, (starRingEnd ℂ (F x) * ((M : ℂ) * f x)).re) := by
    have hc : (fun x => (starRingEnd ℂ (F x) * (hiOperator j Cf f x + (M : ℂ) * f x)).re) =
        fun x => ((starRingEnd ℂ (F x) * principalOp j f x).re +
          (starRingEnd ℂ (F x) * remainderOp j Cf f x).re) + (starRingEnd ℂ (F x) * ((M : ℂ) * f x)).re := by
      funext x
      simp only [hiOperator, mul_add, Complex.add_re]
    rw [hc, integral_add (f := fun x => (starRingEnd ℂ (F x) * principalOp j f x).re +
      (starRingEnd ℂ (F x) * remainderOp j Cf f x).re) (hint_p.add hint_r) hint_m,
      integral_add hint_p hint_r]
  rw [hsplit]
  -- principal
  have hp : |∫ x, (starRingEnd ℂ (F x) * principalOp j f x).re| ≤ Real.sqrt NF * Real.sqrt Nf := by
    have e1 : (∫ x, (starRingEnd ℂ (F x) * principalOp j f x).re) =
        ((-1 : ℝ) ^ j) * opPair idCoeff F (iteratedDeriv (2 * j) f) := by
      unfold principalOp
      rw [pairing_re_const_mul, integral_const_mul]; rfl
    have e2 := opPair_idCoeff_shift F f hF hFc hf j 0 j
    rw [show j + j = 2 * j by ring] at e2
    simp only [iteratedDeriv_zero, zero_add] at e2
    rw [e1, e2]
    have hsq : ((-1 : ℝ) ^ j) * ((-1) ^ j * opPair idCoeff (iteratedDeriv j F) (iteratedDeriv j f)) =
        opPair idCoeff (iteratedDeriv j F) (iteratedDeriv j f) := by
      rw [← mul_assoc, ← mul_pow]; simp
    rw [hsq]
    have hDb : ∀ x, ‖idCoeff x‖ ≤ 1 := fun x => ContinuousLinearMap.norm_id_le
    have h1 := opPair_cs idCoeff 1 hDb F f hF hFc hf hfc j j
    simp only [one_mul] at h1
    refine h1.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
    · exact sq_le_lineSobolev hF hFc j j le_rfl
    · exact sq_le_lineSobolev hf hfc j j le_rfl
  -- remainder
  have hr : |∫ x, (starRingEnd ℂ (F x) * remainderOp j Cf f x).re| ≤ Cj * K * Real.sqrt NF * Real.sqrt Nf := by
    refine (hrem K hK Cf hCf hb F f hF hFc hf hfc).trans ?_
    have h1 := lineSobolev_mono F hF hFc j
    have h2 := lineSobolev_mono f hf hfc j
    have : 0 ≤ Cj * K := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) this) (Real.sqrt_le_sqrt h2)
      (Real.sqrt_nonneg _) (by positivity)
  -- mass
  have hm : |∫ x, (starRingEnd ℂ (F x) * ((M : ℂ) * f x)).re| ≤ M * Real.sqrt NF * Real.sqrt Nf := by
    have e1 : (∫ x, (starRingEnd ℂ (F x) * ((M : ℂ) * f x)).re) = M * opPair idCoeff F f := by
      rw [pairing_re_const_mul, integral_const_mul]; rfl
    rw [e1, abs_mul, abs_of_nonneg hM]
    have hDb : ∀ x, ‖idCoeff x‖ ≤ 1 := fun x => ContinuousLinearMap.norm_id_le
    have h1 := opPair_cs idCoeff 1 hDb F f hF hFc hf hfc 0 0
    simp only [one_mul, iteratedDeriv_zero] at h1
    have e0 := sq_le_lineSobolev hF hFc j 0 (by omega)
    have e0' := sq_le_lineSobolev hf hfc j 0 (by omega)
    simp only [iteratedDeriv_zero] at e0 e0'
    have : |opPair idCoeff F f| ≤ Real.sqrt NF * Real.sqrt Nf :=
      h1.trans (mul_le_mul (Real.sqrt_le_sqrt e0) (Real.sqrt_le_sqrt e0') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h5 := mul_le_mul_of_nonneg_left this hM
    linarith [h5]
  refine (abs_add_three _ _ _).trans ?_
  have hsum := add_le_add (add_le_add hp hr) hm
  refine hsum.trans (le_of_eq ?_)
  ring

#print axioms hiOperator_pairing_bound

/-- **`|⟨(A+M) f, F⟩| ≤ C K^j √y ‖F‖_{H^j}`** when `c ‖f‖²_{H^j} ≤ y`, `K ≥ 1`, `M ≤ 1 + C' K^j`
(coercivity of the modified energy `y`). -/
theorem hiOperator_pairing_bound_y (j : ℕ) (hj : 1 ≤ j) :
    ∃ Cj : ℝ, 0 < Cj ∧ ∀ c C' : ℝ, 0 < c → 0 ≤ C' → ∀ K : ℝ, 1 ≤ K → ∀ M : ℝ, 0 ≤ M → M ≤ 1 + C' * K ^ j →
      ∀ Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ, (∀ ν, ContDiff ℝ ∞ (Cf ν)) →
      (∀ ν, ν + 2 ≤ 2 * j → ∀ b, b ≤ j - 1 → ∀ x, ‖iteratedDeriv b (Cf ν) x‖ ≤ K) →
      ∀ F f : ℝ → ℂ, ContDiff ℝ ∞ F → HasCompactSupport F → ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ y : ℝ, c * lineSobolevNormSq j f ≤ y →
        |∫ x, (starRingEnd ℂ (F x) * (hiOperator j Cf f x + (M : ℂ) * f x)).re| ≤
          (Cj + 2 + C') / Real.sqrt c * K ^ j * Real.sqrt y * Real.sqrt (lineSobolevNormSq j F) := by
  obtain ⟨Cj, hCj, h⟩ := hiOperator_pairing_bound j hj
  refine ⟨Cj, hCj, fun c C' hc hC' K hK M hM hMb Cf hCf hb F f hF hFc hf hfc y hy => ?_⟩
  refine (h K (by linarith) M hM Cf hCf hb F f hF hFc hf hfc).trans ?_
  have hK0 : 0 < K := by linarith
  have hKj : K ≤ K ^ j := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ j := pow_le_pow_right₀ hK hj
  have hK1 : (1 : ℝ) ≤ K ^ j := one_le_pow₀ hK
  have hcoef : Cj * K + 1 + M ≤ (Cj + 2 + C') * K ^ j := by nlinarith [mul_le_mul_of_nonneg_left hKj hCj.le]
  have hNf : Real.sqrt (lineSobolevNormSq j f) ≤ Real.sqrt y / Real.sqrt c := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hc), ← Real.sqrt_mul (by
      unfold lineSobolevNormSq
      exact Finset.sum_nonneg fun m _ => integral_nonneg fun x => by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hNF : 0 ≤ Real.sqrt (lineSobolevNormSq j F) := Real.sqrt_nonneg _
  have hcoef0 : 0 ≤ (Cj + 2 + C') * K ^ j := by positivity
  calc (Cj * K + 1 + M) * Real.sqrt (lineSobolevNormSq j F) * Real.sqrt (lineSobolevNormSq j f)
      ≤ ((Cj + 2 + C') * K ^ j) * Real.sqrt (lineSobolevNormSq j F) * (Real.sqrt y / Real.sqrt c) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcoef hNF) hNf (Real.sqrt_nonneg _)
          (by positivity)
    _ = (Cj + 2 + C') / Real.sqrt c * K ^ j * Real.sqrt y * Real.sqrt (lineSobolevNormSq j F) := by ring

#print axioms hiOperator_pairing_bound_y

end NlsGge.InfiniteVolume.Hierarchy
