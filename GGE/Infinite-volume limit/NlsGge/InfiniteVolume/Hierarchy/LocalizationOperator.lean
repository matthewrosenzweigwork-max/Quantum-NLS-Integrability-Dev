import NlsGge.InfiniteVolume.Hierarchy.LocalizationSobolev

/-! CP7 HI-14 (static), operator level: the bound `|⟨R g, g⟩| ≤ C_j K ‖g‖²_{H^{j-1}}` for
`R g = ∑_{ν ≤ 2j-2} C_ν(x) g^{(ν)}` with real-linear matrix coefficients `C_ν : ℝ → ℂ →L[ℝ] ℂ` whose derivatives through
order `j-1` are bounded by `K`, for smooth compactly supported `g` (source: proof of `lemma:HI-14`, "integration by parts
gives `|⟨R_L g,g⟩| ≤ C_j K_L ‖g‖²_{H^{j-1}}`").  The real pairing is `⟨φ,ψ⟩ = Re ∫ φ̄ ψ`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

/-- `Re ∫ conj(φ) · D(x)(ψ)` for a real-linear matrix coefficient `D`. -/
def opPair (D : ℝ → ℂ →L[ℝ] ℂ) (φ ψ : ℝ → ℂ) : ℝ :=
  ∫ x, (starRingEnd ℂ (φ x) * D x (ψ x)).re

theorem iteratedDeriv_smooth {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n g) := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem iteratedDeriv_compact {g : ℝ → ℂ} (hc : HasCompactSupport g) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n g) := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

theorem opPair_ibp (D : ℝ → ℂ →L[ℝ] ℂ) (hD : ContDiff ℝ ∞ D) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (i l : ℕ) :
    opPair D (iteratedDeriv i g) (iteratedDeriv (l + 1) g) =
      -opPair (deriv D) (iteratedDeriv i g) (iteratedDeriv l g) -
        opPair D (iteratedDeriv (i + 1) g) (iteratedDeriv l g) := by
  set φ := iteratedDeriv i g with hφ
  set ψ := iteratedDeriv l g with hψ
  have hφs : ContDiff ℝ ∞ φ := iteratedDeriv_smooth hg i
  have hψs : ContDiff ℝ ∞ ψ := iteratedDeriv_smooth hg l
  have hφc : HasCompactSupport φ := iteratedDeriv_compact hc i
  have hψc : HasCompactSupport ψ := iteratedDeriv_compact hc l
  have hφd : ∀ x, HasDerivAt φ (iteratedDeriv (i + 1) g x) x := fun x => by
    have := ((hφs.differentiable (by simp)) x).hasDerivAt
    rwa [← iteratedDeriv_succ] at this
  have hψd : ∀ x, HasDerivAt ψ (iteratedDeriv (l + 1) g x) x := fun x => by
    have := ((hψs.differentiable (by simp)) x).hasDerivAt
    rwa [← iteratedDeriv_succ] at this
  have hDd : ∀ x, HasDerivAt D (deriv D x) x := fun x => ((hD.differentiable (by simp)) x).hasDerivAt
  set F : ℝ → ℝ := fun x => (starRingEnd ℂ (φ x) * D x (ψ x)).re with hF
  set F' : ℝ → ℝ := fun x =>
    (starRingEnd ℂ (iteratedDeriv (i + 1) g x) * D x (ψ x)).re +
    (starRingEnd ℂ (φ x) * deriv D x (ψ x)).re +
    (starRingEnd ℂ (φ x) * D x (iteratedDeriv (l + 1) g x)).re with hF'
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
  have hφ'c : Continuous (iteratedDeriv (i + 1) g) := (iteratedDeriv_smooth hg (i + 1)).continuous
  have hψ'c : Continuous (iteratedDeriv (l + 1) g) := (iteratedDeriv_smooth hg (l + 1)).continuous
  have hconj : ∀ {h : ℝ → ℂ}, Continuous h → Continuous (fun x => starRingEnd ℂ (h x)) :=
    fun hh => Complex.continuous_conj.comp hh
  have hFc : Continuous F := Complex.continuous_re.comp
    ((hconj hφs.continuous).mul (hDc.clm_apply hψs.continuous))
  have hF'c : Continuous F' :=
    ((Complex.continuous_re.comp ((hconj hφ'c).mul (hDc.clm_apply hψs.continuous))).add
      (Complex.continuous_re.comp ((hconj hφs.continuous).mul (hD'c.clm_apply hψs.continuous)))).add
      (Complex.continuous_re.comp ((hconj hφs.continuous).mul (hDc.clm_apply hψ'c)))
  have hK : IsCompact (tsupport φ ∪ tsupport (iteratedDeriv (i + 1) g)) :=
    hφc.union (iteratedDeriv_compact hc (i + 1))
  have hout : ∀ x, x ∉ tsupport φ ∪ tsupport (iteratedDeriv (i + 1) g) →
      φ x = 0 ∧ iteratedDeriv (i + 1) g x = 0 := fun x hx =>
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
  have hint1 : Integrable (fun x => (starRingEnd ℂ (iteratedDeriv (i + 1) g x) * D x (ψ x)).re) := by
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
  have hint3 : Integrable (fun x => (starRingEnd ℂ (φ x) * D x (iteratedDeriv (l + 1) g x)).re) := by
    refine Continuous.integrable_of_hasCompactSupport
      (Complex.continuous_re.comp ((hconj hφs.continuous).mul (hDc.clm_apply hψ'c))) ?_
    exact HasCompactSupport.intro hK fun x hx => by
      obtain ⟨h1, -⟩ := hout x hx
      simp [h1]
  have hsplit : ∫ x, F' x = opPair D (iteratedDeriv (i + 1) g) ψ + opPair (deriv D) φ ψ +
      opPair D φ (iteratedDeriv (l + 1) g) := by
    simp only [hF', opPair]
    rw [integral_add (f := fun x => (starRingEnd ℂ (iteratedDeriv (i + 1) g x) * D x (ψ x)).re +
      (starRingEnd ℂ (φ x) * deriv D x (ψ x)).re) (hint1.add hint2) hint3, integral_add hint1 hint2]
  rw [hsplit] at hzero
  linarith

theorem integrable_sqnorm_iter {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (m : ℕ) :
    Integrable (fun x => ‖iteratedDeriv m g x‖ ^ 2) := by
  refine Continuous.integrable_of_hasCompactSupport
    ((iteratedDeriv_smooth hg m).continuous.norm.pow 2) ?_
  exact (iteratedDeriv_compact hc m).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)

theorem opPair_le (D : ℝ → ℂ →L[ℝ] ℂ) (K : ℝ) (hDb : ∀ x, ‖D x‖ ≤ K) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (i l : ℕ) :
    |opPair D (iteratedDeriv i g) (iteratedDeriv l g)| ≤
      K * ((∫ x, ‖iteratedDeriv i g x‖ ^ 2) + (∫ x, ‖iteratedDeriv l g x‖ ^ 2)) / 2 := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hDb 0)
  unfold opPair
  refine (abs_integral_le_integral_abs).trans ?_
  have hint := ((integrable_sqnorm_iter hg hc i).add (integrable_sqnorm_iter hg hc l)).const_mul (K / 2)
  have : K * ((∫ x, ‖iteratedDeriv i g x‖ ^ 2) + (∫ x, ‖iteratedDeriv l g x‖ ^ 2)) / 2 =
      ∫ x, K / 2 * (‖iteratedDeriv i g x‖ ^ 2 + ‖iteratedDeriv l g x‖ ^ 2) := by
    rw [integral_const_mul, integral_add (integrable_sqnorm_iter hg hc i) (integrable_sqnorm_iter hg hc l)]
    ring
  rw [this]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _) hint
    (Filter.Eventually.of_forall fun x => ?_)
  set a := iteratedDeriv i g x
  set b := iteratedDeriv l g x
  have h1 : |(starRingEnd ℂ a * D x b).re| ≤ ‖a‖ * (K * ‖b‖) := by
    calc |(starRingEnd ℂ a * D x b).re| ≤ ‖starRingEnd ℂ a * D x b‖ := Complex.abs_re_le_norm _
      _ = ‖a‖ * ‖D x b‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖a‖ * (K * ‖b‖) := mul_le_mul_of_nonneg_left
          (((D x).le_opNorm b).trans (mul_le_mul_of_nonneg_right (hDb x) (norm_nonneg _))) (norm_nonneg _)
  have h2 : ‖a‖ * (K * ‖b‖) ≤ K / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), mul_nonneg hK (sq_nonneg (‖a‖ - ‖b‖))]
  exact h1.trans h2

theorem sq_le_lineSobolev {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (k m : ℕ) (hm : m ≤ k) :
    ∫ x, ‖iteratedDeriv m g x‖ ^ 2 ≤ CP7HI14Probe.lineSobolevNormSq k g := by
  unfold CP7HI14Probe.lineSobolevNormSq
  exact Finset.single_le_sum (f := fun m => ∫ x, ‖iteratedDeriv m g x‖ ^ 2)
    (fun m _ => integral_nonneg fun x => by positivity) (Finset.mem_range.mpr (by omega))

theorem opPair_iter (j : ℕ) (hj : 1 ≤ j) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (K : ℝ) (hK : 0 ≤ K) :
    ∀ s : ℕ, ∀ D : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ D → (∀ b, b ≤ s → ∀ x, ‖iteratedDeriv b D x‖ ≤ K) →
      ∀ i : ℕ, i + s ≤ j - 1 →
        |opPair D (iteratedDeriv i g) (iteratedDeriv (j - 1 + s) g)| ≤
          2 ^ s * K * CP7HI14Probe.lineSobolevNormSq (j - 1) g := by
  intro s
  induction s with
  | zero =>
    intro D hD hb i hi
    have hDb : ∀ x, ‖D x‖ ≤ K := fun x => by simpa using hb 0 le_rfl x
    refine (opPair_le D K hDb g hg hc i (j - 1 + 0)).trans ?_
    have h1 := sq_le_lineSobolev hg hc (j - 1) i (by omega)
    have h2 := sq_le_lineSobolev hg hc (j - 1) (j - 1 + 0) (by omega)
    simp only [pow_zero, one_mul]
    nlinarith
  | succ s ih =>
    intro D hD hb i hi
    have hibp := opPair_ibp D hD g hg hc i (j - 1 + s)
    have hD' : ContDiff ℝ ∞ (deriv D) := (contDiff_infty_iff_deriv.mp hD).2
    have hb' : ∀ b, b ≤ s → ∀ x, ‖iteratedDeriv b (deriv D) x‖ ≤ K := fun b hbs x => by
      rw [← iteratedDeriv_succ']; exact hb (b + 1) (by omega) x
    have e1 := ih (deriv D) hD' hb' i (by omega)
    have e2 := ih D hD (fun b hbs x => hb b (by omega) x) (i + 1) (by omega)
    rw [show j - 1 + (s + 1) = j - 1 + s + 1 by ring, hibp]
    calc |-opPair (deriv D) (iteratedDeriv i g) (iteratedDeriv (j - 1 + s) g) -
          opPair D (iteratedDeriv (i + 1) g) (iteratedDeriv (j - 1 + s) g)|
        ≤ |opPair (deriv D) (iteratedDeriv i g) (iteratedDeriv (j - 1 + s) g)| +
          |opPair D (iteratedDeriv (i + 1) g) (iteratedDeriv (j - 1 + s) g)| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_neg]
      _ ≤ 2 ^ s * K * CP7HI14Probe.lineSobolevNormSq (j - 1) g + 2 ^ s * K * CP7HI14Probe.lineSobolevNormSq (j - 1) g :=
          add_le_add e1 e2
      _ = 2 ^ (s + 1) * K * CP7HI14Probe.lineSobolevNormSq (j - 1) g := by ring

/-- The lower-order part `R g = ∑_{ν ≤ 2j-2} C_ν(x) g^{(ν)}` of `A_L` (real-linear matrix coefficients `C_ν`). -/
def remainderOp (j : ℕ) (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ ν ∈ Finset.range (2 * j - 1), Cf ν x (iteratedDeriv ν g x)

/-- **`|⟨R_L g, g⟩| ≤ C_j K_L ‖g‖²_{H^{j-1}}`** (HI-14 proof, integration by parts).  `K` bounds the coefficients and
their derivatives through order `j-1`; `⟨R g, g⟩ = Re ∫ conj(g) · R g`.  `C_j` depends only on `j`. -/
theorem remainder_pairing_bound (j : ℕ) (hj : 1 ≤ j) :
    ∃ Cj : ℝ, 0 < Cj ∧ ∀ K : ℝ, 0 ≤ K → ∀ Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ,
      (∀ ν, ContDiff ℝ ∞ (Cf ν)) →
      (∀ ν, ν + 2 ≤ 2 * j → ∀ b, b ≤ j - 1 → ∀ x, ‖iteratedDeriv b (Cf ν) x‖ ≤ K) →
      ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
        |∫ x, (starRingEnd ℂ (g x) * remainderOp j Cf g x).re| ≤
          Cj * K * CP7HI14Probe.lineSobolevNormSq (j - 1) g := by
  refine ⟨((2 * j - 1 : ℕ) : ℝ) * 2 ^ (j - 1), by
    have : (1 : ℝ) ≤ ((2 * j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * j - 1)
    positivity, fun K hK Cf hCf hb g hg hc => ?_⟩
  set N := CP7HI14Probe.lineSobolevNormSq (j - 1) g with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun m _ => integral_nonneg fun x => by positivity
  -- integrability of each term
  have hterm : ∀ ν ∈ Finset.range (2 * j - 1),
      Integrable (fun x => (starRingEnd ℂ (g x) * Cf ν x (iteratedDeriv ν g x)).re) := by
    intro ν _
    have h0 := hg
    refine Continuous.integrable_of_hasCompactSupport
      (Complex.continuous_re.comp ((Complex.continuous_conj.comp hg.continuous).mul
        ((hCf ν).continuous.clm_apply (iteratedDeriv_smooth hg ν).continuous))) ?_
    exact HasCompactSupport.intro hc fun x hx => by
      have : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [this]
  have hsum : ∫ x, (starRingEnd ℂ (g x) * remainderOp j Cf g x).re =
      ∑ ν ∈ Finset.range (2 * j - 1), opPair (Cf ν) g (iteratedDeriv ν g) := by
    unfold remainderOp opPair
    rw [← integral_finset_sum _ hterm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.mul_sum, Complex.re_sum]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_le : ∀ ν ∈ Finset.range (2 * j - 1),
      |opPair (Cf ν) g (iteratedDeriv ν g)| ≤ 2 ^ (j - 1) * K * N := by
    intro ν hν
    have hν' : ν + 2 ≤ 2 * j := by have := Finset.mem_range.mp hν; omega
    have hbν := hb ν hν'
    have hg0 : g = iteratedDeriv 0 g := by simp
    have hDb : ∀ x, ‖Cf ν x‖ ≤ K := fun x => by simpa using hbν 0 (by omega) x
    by_cases hlow : ν ≤ j - 1
    · have h1 := opPair_le (Cf ν) K hDb g hg hc 0 ν
      rw [← hg0] at h1
      have e0 := sq_le_lineSobolev hg hc (j - 1) 0 (by omega)
      have e1 := sq_le_lineSobolev hg hc (j - 1) ν hlow
      simp only [iteratedDeriv_zero] at e0 h1
      have hp : (1 : ℝ) ≤ 2 ^ (j - 1) := one_le_pow₀ (by norm_num)
      have : K * ((∫ x, ‖g x‖ ^ 2) + (∫ x, ‖iteratedDeriv ν g x‖ ^ 2)) / 2 ≤ K * N := by nlinarith
      calc _ ≤ _ := by simpa [iteratedDeriv_zero] using h1
        _ ≤ K * N := this
        _ ≤ 2 ^ (j - 1) * K * N := by nlinarith [mul_nonneg hK hN0]
    · set s := ν - (j - 1) with hs
      have hsj : s ≤ j - 1 := by omega
      have h := opPair_iter j hj g hg hc K hK s (Cf ν) (hCf ν)
        (fun b hbs x => hbν b (by omega) x) 0 (by omega)
      have hνe : j - 1 + s = ν := by omega
      rw [hνe] at h
      simp only [iteratedDeriv_zero] at h
      refine h.trans ?_
      have : (2 : ℝ) ^ s ≤ 2 ^ (j - 1) := pow_le_pow_right₀ (by norm_num) hsj
      nlinarith [mul_nonneg hK hN0]
  calc ∑ ν ∈ Finset.range (2 * j - 1), |opPair (Cf ν) g (iteratedDeriv ν g)|
      ≤ ∑ ν ∈ Finset.range (2 * j - 1), 2 ^ (j - 1) * K * N := Finset.sum_le_sum hterm_le
    _ = ((2 * j - 1 : ℕ) : ℝ) * 2 ^ (j - 1) * K * N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring


#print axioms remainder_pairing_bound

end NlsGge.InfiniteVolume.Hierarchy
