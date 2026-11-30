import NlsGge.InfiniteVolume.Nls.Difference.Terms

set_option autoImplicit false

/-!
# NS-19, part D: the inequality `(D01-difference)` at every time with finite window energy

Source: `proof:NS-19`.  All constants are fixed from `p, a, m` and the Gevrey data of the one
cutoff `χ`, before the paths, the radius and the time.
-/

namespace NlsGge.InfiniteVolume.Nls.Difference

open MeasureTheory Set Complex NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy
open NlsGge.InfiniteVolume.Nls
open scoped ContDiff ComplexConjugate ENNReal

set_option maxHeartbeats 1000000 in
theorem fixed_time_bound (p a : ℝ) (hp : 4 ≤ p) (ha : 0 ≤ a) (m : ℕ) {χ : ℝ → ℝ} {C0 : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : ∀ x, x ∉ Icc (-2 : ℝ) 2 → χ x = 0)
    (hχ1 : ∀ x ∈ Icc (-1 : ℝ) 1, χ x = 1) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hC01 : 1 ≤ C0)
    (hG : NlsGge.InfiniteVolume.Analysis.GevreyBound (3 / 2) C0 χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : SmoothNlsPath, IsSolution u → IsSolution v →
      ∀ R : ℝ, 2 ≤ R → ∀ t : ℝ,
        let E := ∫⁻ x in Icc (-2 * R ^ 2) (2 * R ^ 2),
          (energy p a 1 (evaluate t u) x + energy p a 1 (evaluate t v) x)
        let y := fun s : ℝ => ∫ x : ℝ,
          ‖((Real.exp (-Real.sqrt (1 + (x / R) ^ 2) / 2) * χ (x / R ^ 2) : ℝ) : ℂ) *
            (u.toFun (s, x) - v.toFun (s, x))‖ ^ 2
        E < ⊤ →
        |deriv y t| ≤
          C / R * y t * (1 + E.toReal ^ (p / (2 * (p - 2))) +
            (max 0 (Real.log (1 / y t))) ^ (p / 2)) +
          C * E.toReal ^ (1 / ((m : ℝ) + 1)) * y t +
          C * R ^ (-2 : ℤ) * Real.exp (-R) * E.toReal := by
  have hp2 : 0 < p - 2 := by linarith
  obtain ⟨C10, hC10, h10⟩ := local_factorial_norm_log_bound p a hp ha
  obtain ⟨CA, hCA, hAmp⟩ := amplitude_le_fixed_positive_grades p a hp ha m
  obtain ⟨C17, hC17, h17⟩ := factorial_log_derivative_interpolation p a hp ha
  have hC0 : 0 ≤ C0 := by linarith
  have hA0 : 0 ≤ 2 * max 4 C0 := by
    have : (0 : ℝ) ≤ max 4 C0 := le_trans (by norm_num) (le_max_left _ _)
    linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      S = ∑' k : ℕ, (2 * max 4 C0) ^ k / (k.factorial : ℝ) ^ (p / 2 - 3 / 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact tsum_nonneg fun k => by positivity
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = max 1 (2 * (C0 * S)) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K1 := hK1def ▸ le_max_left _ _
  have hK1' : 2 * (C0 * S) ≤ K1 := hK1def ▸ le_max_right _ _
  have hlogK1 : 0 ≤ Real.log K1 := Real.log_nonneg hK1
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 1 + Real.log K1 + C10 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hBdef]; linarith
  have hBC : C10 ≤ B := by rw [hBdef]; linarith
  have hP0 : 0 ≤ p / 2 := by linarith
  have hw0 := RiccatiInverse.wR_pos (p := p) (a := a) one_pos 0
  have hw1 := RiccatiInverse.wR_pos (p := p) (a := a) one_pos 1
  obtain ⟨ce, hcedef⟩ : ∃ ce : ℝ,
      ce = 1 / RiccatiInverse.wR p a 1 0 + 1 / RiccatiInverse.wR p a 1 1 := ⟨_, rfl⟩
  have hce0 : 0 ≤ ce := by rw [hcedef]; positivity
  obtain ⟨C1, hC1def⟩ : ∃ C1 : ℝ, C1 = 2 * C17 * B ^ (p / 2) * 3 ^ (p / 2) := ⟨_, rfl⟩
  have hB0' : 0 < B := by linarith
  have hC1 : 0 < C1 := by
    rw [hC1def]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hC17) (Real.rpow_pos_of_pos hB0' _))
      (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C1 (max (4 * CA) (4 * C0 ^ 2 * ce)) := ⟨_, rfl⟩
  have hCC1 : C1 ≤ C := hCdef ▸ le_max_left _ _
  have hCA4 : 4 * CA ≤ C := hCdef ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hCe : 4 * C0 ^ 2 * ce ≤ C := hCdef ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, lt_of_lt_of_le hC1 hCC1, ?_⟩
  intro u v hu hv R hR t E y hE
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR2 : 0 < R ^ 2 := by positivity
  -- the spatial window `[-2R², 2R²]`
  have hIcc : Icc (-2 * R ^ 2) (2 * R ^ 2) = Icc (-(2 * R ^ 2)) (2 * R ^ 2) := by rw [neg_mul]
  have hI0v : (1 : ℝ≥0∞) ≤ volume (Icc (-(2 * R ^ 2)) (2 * R ^ 2)) := by
    rw [Real.volume_Icc, ENNReal.one_le_ofReal]; nlinarith
  have hEeq : E = ∫⁻ x in Icc (-(2 * R ^ 2)) (2 * R ^ 2),
      (energy p a 1 (evaluate t u) x + energy p a 1 (evaluate t v) x) := by
    show (∫⁻ x in Icc (-2 * R ^ 2) (2 * R ^ 2), _) = _
    rw [hIcc]
  have hEu : (∫⁻ x in Icc (-(2 * R ^ 2)) (2 * R ^ 2), energy p a 1 (evaluate t u) x) ≤ E := by
    rw [hEeq]; exact lintegral_mono fun x => le_self_add
  have hEv : (∫⁻ x in Icc (-(2 * R ^ 2)) (2 * R ^ 2), energy p a 1 (evaluate t v) x) ≤ E := by
    rw [hEeq]; exact lintegral_mono fun x => le_add_self
  have hEu' := lt_of_le_of_lt hEu hE
  have hEv' := lt_of_le_of_lt hEv hE
  have hEr0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
  have hEur := ENNReal.toReal_mono hE.ne hEu
  have hEvr := ENNReal.toReal_mono hE.ne hEv
  -- the cutoffs
  have ha' : ContDiff ℝ ∞ (cutoffEnvelope R) := cutoffEnvelope_contDiff R
  have hχR : ContDiff ℝ ∞ (scaledCutoff χ R) := scaledCutoff_contDiff hχ R
  have hapos : ∀ x, 0 < cutoffEnvelope R x := fun x => Real.exp_pos _
  have hχR1 : ∀ x, |scaledCutoff χ R x| ≤ 1 := fun x => by
    show |χ (x / R ^ 2)| ≤ 1
    rw [abs_of_nonneg (hχ01 _).1]; exact (hχ01 _).2
  have hχRv := scaledCutoff_vanish hχs hR0
  have hη : ContDiff ℝ ∞ (fun x => cutoffEnvelope R x * scaledCutoff χ R x) := ha'.mul hχR
  have hηv : ∀ x, x ∉ Icc (-(2 * R ^ 2)) (2 * R ^ 2) →
      cutoffEnvelope R x * scaledCutoff χ R x = 0 := fun x hx => by rw [hχRv x hx, mul_zero]
  have hflux := deriv_flux_bound hu hv ha' hχR hapos hχR1 hχRv t
  have hU : ContDiff ℝ ∞ (fun y => u.toFun (t, y)) :=
    u.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hV : ContDiff ℝ ∞ (fun y => v.toFun (t, y)) :=
    v.contDiff.comp (contDiff_const.prodMk contDiff_id)
  -- the localized difference as a field of finite factorial norm (NS-10, difference, NS-16)
  obtain ⟨hfinU, hlogU⟩ := h10 _ measurableSet_Icc ordConnected_Icc hI0v (evaluate t u) hEu'
  obtain ⟨hfinV, hlogV⟩ := h10 _ measurableSet_Icc ordConnected_Icc hI0v (evaluate t v) hEv'
  let W : SmoothLocal := SmoothField.ofContDiff (fun y => u.toFun (t, y) - v.toFun (t, y))
    (hU.sub hV)
  obtain ⟨hfinW, hNW⟩ := factorialDerivativeNorm_sub_le p a 1 (Icc (-(2 * R ^ 2)) (2 * R ^ 2))
    (evaluate t u) (evaluate t v) W rfl hfinU hfinV
  have hgev : ∀ k x, |iteratedDeriv k (fun x => cutoffEnvelope R x * scaledCutoff χ R x) x| ≤
      C0 * (2 * max 4 C0) ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ) :=
    fun k x => (three_gevrey hχ hG hC01 hR1 k x).2.2
  have hsupp : Function.support (fun x => cutoffEnvelope R x * scaledCutoff χ R x) ⊆
      Icc (-(2 * R ^ 2)) (2 * R ^ 2) := fun x hx => by
    by_contra hn; exact hx (hηv x hn)
  obtain ⟨hfin, hmul⟩ := (multiplier_part hp ha _ hη C0 (2 * max 4 C0) (3 / 2) hC0 hA0
    (by linarith) hgev).2 _ measurableSet_Icc ordConnected_Icc hsupp ⟨W, hfinW⟩
  let f : FiniteDerivativeNorm p a 1 Set.univ := ⟨multiplyField _ hη W, hfin⟩
  have hfeq : f.val.toFun = fun x => ((cutoffEnvelope R x * scaledCutoff χ R x : ℝ) : ℂ) *
      (u.toFun (t, x) - v.toFun (t, x)) := rfl
  have hfcs : HasCompactSupport f.val.toFun := by
    rw [hfeq]
    exact HasCompactSupport.intro (isCompact_Icc (a := -(2 * R ^ 2)) (b := 2 * R ^ 2))
      (fun x hx => by simp [hηv x hx])
  have hfmem : MemLp f.val.toFun 2 volume := by
    simpa using memLp_iteratedDeriv_two f.val hfcs 0
  have hf'mem : MemLp (deriv f.val.toFun) 2 volume := by
    simpa using memLp_iteratedDeriv_two f.val hfcs 1
  have hfc : ContDiff ℝ ∞ f.val.toFun := smoothLocal_contDiff' f.val
  have hfint : Integrable (fun x => ‖f.val.toFun x‖ * ‖deriv f.val.toFun x‖) := by
    refine integrable_of_vanish (K := 2 * R ^ 2)
      (hfc.continuous.norm.mul (hfc.deriv' : ContDiff ℝ ∞ (deriv f.val.toFun)).continuous.norm)
      (fun x hx => ?_)
    have : f.val.toFun x = 0 := by rw [hfeq]; simp [hηv x hx]
    simp [this]
  have hy : y t = lpNorm f.val.toFun 2 volume ^ 2 := by rw [lpNorm_two_sq _ hfmem]; rfl
  have hd0 : 0 ≤ lpNorm f.val.toFun 2 volume := lpNorm_nonneg
  have hy0 : 0 ≤ y t := by rw [hy]; positivity
  -- (iv) the logarithmic chain NS-10 → NS-16 → NS-17
  have hexp : 0 ≤ 1 / (p - 2) := (one_div_pos.mpr hp2).le
  have hl0' : 0 ≤ max 0 (Real.log (1 / y t)) := le_max_left _ _
  have hT1' : lpNorm f.val.toFun 2 volume * lpNorm (deriv f.val.toFun) 2 volume ≤
      C17 * B ^ (p / 2) * 3 ^ (p / 2) * (y t * (1 + E.toReal ^ (p / (2 * (p - 2))) +
        (max 0 (Real.log (1 / y t))) ^ (p / 2))) := by
    have hZ : 0 ≤ 1 + E.toReal ^ (p / (2 * (p - 2))) +
        (max 0 (Real.log (1 / y t))) ^ (p / 2) := by
      have := Real.rpow_nonneg hl0' (p / 2)
      have := Real.rpow_nonneg hEr0 (p / (2 * (p - 2)))
      linarith
    have hB0 : 0 < B := by linarith
    rcases hd0.eq_or_lt with hd | hd
    · rw [← hd, zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg hC17.le (Real.rpow_nonneg hB0.le _))
        (Real.rpow_nonneg (by norm_num) _)) (mul_nonneg hy0 hZ)
    set d := lpNorm f.val.toFun 2 volume with hd_def
    have h17a := (h17 f hfcs).1 d hd (ofReal_lpNorm hfmem)
    have hdM : d ≤ factorialDerivativeNorm p a 1 Set.univ f := factorialNorm_ge_lpNorm p a f hfcs
    have hNU0 : 0 ≤ factorialDerivativeNorm p a 1 _ ⟨evaluate t u, hfinU⟩ := Real.sqrt_nonneg _
    have hNV0 : 0 ≤ factorialDerivativeNorm p a 1 _ ⟨evaluate t v, hfinV⟩ := Real.sqrt_nonneg _
    set L := max (max 0 (Real.log (factorialDerivativeNorm p a 1 _ ⟨evaluate t u, hfinU⟩)))
      (max 0 (Real.log (factorialDerivativeNorm p a 1 _ ⟨evaluate t v, hfinV⟩))) with hL_def
    have hM : factorialDerivativeNorm p a 1 Set.univ f ≤ K1 * Real.exp L := by
      have hmx : max (factorialDerivativeNorm p a 1 _ ⟨evaluate t u, hfinU⟩)
          (factorialDerivativeNorm p a 1 _ ⟨evaluate t v, hfinV⟩) ≤ Real.exp L :=
        max_le ((le_exp_max_log hNU0).trans (Real.exp_le_exp.mpr (le_max_left _ _)))
          ((le_exp_max_log hNV0).trans (Real.exp_le_exp.mpr (le_max_right _ _)))
      have hS' : (∑' k : ℕ, (2 * max 4 C0) ^ k / (k.factorial : ℝ) ^ (p / 2 - 3 / 2)) = S :=
        hS.symm
      calc factorialDerivativeNorm p a 1 Set.univ f
          ≤ C0 * (∑' k : ℕ, (2 * max 4 C0) ^ k / (k.factorial : ℝ) ^ (p / 2 - 3 / 2)) *
              factorialDerivativeNorm p a 1 _ ⟨W, hfinW⟩ := hmul
        _ ≤ C0 * S * (2 * Real.exp L) := by
            rw [hS']
            gcongr
            exact hNW.trans (by gcongr)
        _ = 2 * (C0 * S) * Real.exp L := by ring
        _ ≤ K1 * Real.exp L := by gcongr
    have hlogs := log_ratio_bound hd hdM hK1 hM
    have hd2 : d ^ 2 = y t := hy.symm
    rw [hd2] at hlogs
    have hLu : max 0 (Real.log (factorialDerivativeNorm p a 1 _ ⟨evaluate t u, hfinU⟩)) ≤
        C10 * (1 + E.toReal ^ (1 / (p - 2))) :=
      hlogU.trans (mul_le_mul_of_nonneg_left
        (by linarith only [Real.rpow_le_rpow ENNReal.toReal_nonneg hEur hexp]) hC10.le)
    have hLv : max 0 (Real.log (factorialDerivativeNorm p a 1 _ ⟨evaluate t v, hfinV⟩)) ≤
        C10 * (1 + E.toReal ^ (1 / (p - 2))) :=
      hlogV.trans (mul_le_mul_of_nonneg_left
        (by linarith only [Real.rpow_le_rpow ENNReal.toReal_nonneg hEvr hexp]) hC10.le)
    have hL : L ≤ C10 * (1 + E.toReal ^ (1 / (p - 2))) := max_le hLu hLv
    set s := E.toReal ^ (1 / (p - 2)) with hs_def
    set l := max 0 (Real.log (1 / y t)) with hl_def
    have hs0 : 0 ≤ s := Real.rpow_nonneg hEr0 _
    have hl0 : 0 ≤ l := le_max_left _ _
    have hX : 1 + Real.log (factorialDerivativeNorm p a 1 Set.univ f / d) ≤ B * (1 + s + l) := by
      have h2 : C10 * s ≤ B * s := mul_le_mul_of_nonneg_right hBC hs0
      have h3 : l / 2 ≤ B * l := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ B by linarith only [hB1]) hl0
        linarith only [this]
      calc 1 + Real.log (factorialDerivativeNorm p a 1 Set.univ f / d)
          ≤ 1 + Real.log K1 + L + l / 2 := hlogs.2
        _ ≤ 1 + Real.log K1 + C10 * (1 + s) + l / 2 := by linarith only [hL]
        _ = B + C10 * s + l / 2 := by rw [hBdef]; ring
        _ ≤ B + B * s + B * l := by linarith only [h2, h3]
        _ = B * (1 + s + l) := by ring
    have hsP : s ^ (p / 2) = E.toReal ^ (p / (2 * (p - 2))) := by
      rw [hs_def, ← Real.rpow_mul hEr0]
      congr 1
      rw [div_mul_div_comm, one_mul, mul_comm (p - 2) 2]
    have hXP : (1 + Real.log (factorialDerivativeNorm p a 1 Set.univ f / d)) ^ (p / 2) ≤
        B ^ (p / 2) * 3 ^ (p / 2) * (1 + E.toReal ^ (p / (2 * (p - 2))) + l ^ (p / 2)) := by
      calc (1 + Real.log (factorialDerivativeNorm p a 1 Set.univ f / d)) ^ (p / 2)
          ≤ (B * (1 + s + l)) ^ (p / 2) := Real.rpow_le_rpow hlogs.1 hX hP0
        _ = B ^ (p / 2) * (1 + s + l) ^ (p / 2) := Real.mul_rpow hB0.le (by positivity)
        _ ≤ B ^ (p / 2) * (3 ^ (p / 2) * (1 + s ^ (p / 2) + l ^ (p / 2))) := by
            gcongr; exact three_rpow_bound hP0 hs0 hl0
        _ = B ^ (p / 2) * 3 ^ (p / 2) * (1 + E.toReal ^ (p / (2 * (p - 2))) + l ^ (p / 2)) := by
            rw [hsP]; ring
    have hder2 : lpNorm (deriv f.val.toFun) 2 volume ≤
        C17 * d * (1 + Real.log (factorialDerivativeNorm p a 1 Set.univ f / d)) ^ (p / 2) :=
      ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (mul_nonneg hC17.le hd0) (Real.rpow_nonneg hlogs.1 _)) h17a
    calc d * lpNorm (deriv f.val.toFun) 2 volume
        ≤ d * (C17 * d * (1 + Real.log (factorialDerivativeNorm p a 1 Set.univ f / d)) ^ (p / 2)) :=
          by gcongr
      _ = C17 * d ^ 2 * (1 + Real.log (factorialDerivativeNorm p a 1 Set.univ f / d)) ^ (p / 2) :=
          by ring
      _ ≤ C17 * d ^ 2 * (B ^ (p / 2) * 3 ^ (p / 2) *
            (1 + E.toReal ^ (p / (2 * (p - 2))) + l ^ (p / 2))) := by gcongr
      _ = C17 * B ^ (p / 2) * 3 ^ (p / 2) * (y t * (1 + E.toReal ^ (p / (2 * (p - 2))) +
            l ^ (p / 2))) := by rw [hd2]; ring
  -- (i) the `a'`-flux
  have hT1 := term_one_bound (a := cutoffEnvelope R) hR0 (fun x => log_deriv_bound hR0 x) hfmem
    hf'mem hfint
  -- (ii) the `χ'`-flux
  have hT2 := term_two_bound (a := cutoffEnvelope R) (χ := scaledCutoff χ R)
    (κ := 4 * Real.exp (-R) * (C0 ^ 2 * (R ^ 2)⁻¹)) (K := 2 * R ^ 2) hU hV (by positivity)
    (fun x hx => deriv_eq_zero_of_vanish hχRv hx) (fun x hx => by
      have h1 := envelope_sq_le hR0 (deriv_scaledCutoff_support hχ1 hR0 hx)
      have h2 := deriv_scaledCutoff_bound hχ hG hC0 hR0 x
      calc 4 * cutoffEnvelope R x ^ 2 * |deriv (scaledCutoff χ R) x|
          ≤ 4 * Real.exp (-R) * (C0 ^ 2 * (R ^ 2)⁻¹) := by gcongr)
  have hwin : ∫ x in Icc (-(2 * R ^ 2)) (2 * R ^ 2), (‖u.toFun (t, x)‖ ^ 2 + ‖v.toFun (t, x)‖ ^ 2 +
      ‖deriv (fun y => u.toFun (t, y)) x‖ ^ 2 + ‖deriv (fun y => v.toFun (t, y)) x‖ ^ 2) ≤
      ce * E.toReal := by
    rw [hEeq]
    refine setIntegral_le_window ?_ (fun x => by positivity) hce0 (fun x _ => ?_)
      (by rw [← hEeq]; exact hE)
    · have hdU : Continuous (deriv (fun y => u.toFun (t, y))) :=
        (hU.deriv' : ContDiff ℝ ∞ _).continuous
      have hdV : Continuous (deriv (fun y => v.toFun (t, y))) :=
        (hV.deriv' : ContDiff ℝ ∞ _).continuous
      exact ((hU.continuous.norm.pow 2).add (hV.continuous.norm.pow 2)).add
        (hdU.norm.pow 2) |>.add (hdV.norm.pow 2)
    · beta_reduce
      have e0u := ofReal_sq_le_energy p a (evaluate t u) x
      have e0v := ofReal_sq_le_energy p a (evaluate t v) x
      have e1u := ofReal_deriv_sq_le_energy p a (evaluate t u) x
      have e1v := ofReal_deriv_sq_le_energy p a (evaluate t v) x
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), hcedef,
        ENNReal.ofReal_add (one_div_pos.mpr hw0).le (one_div_pos.mpr hw1).le]
      calc ENNReal.ofReal (‖u.toFun (t, x)‖ ^ 2) + ENNReal.ofReal (‖v.toFun (t, x)‖ ^ 2) +
            ENNReal.ofReal (‖deriv (fun y => u.toFun (t, y)) x‖ ^ 2) +
            ENNReal.ofReal (‖deriv (fun y => v.toFun (t, y)) x‖ ^ 2)
          ≤ ENNReal.ofReal (1 / RiccatiInverse.wR p a 1 0) * energy p a 1 (evaluate t u) x +
            ENNReal.ofReal (1 / RiccatiInverse.wR p a 1 0) * energy p a 1 (evaluate t v) x +
            ENNReal.ofReal (1 / RiccatiInverse.wR p a 1 1) * energy p a 1 (evaluate t u) x +
            ENNReal.ofReal (1 / RiccatiInverse.wR p a 1 1) * energy p a 1 (evaluate t v) x :=
            add_le_add (add_le_add (add_le_add e0u e0v) e1u) e1v
        _ = (ENNReal.ofReal (1 / RiccatiInverse.wR p a 1 0) +
              ENNReal.ofReal (1 / RiccatiInverse.wR p a 1 1)) *
            (energy p a 1 (evaluate t u) x + energy p a 1 (evaluate t v) x) := by ring
  -- (iii) the conjugate cubic term, with NS-18 on the window
  have hamp : ∀ x ∈ Icc (-(2 * R ^ 2)) (2 * R ^ 2), ‖u.toFun (t, x)‖ * ‖v.toFun (t, x)‖ ≤
      CA * E.toReal ^ (1 / ((m : ℝ) + 1)) := by
    intro x hx
    have hu2 := hAmp _ measurableSet_Icc ordConnected_Icc hI0v (evaluate t u) hEu' x hx
    have hv2 := hAmp _ measurableSet_Icc ordConnected_Icc hI0v (evaluate t v) hEv' x hx
    have hm0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    have hu3 : ‖u.toFun (t, x)‖ ^ 2 ≤ CA * E.toReal ^ (1 / ((m : ℝ) + 1)) :=
      hu2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hEur hm0) hCA.le)
    have hv3 : ‖v.toFun (t, x)‖ ^ 2 ≤ CA * E.toReal ^ (1 / ((m : ℝ) + 1)) :=
      hv2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hEvr hm0) hCA.le)
    nlinarith [sq_nonneg (‖u.toFun (t, x)‖ - ‖v.toFun (t, x)‖)]
  have hyint : Integrable (fun x => ‖((cutoffEnvelope R x * scaledCutoff χ R x : ℝ) : ℂ) *
      (u.toFun (t, x) - v.toFun (t, x))‖ ^ 2) := by
    refine integrable_of_vanish (K := 2 * R ^ 2) ?_ (fun x hx => by simp [hηv x hx])
    exact ((Complex.continuous_ofReal.comp hη.continuous).mul (hU.continuous.sub hV.continuous)).norm.pow 2
  have hT3 := term_three_bound (η := fun x => cutoffEnvelope R x * scaledCutoff χ R x)
    (K := 2 * R ^ 2) (by positivity) hηv hamp hyint
  -- assembly
  have hT2' := hT2.trans (mul_le_mul_of_nonneg_left hwin (by positivity))
  have hRz : R ^ (-2 : ℤ) = (R ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have hZ0 : 0 ≤ 1 + E.toReal ^ (p / (2 * (p - 2))) + (max 0 (Real.log (1 / y t))) ^ (p / 2) := by
    have := Real.rpow_nonneg hl0' (p / 2)
    have := Real.rpow_nonneg hEr0 (p / (2 * (p - 2)))
    linarith
  have hEd0 : 0 ≤ E.toReal ^ (1 / ((m : ℝ) + 1)) := Real.rpow_nonneg hEr0 _
  have hA1 : 2 / R * (lpNorm f.val.toFun 2 volume * lpNorm (deriv f.val.toFun) 2 volume) ≤
      C / R * y t * (1 + E.toReal ^ (p / (2 * (p - 2))) +
        (max 0 (Real.log (1 / y t))) ^ (p / 2)) := by
    calc 2 / R * (lpNorm f.val.toFun 2 volume * lpNorm (deriv f.val.toFun) 2 volume)
        ≤ 2 / R * (C17 * B ^ (p / 2) * 3 ^ (p / 2) * (y t * (1 + E.toReal ^ (p / (2 * (p - 2))) +
            (max 0 (Real.log (1 / y t))) ^ (p / 2)))) := by gcongr
      _ = C1 / R * y t * (1 + E.toReal ^ (p / (2 * (p - 2))) +
            (max 0 (Real.log (1 / y t))) ^ (p / 2)) := by rw [hC1def]; ring
      _ ≤ C / R * y t * (1 + E.toReal ^ (p / (2 * (p - 2))) +
            (max 0 (Real.log (1 / y t))) ^ (p / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hCC1 hR0.le) hy0) hZ0
  have hA2 : 4 * Real.exp (-R) * (C0 ^ 2 * (R ^ 2)⁻¹) * (ce * E.toReal) ≤
      C * R ^ (-2 : ℤ) * Real.exp (-R) * E.toReal := by
    rw [hRz]
    calc 4 * Real.exp (-R) * (C0 ^ 2 * (R ^ 2)⁻¹) * (ce * E.toReal)
        = (4 * C0 ^ 2 * ce) * (R ^ 2)⁻¹ * Real.exp (-R) * E.toReal := by ring
      _ ≤ C * (R ^ 2)⁻¹ * Real.exp (-R) * E.toReal := by gcongr
  have hA3 : 4 * (CA * E.toReal ^ (1 / ((m : ℝ) + 1))) * y t ≤
      C * E.toReal ^ (1 / ((m : ℝ) + 1)) * y t := by
    calc 4 * (CA * E.toReal ^ (1 / ((m : ℝ) + 1))) * y t
        = (4 * CA) * E.toReal ^ (1 / ((m : ℝ) + 1)) * y t := by ring
      _ ≤ C * E.toReal ^ (1 / ((m : ℝ) + 1)) * y t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA4 hEd0) hy0
  refine hflux.trans ?_
  calc _ ≤ C / R * y t * (1 + E.toReal ^ (p / (2 * (p - 2))) +
          (max 0 (Real.log (1 / y t))) ^ (p / 2)) +
        C * R ^ (-2 : ℤ) * Real.exp (-R) * E.toReal +
        C * E.toReal ^ (1 / ((m : ℝ) + 1)) * y t :=
        add_le_add_three (hT1.trans hA1) (hT2'.trans hA2) (hT3.trans hA3)
    _ = _ := by ring

end NlsGge.InfiniteVolume.Nls.Difference
