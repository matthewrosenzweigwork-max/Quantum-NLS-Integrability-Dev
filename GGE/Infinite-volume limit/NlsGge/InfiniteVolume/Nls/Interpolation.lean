import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms

/-! # Initial derivative interpolation tools for NS-17

Integration by parts and log-convexity control every derivative norm. The
finite factorial sum and the source's ceiling choice give the logarithmic
estimate, including the pointwise zero-norm conclusion.
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace NlsGge.InfiniteVolume.Nls

theorem eq_zero_and_deriv_eq_zero_of_eLpNorm_two_eq_zero (f : SmoothLocal)
    (h : eLpNorm f.toFun 2 volume = 0) : f.toFun = 0 ∧ deriv f.toFun = 0 := by
  have hc : Continuous f.toFun :=
    (contDiffOn_univ.mp (by simpa using f.contDiffOn)).continuous
  have hf : f.toFun = 0 := Measure.eq_of_ae_eq ((eLpNorm_eq_zero_iff (by norm_num)).mp h)
    hc continuous_const
  exact ⟨hf, by rw [hf]; funext x; exact deriv_const x 0⟩

theorem hasCompactSupport_iteratedDeriv (f : ℝ → ℂ) (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Every derivative is genuinely integrable before using integral identities. -/
theorem integrable_iteratedDeriv (f : SmoothLocal) (hf : HasCompactSupport f.toFun) (k : ℕ) :
    Integrable (iteratedDeriv k f.toFun) volume := by
  have hs : ContDiff ℝ ∞ f.toFun := contDiffOn_univ.mp (by simpa using f.contDiffOn)
  exact (hs.continuous_iteratedDeriv k (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv f.toFun hf k)

/-- In particular all derivative L2 norms used by NS-17 are finite. -/
theorem memLp_iteratedDeriv_two (f : SmoothLocal) (hf : HasCompactSupport f.toFun) (k : ℕ) :
    MemLp (iteratedDeriv k f.toFun) 2 volume := by
  have hs : ContDiff ℝ ∞ f.toFun := contDiffOn_univ.mp (by simpa using f.contDiffOn)
  exact (hs.continuous_iteratedDeriv k (by exact_mod_cast le_top)).memLp_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv f.toFun hf k)

end NlsGge.InfiniteVolume.Nls

namespace NlsGge.InfiniteVolume.Nls
lemma lpNorm_two_sq (f : ℝ → ℂ) (hf : MemLp f 2 volume) :
    lpNorm f 2 volume ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg _))

lemma integral_norm_mul_le_lpNorm_two (f g : ℝ → ℂ) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    ∫ x, ‖f x‖ * ‖g x‖ ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
  convert integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) (by simpa using hf)
    (by simpa using hg) using 1
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hf.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable]
  norm_num

lemma derivativeL2_logConvex (f : SmoothLocal) (hf : HasCompactSupport f.toFun) (j : ℕ) :
    lpNorm (iteratedDeriv (j+1) f.toFun) 2 volume ^ 2 ≤
      lpNorm (iteratedDeriv j f.toFun) 2 volume *
        lpNorm (iteratedDeriv (j+2) f.toFun) 2 volume := by
  have hs : ContDiff ℝ ∞ f.toFun := contDiffOn_univ.mp (by simpa using f.contDiffOn)
  have hd (k : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv k f.toFun)
      (iteratedDeriv (k+1) f.toFun x) x := by
    rw [iteratedDeriv_succ]
    exact (hs.differentiable_iteratedDeriv k (by exact_mod_cast (WithTop.coe_lt_top k)) x).hasDerivAt
  have hc (k : ℕ) : Continuous (iteratedDeriv k f.toFun) :=
    hs.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have hi (k l : ℕ) : Integrable (fun x =>
      ⟪iteratedDeriv k f.toFun x, iteratedDeriv l f.toFun x⟫) volume :=
    ((hc k).inner (hc l)).integrable_of_hasCompactSupport
      ((hasCompactSupport_iteratedDeriv f.toFun hf k).comp₂_left
        (hasCompactSupport_iteratedDeriv f.toFun hf l) (m := fun z w : ℂ => inner ℝ z w) (by simp))
  have hibp := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := innerSL ℝ) (u := iteratedDeriv j f.toFun) (v := iteratedDeriv (j+1) f.toFun)
    (u' := iteratedDeriv (j+1) f.toFun) (v' := iteratedDeriv (j+2) f.toFun)
    (fun x _ => hd j x) (fun x _ => hd (j+1) x) (hi j (j+2)) (hi (j+1) (j+1)) (hi j (j+1))
  change (∫ x, inner ℝ (iteratedDeriv j f.toFun x) (iteratedDeriv (j+2) f.toFun x)) =
    - ∫ x, inner ℝ (iteratedDeriv (j+1) f.toFun x) (iteratedDeriv (j+1) f.toFun x) at hibp
  simp only [real_inner_self_eq_norm_sq] at hibp
  rw [lpNorm_two_sq _ (memLp_iteratedDeriv_two f hf (j+1))]
  calc
    _ = - ∫ x, ⟪iteratedDeriv j f.toFun x, iteratedDeriv (j+2) f.toFun x⟫ := by linarith only [hibp]
    _ ≤ ‖∫ x, ⟪iteratedDeriv j f.toFun x, iteratedDeriv (j+2) f.toFun x⟫‖ := neg_le_abs _
    _ ≤ ∫ x, ‖⟪iteratedDeriv j f.toFun x, iteratedDeriv (j+2) f.toFun x⟫‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖iteratedDeriv j f.toFun x‖ * ‖iteratedDeriv (j+2) f.toFun x‖ := by
      apply integral_mono (hi j (j+2)).norm
        (((hc j).norm.mul (hc (j+2)).norm).integrable_of_hasCompactSupport
          ((hasCompactSupport_iteratedDeriv f.toFun hf j).norm.mul_right))
      exact fun x => norm_inner_le_norm _ _
    _ ≤ _ := integral_norm_mul_le_lpNorm_two _ _ (memLp_iteratedDeriv_two f hf j)
        (memLp_iteratedDeriv_two f hf (j+2))
end NlsGge.InfiniteVolume.Nls

namespace NlsGge.InfiniteVolume.Nls
lemma discrete_convex_first_slope (b : ℕ → ℝ)
    (h : ∀ j, 2 * b (j+1) ≤ b j + b (j+2)) (k : ℕ) :
    (k : ℝ) * (b 1 - b 0) ≤ b k - b 0 := by
  have hs (j : ℕ) : b 1 - b 0 ≤ b (j+1) - b j := by
    induction j with
    | zero => norm_num
    | succ j ih => linarith only [ih, h j]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith only [ih, hs k]

lemma logConvex_first_slope (A : ℕ → ℝ) (hpos : ∀ j, 0 < A j)
    (hconv : ∀ j, A (j+1)^2 ≤ A j * A (j+2)) (k : ℕ) :
    (k : ℝ) * (Real.log (A 1) - Real.log (A 0)) ≤ Real.log (A k) - Real.log (A 0) := by
  refine discrete_convex_first_slope (fun j => Real.log (A j)) ?_ k
  intro j
  have hl := Real.log_le_log (sq_pos_of_pos (hpos (j+1))) (hconv j)
  rw [Real.log_pow, Real.log_mul (hpos j).ne' (hpos (j+2)).ne'] at hl
  exact hl

lemma positive_of_logConvex (A : ℕ → ℝ) (hnonneg : ∀ j, 0 ≤ A j)
    (hconv : ∀ j, A (j+1)^2 ≤ A j * A (j+2)) (h0 : 0 < A 0) (h1 : 0 < A 1) :
    ∀ j, 0 < A j := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more j hj hj1 =>
    have hm : 0 < A j * A (j+2) := (sq_pos_of_pos hj1).trans_le (hconv j)
    exact pos_of_mul_pos_right hm (hnonneg j)
end NlsGge.InfiniteVolume.Nls

namespace NlsGge.InfiniteVolume.Nls
lemma derivativeL2_sq_le_factorialNorm_sq (p a : ℝ)
    (f : PositiveEnergy.FiniteDerivativeNorm p a 1 Set.univ)
    (hf : HasCompactSupport f.val.toFun) (k : ℕ) :
    lpNorm (iteratedDeriv k f.val.toFun) 2 volume ^ 2 ≤
      PositiveEnergy.factorialDerivativeNorm p a 1 Set.univ f ^ 2 *
        ((k.factorial : ℝ) ^ p * ((k : ℝ)+1)^a) := by
  have hmem := memLp_iteratedDeriv_two f.val hf k
  have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hterm : PositiveEnergy.weight p a 1 k *
      (∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k f.val.toFun x‖^2)) ≤
        PositiveEnergy.factorialDerivativeNormSq p a 1 Set.univ f.val := by
    simpa only [PositiveEnergy.factorialDerivativeNormSq, Measure.restrict_univ] using
      (ENNReal.le_tsum (f := fun j : ℕ => PositiveEnergy.weight p a 1 j *
        ∫⁻ x in Set.univ, ENNReal.ofReal (‖iteratedDeriv j f.val.toFun x‖^2)) k)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun x => sq_nonneg _))] at hterm
  have hreal := ENNReal.toReal_mono f.prop.ne hterm
  have hden : 0 < (k.factorial : ℝ)^p * ((k : ℝ)+1)^a :=
    mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos k) _)
      (Real.rpow_pos_of_pos (by positivity) _)
  rw [ENNReal.toReal_mul, PositiveEnergy.weight, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg (fun x => sq_nonneg _))] at hreal
  rw [PositiveEnergy.factorialDerivativeNorm, Real.sq_sqrt ENNReal.toReal_nonneg,
    lpNorm_two_sq _ hmem]
  simpa only [one_pow, one_div, ← div_eq_inv_mul] using
    (div_le_iff₀ hden).mp (by simpa only [one_pow, one_div, ← div_eq_inv_mul] using hreal)

lemma factorialNorm_ge_lpNorm (p a : ℝ)
    (f : PositiveEnergy.FiniteDerivativeNorm p a 1 Set.univ)
    (hf : HasCompactSupport f.val.toFun) :
    lpNorm f.val.toFun 2 volume ≤ PositiveEnergy.factorialDerivativeNorm p a 1 Set.univ f := by
  have h := derivativeL2_sq_le_factorialNorm_sq p a f hf 0
  norm_num only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, Real.one_rpow,
    Nat.cast_zero, zero_add, mul_one] at h
  exact (sq_le_sq₀ lpNorm_nonneg (Real.sqrt_nonneg _)).mp h
end NlsGge.InfiniteVolume.Nls

namespace NlsGge.InfiniteVolume.Nls
lemma log_factorial_le (k : ℕ) :
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := by
  have h := Real.log_le_log (by exact_mod_cast Nat.factorial_pos k : 0 < (k.factorial : ℝ))
    (by exact_mod_cast Nat.factorial_le_pow k : (k.factorial : ℝ) ≤ (k : ℝ)^k)
  rwa [Real.log_pow] at h

lemma log_nat_succ_le (k : ℕ) :
    Real.log ((k : ℝ)+1) ≤ (k : ℝ) * Real.log 2 := by
  have h := Real.log_le_log (by positivity : 0 < (k : ℝ)+1)
    (by exact_mod_cast (Nat.succ_le_iff.mpr k.lt_two_pow_self) : (k : ℝ)+1 ≤ (2 : ℝ)^k)
  rwa [Real.log_pow] at h

lemma factorial_log_bound_of_logConvex (p a M d : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a)
    (A : ℕ → ℝ) (hnonneg : ∀ j, 0 ≤ A j)
    (hconv : ∀ j, A (j+1)^2 ≤ A j * A (j+2))
    (hd : 0 < d) (h0 : A 0 = d) (hM : d ≤ M)
    (hterm : ∀ k, A k ^ 2 ≤ M ^ 2 * ((k.factorial : ℝ)^p * ((k : ℝ)+1)^a)) :
    A 1 ≤ Real.exp 1 * (2 : ℝ)^(a/2) * d * (1+Real.log (M/d))^(p/2) := by
  have hMpos : 0 < M := hd.trans_le hM
  have hL : 0 ≤ Real.log (M/d) := Real.log_nonneg ((one_le_div hd).mpr hM)
  have hbase : 0 < 1+Real.log (M/d) := by linarith only [hL]
  by_cases h1 : A 1 = 0
  · rw [h1]
    positivity
  have h1pos : 0 < A 1 := lt_of_le_of_ne (hnonneg 1) (Ne.symm h1)
  have hpos := positive_of_logConvex A hnonneg hconv (by rwa [h0]) h1pos
  let k : ℕ := max 1 ⌈Real.log (M/d)⌉₊
  have hk : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hLk : Real.log (M/d) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈Real.log (M/d)⌉₊))
  have hkL : (k : ℝ) ≤ 1+Real.log (M/d) := by
    dsimp only [k]
    rw [Nat.cast_max]
    apply max_le
    · norm_num; exact hL
    · simpa only [add_comm] using (Nat.ceil_lt_add_one hL).le
  have hint := logConvex_first_slope A hpos hconv k
  rw [h0] at hint
  have hlog := Real.log_le_log (sq_pos_of_pos (hpos k)) (hterm k)
  rw [Real.log_mul (sq_pos_of_pos hMpos).ne'
      (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos k) p)
        (Real.rpow_pos_of_pos (by positivity) a)).ne',
    Real.log_mul (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos k) p).ne'
      (Real.rpow_pos_of_pos (by positivity) a).ne',
    Real.log_pow, Real.log_pow, Real.log_rpow (by exact_mod_cast Nat.factorial_pos k),
    Real.log_rpow (by positivity)] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hfac := mul_le_mul_of_nonneg_left (log_factorial_le k) hp
  have hsucc := mul_le_mul_of_nonneg_left (log_nat_succ_le k) ha
  have hlogk := Real.log_le_log hk hkL
  have hpk := mul_le_mul_of_nonneg_left hlogk (mul_nonneg hp hk.le)
  have hdiff : Real.log (A 1) - Real.log d ≤
      1 + (p/2)*Real.log (1+Real.log (M/d)) + (a/2)*Real.log 2 := by
    rw [Real.log_div hMpos.ne' hd.ne'] at hLk
    have hscaled : (k : ℝ) * (Real.log (A 1) - Real.log d) ≤
        (k : ℝ) * (1 + (p/2)*Real.log (1+Real.log (M/d)) + (a/2)*Real.log 2) := by
      calc
        _ ≤ Real.log (A k) - Real.log d := hint
        _ ≤ Real.log M - Real.log d + (p/2)*Real.log (k.factorial : ℝ) +
            (a/2)*Real.log ((k : ℝ)+1) := by linarith only [hlog]
        _ ≤ (k : ℝ) + (p/2)*((k : ℝ)*Real.log (k : ℝ)) +
            (a/2)*((k : ℝ)*Real.log 2) := by nlinarith only [hfac, hsucc, hLk]
        _ ≤ _ := by nlinarith only [hpk]
    exact (mul_le_mul_iff_right₀ hk).mp (by simpa only [mul_comm] using hscaled)
  apply (Real.log_le_log_iff h1pos (by positivity)).mp
  rw [Real.log_mul (mul_pos (mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos (by norm_num) _)) hd).ne'
      (Real.rpow_pos_of_pos hbase _).ne',
    Real.log_mul (mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos (by norm_num) _)).ne' hd.ne',
    Real.log_mul (Real.exp_pos 1).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.log_exp, Real.log_rpow (by norm_num), Real.log_rpow hbase]
  linarith only [hdiff]
end NlsGge.InfiniteVolume.Nls

namespace NlsGge.InfiniteVolume.Nls

/-- NS-17: factorial weighted derivative control gives the source's
logarithmic L2 interpolation estimate, with its explicit zero-norm case. -/
theorem factorial_log_derivative_interpolation
    (p a : ℝ) (hp : 4 ≤ p) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : PositiveEnergy.FiniteDerivativeNorm p a 1 Set.univ,
      HasCompactSupport f.val.toFun →
        (∀ d : ℝ, 0 < d → ENNReal.ofReal d = eLpNorm f.val.toFun 2 volume →
          eLpNorm (deriv f.val.toFun) 2 volume ≤ ENNReal.ofReal
            (C * d * (1 + Real.log
              (PositiveEnergy.factorialDerivativeNorm p a 1 Set.univ f / d)) ^ (p / 2))) ∧
        (eLpNorm f.val.toFun 2 volume = 0 →
          f.val.toFun = 0 ∧ deriv f.val.toFun = 0) := by
  refine ⟨Real.exp 1 * (2 : ℝ)^(a/2), by positivity, fun f hf => ⟨?_, ?_⟩⟩
  · intro d hd heq
    have h0 : lpNorm f.val.toFun 2 volume = d := by
      rw [← toReal_eLpNorm, ← heq, ENNReal.toReal_ofReal hd.le]
    have hbound := factorial_log_bound_of_logConvex p a
      (PositiveEnergy.factorialDerivativeNorm p a 1 Set.univ f) d (by linarith only [hp]) ha
      (fun k => lpNorm (iteratedDeriv k f.val.toFun) 2 volume)
      (fun k => lpNorm_nonneg) (derivativeL2_logConvex f.val hf) hd
      (by simpa only [iteratedDeriv_zero] using h0)
      (by rw [← h0]; exact factorialNorm_ge_lpNorm p a f hf)
      (derivativeL2_sq_le_factorialNorm_sq p a f hf)
    have hmem : MemLp (deriv f.val.toFun) 2 volume := by
      simpa only [iteratedDeriv_one] using memLp_iteratedDeriv_two f.val hf 1
    rw [← ofReal_lpNorm hmem]
    apply ENNReal.ofReal_le_ofReal
    simpa only [iteratedDeriv_one] using hbound
  · exact eq_zero_and_deriv_eq_zero_of_eLpNorm_two_eq_zero f.val

end NlsGge.InfiniteVolume.Nls
