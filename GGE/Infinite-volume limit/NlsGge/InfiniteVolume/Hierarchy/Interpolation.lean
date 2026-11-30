import Mathlib
import NlsGge.InfiniteVolume.Nls.Interpolation
import NlsGge.Hierarchy.Positive.Interpolation
import NlsGge.InfiniteVolume.Hierarchy.Energy
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Generic integrability prerequisite for hierarchy interpolation

The definitions below are the independently approved HI-15 definitions.
The proof extracts nonnegative moments before converting finite squares to
real values, interpolates integer moments, and optimizes the factorial bound.
The shared factorial-four square is also compared at half radius.
-/

set_option autoImplicit false

open scoped NNReal ENNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

open MeasureTheory

/-- Every iterated derivative of a smooth compactly supported function on the
line belongs to every `Lᵖ`, including the endpoint exponents. -/
theorem memLp_iteratedDeriv_of_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (m : ℕ) (p : ℝ≥0∞) : MemLp (iteratedDeriv m f) p := by
  have hcompact : HasCompactSupport (iteratedDeriv m f) := by
    induction m with
    | zero => simpa only [iteratedDeriv_zero] using hc
    | succ m ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  exact (ContDiff.continuous_iteratedDeriv m hf (by exact_mod_cast le_top)).memLp_of_hasCompactSupport
    hcompact

-- Proposed standard integer Sobolev norm. Reviewer must check all consumers.
noncomputable def sobolevBaseline (j : ℕ) (f : ℝ → ℂ) : ℝ :=
  Real.sqrt (∑ a ∈ Finset.range (j + 1), ∫ x : ℝ, ‖iteratedDeriv a f x‖ ^ 2)

-- Canonical packaging only: its function is exactly the classical derivative.
noncomputable def differentiatedField (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (a : ℕ) : SmoothLocal :=
  SmoothField.ofContDiff (iteratedDeriv a f)
    (by simpa only [iteratedDeriv_eq_iterate] using hf.iterate_deriv a)

-- SINGLE SHARED EXTENDED SQUARE: no local copy of its defining series.
noncomputable def shiftedFactorialNormSq (j : ℕ) (aH rho : ℝ)
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) : ℝ≥0∞ :=
  ∑ a ∈ Finset.range (j + 1),
    factorialNormSq aH rho Set.univ (differentiatedField f hf a)

-- Explicit finite carrier prevents converting an infinite sum to a real norm.
noncomputable def finiteNormSqrt (s : {t : ℝ≥0∞ // t < ⊤}) : ℝ :=
  Real.sqrt s.val.toReal


/-- The source's zero-baseline branch. All square integrals are genuinely
integrable by smoothness and compact support before the zero integral is used. -/
theorem eq_zero_of_sobolevBaseline_eq_zero
    (j : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hb : sobolevBaseline j f = 0) : f = 0 := by
  have hsum : 0 ≤ ∑ a ∈ Finset.range (j + 1),
      ∫ x : ℝ, ‖iteratedDeriv a f x‖ ^ 2 :=
    Finset.sum_nonneg (fun a _ => integral_nonneg (fun x => sq_nonneg _))
  have hs : (∑ a ∈ Finset.range (j + 1),
      ∫ x : ℝ, ‖iteratedDeriv a f x‖ ^ 2) = 0 := by
    exact (Real.sqrt_eq_zero hsum).mp hb
  have h0 : (∫ x : ℝ, ‖f x‖ ^ 2) = 0 := by
    have hle := Finset.single_le_sum
      (f := fun a => ∫ x : ℝ, ‖iteratedDeriv a f x‖ ^ 2)
      (fun a _ => integral_nonneg (fun x => sq_nonneg _))
      (show 0 ∈ Finset.range (j + 1) by simp)
    simp only [iteratedDeriv_zero, hs] at hle
    exact le_antisymm hle (integral_nonneg (fun x => sq_nonneg _))
  have hm := memLp_iteratedDeriv_of_hasCompactSupport hf hc 0 2
  simp only [iteratedDeriv_zero] at hm
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hae : (fun x => ‖f x‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).mp h0
  have hf0 : f =ᵐ[volume] 0 := by
    filter_upwards [hae] with x hx
    simpa only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] using hx
  exact Measure.eq_of_ae_eq hf0 hf.continuous continuous_const

/-- A fixed polynomial times the geometric damping is bounded, uniformly
in the derivative index. This is the sole large-index input in the source's
half-radius weight comparison. -/
theorem exists_polynomial_geometric_bound (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, ((k : ℝ) + 1) ^ m ≤ K * (4 : ℝ) ^ k := by
  obtain ⟨B, hB⟩ := (tendsto_pow_const_div_const_pow_of_one_lt m
    (by norm_num : (1 : ℝ) < 4)).bddAbove_range
  refine ⟨4 * (max B 1), by positivity, fun k => ?_⟩
  have hb : ((k + 1 : ℕ) : ℝ) ^ m / (4 : ℝ) ^ (k + 1) ≤ max B 1 :=
    (hB (Set.mem_range_self (k + 1))).trans (le_max_left _ _)
  have hb' := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ (k + 1))).mp hb
  push_cast at hb'
  calc
    _ ≤ max B 1 * (4 : ℝ) ^ (k + 1) := hb'
    _ = _ := by rw [pow_succ]; ring

/-- The factorial ratio in the source is polynomial in its moving index. -/
theorem factorial_shift_bound (k a : ℕ) :
    ((k + a).factorial : ℝ) ≤
      (k.factorial : ℝ) * (a.factorial : ℝ) * ((k : ℝ) + 1) ^ a := by
  have hn := Nat.mul_le_mul_left k.factorial (Nat.ascFactorial_le_factorial_mul_pow (k + 1) a)
  rw [Nat.factorial_mul_ascFactorial] at hn
  simpa only [mul_assoc] using (show ((k + a).factorial : ℝ) ≤
    (k.factorial : ℝ) * ((a.factorial : ℝ) * ((k : ℝ) + 1) ^ a) by exact_mod_cast hn)

/-- Uniform comparison of the factorial denominators at shifted orders. -/
theorem factorial_denominator_shift_bound (a : ℕ) (aH : ℝ) (haH : 0 ≤ aH) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ((k + a).factorial : ℝ) ^ 4 * (((k + a : ℕ) : ℝ) + 1) ^ aH ≤
        C ^ 2 * (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH := by
  obtain ⟨K, hK, hbound⟩ := exists_polynomial_geometric_bound (4 * a)
  let D : ℝ := (a.factorial : ℝ) ^ 4 * ((a : ℝ) + 1) ^ aH * K
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨Real.sqrt (D + 1), by positivity, fun k => ?_⟩
  have hfac := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (k + a).factorial)
    (factorial_shift_bound k a) 4
  have hpol : (((k + a : ℕ) : ℝ) + 1) ^ aH ≤
      ((a : ℝ) + 1) ^ aH * ((k : ℝ) + 1) ^ aH := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ haH
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) (Nat.cast_nonneg k)]
  have hfirst := mul_le_mul hfac hpol (by positivity) (by positivity)
  have hsecond := mul_le_mul_of_nonneg_left (hbound k)
    (show 0 ≤ (a.factorial : ℝ) ^ 4 * ((a : ℝ) + 1) ^ aH *
      (k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH by positivity)
  have hpow : (((k : ℝ) + 1) ^ a) ^ 4 = ((k : ℝ) + 1) ^ (4 * a) := by
    rw [← pow_mul, Nat.mul_comm]
  simp only [mul_pow, hpow] at hfirst
  have hmain : ((k + a).factorial : ℝ) ^ 4 * (((k + a : ℕ) : ℝ) + 1) ^ aH ≤
      D * (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH := by
    dsimp only [D]
    nlinarith only [hfirst, hsecond]
  rw [Real.sq_sqrt (by positivity : 0 ≤ D + 1)]
  exact hmain.trans (by gcongr; linarith only [hD])

/-- Comparison of the actual nonnegative factorial-four weights. -/
theorem factorial_weight_half_radius (a : ℕ) (aH : ℝ) (haH : 0 ≤ aH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ), 0 < h → ∀ k : ℕ,
      PositiveEnergy.weight 4 aH (h / 2) k ≤
        ENNReal.ofReal (C ^ 2 * h ^ (-((2 * a : ℕ) : ℤ))) *
          PositiveEnergy.weight 4 aH h (k + a) := by
  obtain ⟨C, hC, hden⟩ := factorial_denominator_shift_bound a aH haH
  refine ⟨C, hC, fun h hh k => ?_⟩
  unfold PositiveEnergy.weight
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hk : 0 < (k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH := by positivity
  have hka : 0 < ((k + a).factorial : ℝ) ^ 4 * (((k + a : ℕ) : ℝ) + 1) ^ aH := by
    positivity
  have hp : 0 < h ^ (2 * a) := pow_pos hh _
  have hshift : h ^ (-((2 * a : ℕ) : ℤ)) * h ^ (2 * (k + a)) = h ^ (2 * k) := by
    rw [show 2 * (k + a) = 2 * a + 2 * k by omega, pow_add, zpow_neg, zpow_natCast]
    field_simp
  have hshift' : (C ^ 2 * h ^ (-((2 * a : ℕ) : ℤ))) * h ^ (2 * (k + a)) =
      C ^ 2 * h ^ (2 * k) := by rw [mul_assoc, hshift]
  rw [← mul_div_assoc, hshift', div_pow,
    show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by rw [pow_mul]; norm_num]
  simp_rw [Real.rpow_ofNat]
  rw [div_div, div_le_div_iff₀ (mul_pos (by positivity) hk) hka]
  have hd := mul_le_mul_of_nonneg_left (hden k) (pow_nonneg hh.le (2 * k))
  nlinarith only [hd]

theorem factorialNorm_derivative_half_radius
    (a : ℕ) (aH : ℝ) (haH : 2 < aH) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f), HasCompactSupport f →
        factorialNormSq aH (h / 2) Set.univ (differentiatedField f hf a) ≤
          ENNReal.ofReal (C ^ 2 * h ^ (-((2 * a : ℕ) : ℤ))) *
            factorialNormSq aH h Set.univ (SmoothField.ofContDiff f hf) := by
  obtain ⟨C, hC, hweight⟩ := factorial_weight_half_radius a aH (by linarith only [haH])
  refine ⟨C, hC, fun h hh _ f hf _ => ?_⟩
  unfold factorialNormSq PositiveEnergy.factorialDerivativeNormSq
  simp only [differentiatedField, SmoothField.ofContDiff]
  have hder (k : ℕ) : iteratedDeriv k (iteratedDeriv a f) = iteratedDeriv (k + a) f := by
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  simp only [hder]
  calc
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal (C ^ 2 * h ^ (-((2 * a : ℕ) : ℤ))) *
          PositiveEnergy.weight 4 aH h (k + a)) *
            ∫⁻ x in Set.univ, ENNReal.ofReal (‖iteratedDeriv (k + a) f x‖ ^ 2) := by
      exact ENNReal.tsum_le_tsum fun k => mul_le_mul' (hweight h hh k) le_rfl
    _ = ENNReal.ofReal (C ^ 2 * h ^ (-((2 * a : ℕ) : ℤ))) *
          ∑' k : ℕ, PositiveEnergy.weight 4 aH h (k + a) *
            ∫⁻ x in Set.univ, ENNReal.ofReal (‖iteratedDeriv (k + a) f x‖ ^ 2) := by
      simp only [mul_assoc, ENNReal.tsum_mul_left]
    _ ≤ _ := mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective
      (fun k l hkl => Nat.add_right_cancel hkl)
      (fun k : ℕ => PositiveEnergy.weight 4 aH h k *
        ∫⁻ x in Set.univ, ENNReal.ofReal (‖iteratedDeriv k f x‖ ^ 2)))

theorem factorialNorm_derivative_half_radius_finite
    (a : ℕ) (aH : ℝ) (haH : 2 < aH) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f), HasCompactSupport f →
      ∀ hN : factorialNormSq aH h Set.univ (SmoothField.ofContDiff f hf) < ⊤,
      ∃ hD : factorialNormSq aH (h / 2) Set.univ (differentiatedField f hf a) < ⊤,
        finiteNormSqrt
            ⟨factorialNormSq aH (h / 2) Set.univ (differentiatedField f hf a), hD⟩ ≤
          C * h ^ (-(a : ℤ)) * finiteNormSqrt
            ⟨factorialNormSq aH h Set.univ (SmoothField.ofContDiff f hf), hN⟩ := by
  obtain ⟨C, hC, hbound⟩ := factorialNorm_derivative_half_radius a aH haH
  refine ⟨C, hC, fun h hh hh1 f hf hc hN => ?_⟩
  have hsq := hbound h hh hh1 f hf hc
  have hR : ENNReal.ofReal (C ^ 2 * h ^ (-((2 * a : ℕ) : ℤ))) *
      factorialNormSq aH h Set.univ (SmoothField.ofContDiff f hf) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN
  have hD := hsq.trans_lt hR
  refine ⟨hD, ?_⟩
  have hr := ENNReal.toReal_mono hR.ne hsq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hr
  unfold finiteNormSqrt
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, mul_pow, mul_pow,
    Real.sq_sqrt ENNReal.toReal_nonneg]
  have hz : h ^ (-((2 * a : ℕ) : ℤ)) = (h ^ (-(a : ℤ))) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [← hz, mul_assoc]
  simpa only [mul_assoc] using hr

/-- Generic integer-moment form of the source's k=max(d,ceil log(M/b)) step. -/
theorem factorial_order_log_bound
    (aH : ℝ) (haH : 0 ≤ aH) (d : ℕ) (hd : 1 ≤ d)
    (A : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ A k)
    (hconv : ∀ k, A (k + 1) ^ 2 ≤ A k * A (k + 2))
    (b M : ℝ) (hb : 0 < b) (h0 : A 0 = b) (hbM : b ≤ M)
    (hterm : ∀ k, A k ^ 2 ≤ M ^ 2 *
      ((k.factorial : ℝ) ^ (4 : ℝ) * ((k : ℝ) + 1) ^ aH)) :
    A d ≤ (Real.exp (d : ℝ) * (2 : ℝ) ^ (aH * (d : ℝ) / 2) *
      (d : ℝ) ^ (2 * d)) * b * (1 + Real.log (M / b)) ^ (2 * d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hM : 0 < M := hb.trans_le hbM
  have hL : 0 ≤ Real.log (M / b) := Real.log_nonneg ((one_le_div hb).mpr hbM)
  have hbase : 0 < 1 + Real.log (M / b) := by linarith only [hL]
  by_cases hdz : A d = 0
  · rw [hdz]
    positivity
  have hdpos : 0 < A d := lt_of_le_of_ne (hnonneg d) (Ne.symm hdz)
  have h1 : 0 < A 1 := by
    by_contra h
    have hz : A 1 = 0 := le_antisymm (le_of_not_gt h) (hnonneg 1)
    have hzero : ∀ n, A (n + 1) = 0 := by
      intro n
      induction n with
      | zero => exact hz
      | succ n ih =>
          have hh := hconv (n + 1)
          change A (n + 2) ^ 2 ≤ A (n + 1) * A (n + 3) at hh
          rw [ih, zero_mul] at hh
          have hz2 : A (n + 2) ^ 2 = 0 := le_antisymm hh (sq_nonneg _)
          exact sq_eq_zero_iff.mp hz2
    have hzD := hzero (d - 1)
    rw [Nat.sub_add_cancel hd] at hzD
    exact hdz hzD
  have hpos := Nls.positive_of_logConvex A hnonneg hconv (by rwa [h0]) h1
  let k : ℕ := max d ⌈Real.log (M / b)⌉₊
  have hdk : d ≤ k := le_max_left _ _
  have hk : 0 < (k : ℝ) := hdR.trans_le (by exact_mod_cast hdk)
  have hLk : Real.log (M / b) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right d ⌈Real.log (M / b)⌉₊))
  have hkL : (k : ℝ) ≤ (d : ℝ) * (1 + Real.log (M / b)) := by
    dsimp only [k]
    rw [Nat.cast_max]
    apply max_le
    · nlinarith only [hL, hdR]
    · have hc := (Nat.ceil_lt_add_one hL).le
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith only [hc, hd1, hL]
  have hm : ∀ i : ℕ, 1 ≤ i → i < k →
      2 * Real.log (A i) ≤ Real.log (A (i - 1)) + Real.log (A (i + 1)) := by
    intro i hi _
    have hc := hconv (i - 1)
    rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at hc
    have hh := Real.log_le_log (sq_pos_of_pos (hpos i)) hc
    rw [Real.log_pow, Real.log_mul (hpos (i - 1)).ne' (hpos (i + 1)).ne'] at hh
    exact hh
  have hchord := NlsGge.Hierarchy.Positive.discrete_midpoint_chord
    (fun i => Real.log (A i)) k hm d hdk
  rw [h0] at hchord
  have hlog := Real.log_le_log (sq_pos_of_pos (hpos k)) (hterm k)
  rw [Real.log_mul (sq_pos_of_pos hM).ne'
      (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos k) 4)
        (Real.rpow_pos_of_pos (by positivity) aH)).ne',
    Real.log_mul (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos k) 4).ne'
      (Real.rpow_pos_of_pos (by positivity) aH).ne',
    Real.log_pow, Real.log_pow,
    Real.log_rpow (by exact_mod_cast Nat.factorial_pos k), Real.log_rpow (by positivity)] at hlog
  have hfac := Nls.log_factorial_le k
  have hsucc := mul_le_mul_of_nonneg_left (Nls.log_nat_succ_le k) haH
  have hlogk := Real.log_le_log hk hkL
  rw [Real.log_mul hdR.ne' hbase.ne'] at hlogk
  have hdiff : Real.log (A d) - Real.log b ≤
      (d : ℝ) + 2 * (d : ℝ) * Real.log (d : ℝ) +
        2 * (d : ℝ) * Real.log (1 + Real.log (M / b)) +
        (aH * (d : ℝ) / 2) * Real.log 2 := by
    have hLk' := hLk
    rw [Real.log_div hM.ne' hb.ne'] at hLk'
    have hscaled : (k : ℝ) * (Real.log (A d) - Real.log b) ≤
        (k : ℝ) * ((d : ℝ) + 2 * (d : ℝ) * Real.log (d : ℝ) +
          2 * (d : ℝ) * Real.log (1 + Real.log (M / b)) +
          (aH * (d : ℝ) / 2) * Real.log 2) := by
      have hslog := mul_le_mul_of_nonneg_left hlog (div_nonneg hdR.le (by norm_num : (0 : ℝ) ≤ 2))
      have hsfac := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ 2 * (d : ℝ))
      have hssucc := mul_le_mul_of_nonneg_left hsucc (div_nonneg hdR.le (by norm_num : (0 : ℝ) ≤ 2))
      have hsL := mul_le_mul_of_nonneg_left hLk' hdR.le
      have hsk := mul_le_mul_of_nonneg_left hlogk (by positivity : 0 ≤ 2 * (d : ℝ) * (k : ℝ))
      norm_num only [Nat.cast_ofNat] at hslog
      nlinarith only [hchord, hslog, hsfac, hssucc, hsL, hsk]
    exact (mul_le_mul_iff_right₀ hk).mp (by simpa only [mul_comm] using hscaled)
  apply (Real.log_le_log_iff hdpos (by positivity)).mp
  rw [Real.log_mul (by positivity) (pow_pos hbase _).ne',
    Real.log_mul (by positivity) hb.ne',
    Real.log_mul (by positivity) (pow_pos hdR _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.log_exp, Real.log_rpow (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  linarith only [hdiff]

noncomputable def sobolevMoment (j k : ℕ) (f : ℝ → ℂ) : ℝ :=
  Real.sqrt (∑ a ∈ Finset.range (j + 1), ∫ x : ℝ, ‖iteratedDeriv (a + k) f x‖ ^ 2)

theorem sobolevMoment_zero (j : ℕ) (f : ℝ → ℂ) :
    sobolevMoment j 0 f = sobolevBaseline j f := by
  simp only [sobolevMoment, sobolevBaseline, Nat.add_zero]

theorem sobolevMoment_sq (j k : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    sobolevMoment j k f ^ 2 = ∑ a ∈ Finset.range (j + 1),
      lpNorm (iteratedDeriv (a + k) f) 2 volume ^ 2 := by
  unfold sobolevMoment
  rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => integral_nonneg (fun x => sq_nonneg _))]
  apply Finset.sum_congr rfl
  intro a _
  exact (Nls.lpNorm_two_sq _ (memLp_iteratedDeriv_of_hasCompactSupport hf hc (a + k) 2)).symm

/-- Finite-sum Cauchy-Schwarz and compact-support integration by parts give
the same integer moment interpolation as Fourier-space Hölder. -/
theorem sobolevMoment_logConvex (j : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) :
    sobolevMoment j (k + 1) f ^ 2 ≤ sobolevMoment j k f * sobolevMoment j (k + 2) f := by
  let z : ℕ → ℕ → ℝ := fun a k => lpNorm (iteratedDeriv (a + k) f) 2 volume
  have hz (a k : ℕ) : 0 ≤ z a k := lpNorm_nonneg
  have hmid (a : ℕ) : z a (k + 1) ^ 2 ≤ z a k * z a (k + 2) := by
    simpa only [z, Nat.add_assoc, SmoothField.ofContDiff] using
      Nls.derivativeL2_logConvex (SmoothField.ofContDiff f hf) hc (a + k)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (j + 1))
    (fun a => z a k) (fun a => z a (k + 2))
  have hp : (∑ a ∈ Finset.range (j + 1), z a k * z a (k + 2)) ≤
      sobolevMoment j k f * sobolevMoment j (k + 2) f := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun a _ => mul_nonneg (hz a k) (hz a (k + 2))))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow]
    change _ ≤ sobolevMoment j k f ^ 2 * sobolevMoment j (k + 2) f ^ 2
    rw [sobolevMoment_sq j k f hf hc, sobolevMoment_sq j (k + 2) f hf hc]
    exact hcs
  calc
    _ = ∑ a ∈ Finset.range (j + 1), z a (k + 1) ^ 2 := sobolevMoment_sq j (k + 1) f hf hc
    _ ≤ ∑ a ∈ Finset.range (j + 1), z a k * z a (k + 2) :=
      Finset.sum_le_sum fun a _ => hmid a
    _ ≤ _ := hp

/-- Extract the k-th nonnegative coefficient from the actual shared shifted
factorial square, before any toReal conversion. -/
theorem sobolevMoment_weight_le_shiftedNorm (j k : ℕ) (aH rho : ℝ)
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    PositiveEnergy.weight 4 aH rho k * ENNReal.ofReal (sobolevMoment j k f ^ 2) ≤
      shiftedFactorialNormSq j aH rho f hf := by
  have hder (a : ℕ) : iteratedDeriv k (iteratedDeriv a f) = iteratedDeriv (a + k) f := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      Nat.add_comm a k, Function.iterate_add_apply]
  have he (a : ℕ) : (∫⁻ x in Set.univ,
      ENNReal.ofReal (‖iteratedDeriv (a + k) f x‖ ^ 2)) =
        ENNReal.ofReal (∫ x : ℝ, ‖iteratedDeriv (a + k) f x‖ ^ 2) := by
    rw [Measure.restrict_univ]
    have hm := memLp_iteratedDeriv_of_hasCompactSupport hf hc (a + k) 2
    exact (ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
      (Filter.Eventually.of_forall (fun x => sq_nonneg _))).symm
  have hterm (a : ℕ) : PositiveEnergy.weight 4 aH rho k *
      ENNReal.ofReal (∫ x : ℝ, ‖iteratedDeriv (a + k) f x‖ ^ 2) ≤
        factorialNormSq aH rho Set.univ (differentiatedField f hf a) := by
    have hh := ENNReal.le_tsum (f := fun r : ℕ => PositiveEnergy.weight 4 aH rho r *
      ∫⁻ x in Set.univ, ENNReal.ofReal (‖iteratedDeriv r (iteratedDeriv a f) x‖ ^ 2)) k
    simpa only [hder, he, factorialNormSq, PositiveEnergy.factorialDerivativeNormSq,
      differentiatedField, SmoothField.ofContDiff] using hh
  have hs := Finset.sum_le_sum (s := Finset.range (j + 1)) (fun a _ => hterm a)
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
    (fun a _ => integral_nonneg (fun x => sq_nonneg _))] at hs
  have hsqrt : sobolevMoment j k f ^ 2 =
      ∑ a ∈ Finset.range (j + 1), ∫ x : ℝ, ‖iteratedDeriv (a + k) f x‖ ^ 2 := by
    exact Real.sq_sqrt (Finset.sum_nonneg (fun a _ => integral_nonneg (fun x => sq_nonneg _)))
  rw [hsqrt]
  exact hs

/-- The finite moment estimate, with the radius retained exactly. -/
theorem sobolevMoment_sq_le_factorial (j k : ℕ) (aH rho : ℝ) (hrho : 0 < rho)
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hM : shiftedFactorialNormSq j aH rho f hf < ⊤) :
    sobolevMoment j k f ^ 2 ≤
      (finiteNormSqrt ⟨shiftedFactorialNormSq j aH rho f hf, hM⟩) ^ 2 *
        rho ^ (-((2 * k : ℕ) : ℤ)) *
          ((k.factorial : ℝ) ^ (4 : ℝ) * ((k : ℝ) + 1) ^ aH) := by
  have hh := ENNReal.toReal_mono hM.ne
    (sobolevMoment_weight_le_shiftedNorm j k aH rho f hf hc)
  have hnorm : 0 ≤ sobolevMoment j k f ^ 2 := sq_nonneg _
  rw [ENNReal.toReal_mul, PositiveEnergy.weight, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hnorm] at hh
  have hden : 0 < (k.factorial : ℝ) ^ (4 : ℝ) * ((k : ℝ) + 1) ^ aH := by positivity
  have hr : 0 < rho ^ (2 * k) := pow_pos hrho _
  unfold finiteNormSqrt
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, zpow_neg, zpow_natCast]
  have hh' : rho ^ (2 * k) * sobolevMoment j k f ^ 2 ≤
      (shiftedFactorialNormSq j aH rho f hf).toReal *
        ((k.factorial : ℝ) ^ (4 : ℝ) * ((k : ℝ) + 1) ^ aH) := by
    exact (div_le_iff₀ hden).mp (by simpa only [div_mul_eq_mul_div] using hh)
  have hfinal : sobolevMoment j k f ^ 2 ≤
      ((shiftedFactorialNormSq j aH rho f hf).toReal *
        ((k.factorial : ℝ) ^ (4 : ℝ) * ((k : ℝ) + 1) ^ aH)) / rho ^ (2 * k) :=
    (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hh')
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hfinal

theorem logConvex_le_sum_endpoints (A : ℕ → ℝ) (hn : ∀ k, 0 ≤ A k)
    (hc : ∀ k, A (k + 1) ^ 2 ≤ A k * A (k + 2))
    (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) : A k ≤ A 0 + A m := by
  by_cases hk0 : k = 0
  · subst k
    exact le_add_of_nonneg_right (hn m)
  by_cases hkm : k = m
  · subst k
    exact le_add_of_nonneg_left (hn 0)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have ht0 : 0 ≤ (k : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hmR.le
  have ht1 : (k : ℝ) / m ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hk)
  have hi := NlsGge.Hierarchy.Positive.le_of_nonneg_neighbor_bound A m 1 zero_lt_one
    (fun i _ => hn i) (fun i hi _ => by
      simpa only [one_mul, (show i - 1 + 1 = i by omega),
        (show i - 1 + 2 = i + 1 by omega)] using hc (i - 1))
    k (by omega) (by omega)
  simp only [Real.one_rpow, one_mul] at hi
  have hg := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht1) ht0 (hn 0) (hn m)
    (show 1 - (k : ℝ) / m + (k : ℝ) / m = 1 by ring)
  have hprod1 := mul_nonneg ht0 (hn 0)
  have hprod2 := mul_nonneg (sub_nonneg.mpr ht1) (hn m)
  linarith only [hi, hg, hprod1, hprod2]

theorem sobolevBaseline_le_moments (j d : ℕ) (hd : 1 ≤ d)
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    sobolevBaseline (j + d) f ≤ Real.sqrt ((j + d : ℕ) + 1 : ℝ) *
      (sobolevBaseline j f + sobolevMoment j d f) := by
  let A : ℕ → ℝ := fun k => lpNorm (iteratedDeriv k f) 2 volume
  have hA (k : ℕ) : 0 ≤ A k := lpNorm_nonneg
  have hconv (k : ℕ) : A (k + 1) ^ 2 ≤ A k * A (k + 2) := by
    simpa only [A, SmoothField.ofContDiff] using
      Nls.derivativeL2_logConvex (SmoothField.ofContDiff f hf) hc k
  have h0 : A 0 ≤ sobolevBaseline j f := by
    rw [← sobolevMoment_zero]
    apply (sq_le_sq₀ (hA 0) (Real.sqrt_nonneg _)).mp
    change A 0 ^ 2 ≤ sobolevMoment j 0 f ^ 2
    rw [sobolevMoment_sq j 0 f hf hc]
    exact Finset.single_le_sum
      (f := fun a : ℕ => lpNorm (iteratedDeriv (a + 0) f) 2 volume ^ 2)
      (fun a _ => sq_nonneg _)
      (show 0 ∈ Finset.range (j + 1) by simp)
  have htop : A (j + d) ≤ sobolevMoment j d f := by
    apply (sq_le_sq₀ (hA _) (Real.sqrt_nonneg _)).mp
    change A (j + d) ^ 2 ≤ sobolevMoment j d f ^ 2
    rw [sobolevMoment_sq j d f hf hc]
    exact Finset.single_le_sum
      (f := fun a : ℕ => lpNorm (iteratedDeriv (a + d) f) 2 volume ^ 2)
      (fun a _ => sq_nonneg _)
      (show j ∈ Finset.range (j + 1) by simp)
  have hall (k : ℕ) (hk : k ≤ j + d) : A k ≤ sobolevBaseline j f + sobolevMoment j d f :=
    (logConvex_le_sum_endpoints A hA hconv (j + d) k (by omega) hk).trans (add_le_add h0 htop)
  have hb0 : 0 ≤ sobolevBaseline j f := Real.sqrt_nonneg _
  have hm0 : 0 ≤ sobolevMoment j d f := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  change sobolevMoment (j + d) 0 f ^ 2 ≤
    (Real.sqrt ((j + d : ℕ) + 1 : ℝ) * (sobolevBaseline j f + sobolevMoment j d f)) ^ 2
  rw [mul_pow, sobolevMoment_sq (j + d) 0 f hf hc,
    Real.sq_sqrt (by positivity : 0 ≤ ((j + d : ℕ) + 1 : ℝ))]
  calc
    _ ≤ ∑ k ∈ Finset.range (j + d + 1),
        (sobolevBaseline j f + sobolevMoment j d f) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      exact pow_le_pow_left₀ (hA _) (hall k (by have hh := Finset.mem_range.mp hk; omega)) 2
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]

theorem sobolevMoment_log_bound (j d : ℕ) (hd : 1 ≤ d) (aH rho : ℝ) (haH : 0 ≤ aH)
    (hrho : 0 < rho) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hM : shiftedFactorialNormSq j aH rho f hf < ⊤)
    (hb : 0 < sobolevBaseline j f)
    (hbM : sobolevBaseline j f ≤ finiteNormSqrt ⟨shiftedFactorialNormSq j aH rho f hf, hM⟩) :
    sobolevMoment j d f ≤
      (Real.exp (d : ℝ) * (2 : ℝ) ^ (aH * (d : ℝ) / 2) * (d : ℝ) ^ (2 * d)) *
        rho ^ (-(d : ℤ)) * sobolevBaseline j f *
          (1 + Real.log (finiteNormSqrt ⟨shiftedFactorialNormSq j aH rho f hf, hM⟩ /
            sobolevBaseline j f)) ^ (2 * d) := by
  let A : ℕ → ℝ := fun k => rho ^ k * sobolevMoment j k f
  have hAn (k : ℕ) : 0 ≤ A k := mul_nonneg (pow_nonneg hrho.le _) (Real.sqrt_nonneg _)
  have hAc (k : ℕ) : A (k + 1) ^ 2 ≤ A k * A (k + 2) := by
    have hh := mul_le_mul_of_nonneg_left (sobolevMoment_logConvex j f hf hc k)
      (show 0 ≤ rho ^ k * rho ^ (k + 2) by positivity)
    dsimp only [A]
    convert hh using 1 <;> simp only [pow_succ, mul_pow] <;> ring
  have hterm (k : ℕ) : A k ^ 2 ≤
      (finiteNormSqrt ⟨shiftedFactorialNormSq j aH rho f hf, hM⟩) ^ 2 *
        ((k.factorial : ℝ) ^ (4 : ℝ) * ((k : ℝ) + 1) ^ aH) := by
    have hh := mul_le_mul_of_nonneg_left (sobolevMoment_sq_le_factorial j k aH rho hrho f hf hc hM)
      (pow_nonneg hrho.le (2 * k))
    dsimp only [A]
    have hpow : (rho ^ k) ^ 2 = rho ^ (2 * k) := by rw [← pow_mul, Nat.mul_comm]
    rw [mul_pow, hpow]
    refine hh.trans_eq ?_
    rw [zpow_neg, zpow_natCast]
    field_simp
  have hh := factorial_order_log_bound aH haH d hd A hAn hAc
    (sobolevBaseline j f) (finiteNormSqrt ⟨shiftedFactorialNormSq j aH rho f hf, hM⟩)
    hb (by simp only [A, pow_zero, one_mul, sobolevMoment_zero]) hbM hterm
  dsimp only [A] at hh
  let R : ℝ := (Real.exp (d : ℝ) * (2 : ℝ) ^ (aH * (d : ℝ) / 2) * (d : ℝ) ^ (2 * d)) *
    sobolevBaseline j f *
      (1 + Real.log (finiteNormSqrt ⟨shiftedFactorialNormSq j aH rho f hf, hM⟩ / sobolevBaseline j f)) ^ (2 * d)
  have hdiv : sobolevMoment j d f ≤ R / rho ^ d :=
    (le_div_iff₀ (pow_pos hrho d)).mpr (by simpa only [R, mul_comm] using hh)
  rw [zpow_neg, zpow_natCast]
  simpa only [R, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv

theorem factorial_interpolation_fixed_sobolev_baseline
    (j d : ℕ) (hd : 1 ≤ d) (aH : ℝ) (haH : 2 < aH) :
    ∃ C : ℝ, 0 < C ∧
      ∀ rho : ℝ, 0 < rho → rho ≤ 1 →
      ∀ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f), HasCompactSupport f →
      ∀ hM : shiftedFactorialNormSq j aH rho f hf < ⊤,
      let b := sobolevBaseline j f
      let M := finiteNormSqrt ⟨shiftedFactorialNormSq j aH rho f hf, hM⟩
      0 < b → b ≤ M →
        sobolevBaseline (j + d) f ≤
          C * rho ^ (-(d : ℤ)) * b * (1 + Real.log (M / b)) ^ (2 * d) := by
  let C0 : ℝ := Real.exp (d : ℝ) * (2 : ℝ) ^ (aH * (d : ℝ) / 2) * (d : ℝ) ^ (2 * d)
  let C1 : ℝ := Real.sqrt ((j + d : ℕ) + 1 : ℝ)
  have hdR : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  refine ⟨C1 * (1 + C0), by positivity, fun rho hrho hrho1 f hf hc hM => ?_⟩
  dsimp only
  intro hb hbM
  let b := sobolevBaseline j f
  let M := finiteNormSqrt ⟨shiftedFactorialNormSq j aH rho f hf, hM⟩
  have hlog : 0 ≤ Real.log (M / b) := Real.log_nonneg ((one_le_div hb).mpr hbM)
  have hp : 1 ≤ (1 + Real.log (M / b)) ^ (2 * d) :=
    one_le_pow₀ (by linarith only [hlog])
  have hr : 1 ≤ rho ^ (-(d : ℤ)) := one_le_zpow_of_nonpos₀ hrho hrho1 (by omega)
  let V : ℝ := rho ^ (-(d : ℤ)) * b * (1 + Real.log (M / b)) ^ (2 * d)
  have hbV : b ≤ V := by
    have h1 := mul_le_mul_of_nonneg_right hr hb.le
    have h2 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ rho ^ (-(d : ℤ)) * b)
    dsimp only [V]
    nlinarith only [h1, h2]
  have hD : sobolevMoment j d f ≤ C0 * V := by
    have hh := sobolevMoment_log_bound j d hd aH rho (by linarith only [haH])
      hrho f hf hc hM hb hbM
    simpa only [C0, V, b, M, mul_assoc] using hh
  calc
    sobolevBaseline (j + d) f ≤ C1 * (b + sobolevMoment j d f) :=
      sobolevBaseline_le_moments j d hd f hf hc
    _ ≤ C1 * (V + C0 * V) := mul_le_mul_of_nonneg_left (add_le_add hbV hD) hC1.le
    _ = _ := by dsimp only [V, b, M]; ring

end NlsGge.InfiniteVolume.Hierarchy
