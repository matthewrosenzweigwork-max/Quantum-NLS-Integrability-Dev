/-
Provider-free half of `LLFP-S2-001` (support-only, not rooted, no node credit): the periodic Sobolev embedding
at the level used by the node's third proof step ("Use periodic Sobolev embedding at arbitrarily high order to
obtain all derivatives continuous").  Nothing here mentions the Birkhoff map; no contract field is used.

* `H^s(T_L)` is the set of `u in L^2(T_L)` whose orthonormal period-`L` Fourier coefficients
  (`periodFourierCoefficient`, F0-020; `sum |u^_n|^2 = ||u||^2`) satisfy `sum (1+xi_n^2)^s |u^_n|^2 < infty`,
  `xi_n = 2 pi n / L` (the same definition as the `H^s(T_L)` of the Q3-009 conditional node; the names are
  distinct so that both branches can be merged).
* `LLFPS2001_sobolev_of_intMoments`: integer moments `sum (1+n^2)^m |u^_n|^2 < infty` for all `m : N` give
  `u in H^s` for every real `s >= 0`; `LLFPS2001_intMoments_of_sobolev` is the converse.
* `LLFPS2001_smooth_of_intMoments`: such `u` is (a.e. equal to) the class of a smooth `L`-periodic
  `U : R -> C`, `U t = L^(-1/2) sum_n u^_n exp(2 pi i n t / L)`.

Aux names `LLFPCond_aux_S2001_*`.
-/
import LiebLiniger.FixedPeriod.Quantum.PeriodFourierConvention
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory NlsGge.Pilot Filter Topology
open LiebLiniger.FixedPeriod.Quantum
open scoped ENNReal ContDiff

/-! ### `H^s(T_L)` through orthonormal Fourier coefficients -/

/-- The Sobolev multiplier `(1 + xi_n^2)^(s/2)`, `xi_n = 2 pi n / L`. -/
def LLFPS2001SobolevWeight (L s : ℝ) (n : ℤ) : ℝ :=
  (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ (s / 2)

/-- The weighted orthonormal Fourier coefficients `((1+xi_n^2)^(s/2) u^_n)_n` of `u in L^2(T_L)`. -/
def LLFPS2001SobolevSeq (L : ℝ) [Fact (0 < L)] (s : ℝ) (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ℤ → ℂ :=
  fun n => (LLFPS2001SobolevWeight L s n : ℂ) * periodFourierCoefficient L u n

/-- `u in H^s(T_L)`: the weighted orthonormal Fourier coefficients are square summable. -/
def LLFPS2001IsInSobolev (L : ℝ) [Fact (0 < L)] (s : ℝ) (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Prop :=
  Memℓp (LLFPS2001SobolevSeq L s u) 2

theorem LLFPCond_aux_S2001_memℓp_two_iff (x : ℤ → ℂ) :
    Memℓp x 2 ↔ Summable (fun n : ℤ => ‖x n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

theorem LLFPCond_aux_S2001_weight_sq (L s : ℝ) (n : ℤ) :
    LLFPS2001SobolevWeight L s n ^ 2 = (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ s := by
  unfold LLFPS2001SobolevWeight
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  push_cast
  ring

theorem LLFPCond_aux_S2001_isInSobolev_iff (L : ℝ) [Fact (0 < L)] (s : ℝ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    LLFPS2001IsInSobolev L s u ↔
      Summable (fun n : ℤ => (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ s * ‖periodFourierCoefficient L u n‖ ^ 2) := by
  unfold LLFPS2001IsInSobolev
  rw [LLFPCond_aux_S2001_memℓp_two_iff]
  refine summable_congr (fun n => ?_)
  show ‖(LLFPS2001SobolevWeight L s n : ℂ) * periodFourierCoefficient L u n‖ ^ 2 = _
  have hw : 0 ≤ LLFPS2001SobolevWeight L s n := Real.rpow_nonneg (by positivity) _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, mul_pow,
    LLFPCond_aux_S2001_weight_sq]

theorem LLFPCond_aux_S2001_bracket_le (a x : ℝ) : 1 + (a * x) ^ 2 ≤ (1 + a ^ 2) * (1 + x ^ 2) := by
  nlinarith [sq_nonneg a, sq_nonneg x, sq_nonneg (a * x)]

/-- `(1+xi_n^2)^m <= K^m (1+n^2)^m` with `K = 1 + (2 pi / L)^2`. -/
theorem LLFPCond_aux_S2001_xi_le (L : ℝ) (m : ℕ) (n : ℤ) :
    (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ m ≤
      (1 + (2 * Real.pi / L) ^ 2) ^ m * (1 + (n : ℝ) ^ 2) ^ m := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  have h := LLFPCond_aux_S2001_bracket_le (2 * Real.pi / L) (n : ℝ)
  have e : 2 * Real.pi / L * (n : ℝ) = 2 * Real.pi * (n : ℝ) / L := by ring
  rwa [e] at h

/-- `(1+n^2)^m <= K'^m (1+xi_n^2)^m` with `K' = 1 + (L / 2 pi)^2`. -/
theorem LLFPCond_aux_S2001_n_le (L : ℝ) (hL : 0 < L) (m : ℕ) (n : ℤ) :
    (1 + (n : ℝ) ^ 2) ^ m ≤
      (1 + (L / (2 * Real.pi)) ^ 2) ^ m * (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ m := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  have h := LLFPCond_aux_S2001_bracket_le (L / (2 * Real.pi)) (2 * Real.pi * (n : ℝ) / L)
  have hpi := Real.pi_pos
  have e : L / (2 * Real.pi) * (2 * Real.pi * (n : ℝ) / L) = (n : ℝ) := by field_simp
  rwa [e] at h

/-- Integer moments give every real Sobolev order (`s <= ceil s`). -/
theorem LLFPS2001_sobolev_of_intMoments (L : ℝ) [Fact (0 < L)]
    (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (hm : ∀ m : ℕ, Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ m * ‖periodFourierCoefficient L u n‖ ^ 2))
    (s : ℝ) (_hs : 0 ≤ s) : LLFPS2001IsInSobolev L s u := by
  rw [LLFPCond_aux_S2001_isInSobolev_iff]
  set m : ℕ := ⌈s⌉₊
  have hsm : s ≤ (m : ℝ) := Nat.le_ceil s
  refine ((hm m).mul_left ((1 + (2 * Real.pi / L) ^ 2) ^ m)).of_nonneg_of_le
    (fun n => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) (fun n => ?_)
  have h1 : (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ s ≤ (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (2 * Real.pi * (n : ℝ) / L)]) hsm
  rw [Real.rpow_natCast] at h1
  have h2 := LLFPCond_aux_S2001_xi_le L m n
  calc (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ s * ‖periodFourierCoefficient L u n‖ ^ 2
      ≤ ((1 + (2 * Real.pi / L) ^ 2) ^ m * (1 + (n : ℝ) ^ 2) ^ m) * ‖periodFourierCoefficient L u n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)
    _ = _ := by ring

/-- Converse: membership in every `H^k` gives the integer moments. -/
theorem LLFPS2001_intMoments_of_sobolev (L : ℝ) [Fact (0 < L)]
    (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (hS : ∀ s : ℝ, 0 ≤ s → LLFPS2001IsInSobolev L s u) (m : ℕ) :
    Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ m * ‖periodFourierCoefficient L u n‖ ^ 2) := by
  have hL : 0 < L := Fact.out
  have h := (LLFPCond_aux_S2001_isInSobolev_iff L (m : ℝ) u).1 (hS m (Nat.cast_nonneg m))
  simp only [Real.rpow_natCast] at h
  refine (h.mul_left ((1 + (L / (2 * Real.pi)) ^ 2) ^ m)).of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (sq_nonneg _)) (fun n => ?_)
  calc (1 + (n : ℝ) ^ 2) ^ m * ‖periodFourierCoefficient L u n‖ ^ 2
      ≤ ((1 + (L / (2 * Real.pi)) ^ 2) ^ m * (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ m) *
          ‖periodFourierCoefficient L u n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (LLFPCond_aux_S2001_n_le L hL m n) (sq_nonneg _)
    _ = _ := by ring

/-! ### Termwise differentiation of rapidly convergent Fourier series -/

/-- The frequency `2 pi i n / L` of the mode `n`. -/
def LLFPS2001Freq (L : ℝ) (n : ℤ) : ℂ := 2 * Real.pi * Complex.I * n / L

/-- The Fourier series `t |-> sum_n a_n exp(2 pi i n t / L)`. -/
def LLFPS2001Series (L : ℝ) (a : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℤ, a n * Complex.exp (LLFPS2001Freq L n * t)

theorem LLFPCond_aux_S2001_norm_exp (L : ℝ) (n : ℤ) (t : ℝ) :
    ‖Complex.exp (LLFPS2001Freq L n * t)‖ = 1 := by
  have : LLFPS2001Freq L n * (t : ℂ) = ((2 * Real.pi * (n : ℝ) * t / L : ℝ) : ℂ) * Complex.I := by
    unfold LLFPS2001Freq
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem LLFPCond_aux_S2001_norm_freq (L : ℝ) (hL : 0 < L) (n : ℤ) :
    ‖LLFPS2001Freq L n‖ = 2 * Real.pi * |(n : ℝ)| / L := by
  unfold LLFPS2001Freq
  rw [norm_div, norm_mul, norm_mul, norm_mul]
  simp [abs_of_pos hL, abs_of_pos Real.pi_pos]

theorem LLFPCond_aux_S2001_hasDerivAt_mode (L : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (LLFPS2001Freq L n * t))
      (LLFPS2001Freq L n * Complex.exp (LLFPS2001Freq L n * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h2 := (h1.const_mul (LLFPS2001Freq L n)).cexp
  simpa [mul_comm] using h2

/-- A Fourier series with all weighted coefficient sums finite is `C^k` for every `k`, and its derivative is the
series with coefficients `(2 pi i n / L) a_n`. -/
theorem LLFPS2001_series_contDiff (L : ℝ) (a : ℤ → ℂ)
    (ha : ∀ k : ℕ, Summable (fun n : ℤ => ‖LLFPS2001Freq L n‖ ^ k * ‖a n‖)) :
    ∀ k : ℕ, ContDiff ℝ (k : ℕ∞ω) (LLFPS2001Series L a) := by
  intro k
  induction k generalizing a with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    refine continuous_tsum (u := fun n => ‖a n‖) (fun n => ?_) (by simpa using ha 0) (fun n t => ?_)
    · fun_prop
    · rw [norm_mul, LLFPCond_aux_S2001_norm_exp, mul_one]
  | succ k ih =>
    have ha' : ∀ j : ℕ, Summable (fun n : ℤ => ‖LLFPS2001Freq L n‖ ^ j * ‖LLFPS2001Freq L n * a n‖) := by
      intro j
      refine (ha (j + 1)).congr (fun n => ?_)
      rw [norm_mul, pow_succ]
      ring
    have hderiv : ∀ t : ℝ, HasDerivAt (LLFPS2001Series L a)
        (LLFPS2001Series L (fun n => LLFPS2001Freq L n * a n) t) t := by
      intro t
      have h := hasDerivAt_tsum (𝕜 := ℝ) (u := fun n => ‖LLFPS2001Freq L n‖ * ‖a n‖)
        (g := fun n t => a n * Complex.exp (LLFPS2001Freq L n * t))
        (g' := fun n t => LLFPS2001Freq L n * a n * Complex.exp (LLFPS2001Freq L n * t))
        (by simpa using ha 1)
        (fun n y => by
          have := (LLFPCond_aux_S2001_hasDerivAt_mode L n y).const_mul (a n)
          convert this using 1
          ring)
        (fun n y => by
          rw [norm_mul, norm_mul, LLFPCond_aux_S2001_norm_exp, mul_one])
        (y₀ := 0)
        (by
          refine Summable.of_norm_bounded (g := fun n => ‖a n‖) (by simpa using ha 0) (fun n => ?_)
          rw [norm_mul, LLFPCond_aux_S2001_norm_exp, mul_one]) t
      exact h
    have hdiff : Differentiable ℝ (LLFPS2001Series L a) := fun t => (hderiv t).differentiableAt
    have hd : deriv (LLFPS2001Series L a) = LLFPS2001Series L (fun n => LLFPS2001Freq L n * a n) :=
      funext fun t => (hderiv t).deriv
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun h => ?_, ?_⟩
    · exact absurd h (by simp)
    · rw [hd]
      exact ih _ ha'

/-! ### The sum of a rapidly convergent Fourier series represents the `L^2` function -/

private theorem LLFPCond_aux_S2001_haar_coeff (L : ℝ) [Fact (0 < L)]
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (m : ℤ) :
    fourierCoeff (physicalHaarL2Equiv L u) m = periodFourierCoefficient L u m := by
  rw [congrFun (fourierCoeff_congr_ae (physicalHaarL2Equiv_coeFn L u)) m,
    fourierCoeff.const_mul]
  rfl

/-- If `sum |u^_n| < infty` then `u` is a.e. equal to the continuous function `L^(-1/2) sum u^_n e_n`
(`e_n(x) = exp(2 pi i n x / L)`, the mathlib `fourier n`). -/
theorem LLFPCond_aux_S2001_ae_eq_series (L : ℝ) [Fact (0 < L)]
    (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (h1 : Summable (fun n : ℤ => ‖periodFourierCoefficient L u n‖)) :
    ∃ g : C(AddCircle L, ℂ),
      (∀ x : AddCircle L, HasSum (fun n : ℤ => periodFourierCoefficient L u n * fourier n x) (g x)) ∧
      (u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] fun x => (Real.sqrt L : ℂ)⁻¹ * g x := by
  have hL : 0 < L := Fact.out
  set c : ℤ → ℂ := periodFourierCoefficient L u with hc
  let f : ℤ → C(AddCircle L, ℂ) := fun n => c n • fourier n
  have hf : Summable f := by
    refine Summable.of_norm ?_
    refine h1.congr (fun n => ?_)
    simp only [f, norm_smul, fourier_norm, mul_one, hc]
  set g : C(AddCircle L, ℂ) := ∑' n, f n with hg
  have hgs : HasSum f g := hf.hasSum
  refine ⟨g, fun x => ?_, ?_⟩
  · have := hgs.mapL (ContinuousMap.evalCLM ℂ x)
    simpa [f] using this
  · set v := physicalHaarL2Equiv L u with hv
    have hLp : HasSum (fun n => c n • fourierLp 2 n) (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g) := by
      have := hgs.mapL (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure (AddCircle L)) ℂ)
      convert this using 2 with n
      simp [f, fourierLp]
    have hvs := hasSum_fourier_series_L2 v
    have hcoef : ∀ n, fourierCoeff v n = c n := fun n => LLFPCond_aux_S2001_haar_coeff L u n
    simp only [hcoef] at hvs
    have heq : v = ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g := hvs.unique hLp
    have hae1 : v =ᵐ[AddCircle.haarAddCircle] fun x => (Real.sqrt L : ℂ) * u x :=
      physicalHaarL2Equiv_coeFn L u
    have hae2 : v =ᵐ[AddCircle.haarAddCircle] g := by
      rw [heq]
      exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle g
    have hae3 : ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure (AddCircle L)),
        u x = (Real.sqrt L : ℂ)⁻¹ * g x := by
      filter_upwards [hae1, hae2] with x h1x h2x
      have hs : (Real.sqrt L : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
      rw [← h2x, h1x]
      field_simp
    have hvol : ae (volume : Measure (AddCircle L)) = ae (AddCircle.haarAddCircle : Measure (AddCircle L)) := by
      rw [AddCircle.volume_eq_smul_haarAddCircle,
        Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr hL).ne']
    rw [Filter.EventuallyEq, hvol]
    exact hae3

/-- **Periodic Sobolev embedding at all orders (provider-free).**  If the integer moments
`sum (1+n^2)^m |u^_n|^2` are finite for every `m`, then `u` is the class of a smooth `L`-periodic function
`U : R -> C`, i.e. `U` is `C^infty`, `U (t + L) = U t`, and `u` is a.e. equal to the induced function on
`AddCircle L`. -/
theorem LLFPS2001_smooth_of_intMoments (L : ℝ) [Fact (0 < L)]
    (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (hm : ∀ m : ℕ, Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ m * ‖periodFourierCoefficient L u n‖ ^ 2)) :
    ∃ U : ℝ → ℂ, ContDiff ℝ ∞ U ∧ ∃ hper : Function.Periodic U L,
      (u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] hper.lift := by
  have hL : 0 < L := Fact.out
  set c : ℤ → ℂ := periodFourierCoefficient L u with hc
  -- `sum |xi|^k |c_n| < infty` from the integer moments
  have hsum1 : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) := by
    refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => 1 / (n : ℝ) ^ 2)
      (Real.summable_one_div_int_pow.mpr one_lt_two) ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset (fun n hn => ?_)
    by_contra hne
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from hne)
    apply hn
    simp only [Real.norm_eq_abs, one_div]
    have hp : 0 < (n : ℝ) ^ 2 := by positivity
    rw [abs_of_pos (by positivity)]
    exact inv_anti₀ hp (by linarith)
  have hdec : ∀ k : ℕ, Summable (fun n : ℤ => ‖LLFPS2001Freq L n‖ ^ k * ‖c n‖) := by
    intro k
    set A : ℝ := 2 * Real.pi / L with hA
    have hA0 : 0 ≤ A := by positivity
    have hbound : ∀ n : ℤ, ‖LLFPS2001Freq L n‖ ^ k * ‖c n‖ ≤
        A ^ k / 2 * ((1 + (n : ℝ) ^ 2) ^ (k + 1) * ‖c n‖ ^ 2 + (1 + (n : ℝ) ^ 2)⁻¹) := by
      intro n
      have hnf : ‖LLFPS2001Freq L n‖ = A * |(n : ℝ)| := by
        rw [LLFPCond_aux_S2001_norm_freq L hL n, hA]
        ring
      set b : ℝ := 1 + (n : ℝ) ^ 2 with hb
      have hb1 : 1 ≤ b := by rw [hb]; nlinarith [sq_nonneg (n : ℝ)]
      have hb0 : 0 < b := by linarith
      set t : ℝ := |(n : ℝ)| ^ k * ‖c n‖ with ht
      have ht0 : 0 ≤ t := by positivity
      have htsq : t ^ 2 ≤ b ^ k * ‖c n‖ ^ 2 := by
        rw [ht, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) ?_ k) (sq_nonneg _)
        rw [hb]; linarith
      have key : 2 * t ≤ b * t ^ 2 + b⁻¹ := by
        have : 0 ≤ (b * t - 1) ^ 2 := sq_nonneg _
        have h2 : 2 * t * b ≤ b * (b * t ^ 2) + 1 := by nlinarith
        calc 2 * t = (2 * t * b) / b := by field_simp
          _ ≤ (b * (b * t ^ 2) + 1) / b := by gcongr
          _ = b * t ^ 2 + b⁻¹ := by field_simp
      have e1 : ‖LLFPS2001Freq L n‖ ^ k * ‖c n‖ = A ^ k * t := by
        rw [hnf, mul_pow, ht]; ring
      rw [e1]
      have h3 : b * t ^ 2 ≤ b ^ (k + 1) * ‖c n‖ ^ 2 := by
        calc b * t ^ 2 ≤ b * (b ^ k * ‖c n‖ ^ 2) := mul_le_mul_of_nonneg_left htsq hb0.le
          _ = b ^ (k + 1) * ‖c n‖ ^ 2 := by ring
      have hpA : 0 ≤ A ^ k := pow_nonneg hA0 k
      calc A ^ k * t = A ^ k / 2 * (2 * t) := by ring
        _ ≤ A ^ k / 2 * (b * t ^ 2 + b⁻¹) := by gcongr
        _ ≤ A ^ k / 2 * (b ^ (k + 1) * ‖c n‖ ^ 2 + b⁻¹) := by gcongr
    refine Summable.of_nonneg_of_le (fun n => by positivity) hbound ?_
    exact ((hm (k + 1)).add hsum1).mul_left (A ^ k / 2)
  have h1 : Summable (fun n : ℤ => ‖c n‖) := by simpa using hdec 0
  obtain ⟨g, hg, hae⟩ := LLFPCond_aux_S2001_ae_eq_series L u h1
  have hU : ∀ t : ℝ, (Real.sqrt L : ℂ)⁻¹ * g (t : AddCircle L) =
      (Real.sqrt L : ℂ)⁻¹ * LLFPS2001Series L c t := by
    intro t
    congr 1
    have := (hg (t : AddCircle L)).tsum_eq
    rw [← this]
    unfold LLFPS2001Series
    refine tsum_congr (fun n => ?_)
    rw [fourier_coe_apply]
    congr 2
    unfold LLFPS2001Freq
    ring
  have hper : Function.Periodic (fun t : ℝ => (Real.sqrt L : ℂ)⁻¹ * g (t : AddCircle L)) L := by
    intro t
    simp only [AddCircle.coe_add_period]
  refine ⟨fun t => (Real.sqrt L : ℂ)⁻¹ * g (t : AddCircle L), ?_, hper, ?_⟩
  · rw [contDiff_infty]
    intro k
    have hk := LLFPS2001_series_contDiff L c hdec k
    have : (fun t : ℝ => (Real.sqrt L : ℂ)⁻¹ * g (t : AddCircle L)) =
        fun t => (Real.sqrt L : ℂ)⁻¹ * LLFPS2001Series L c t := funext hU
    rw [this]
    exact contDiff_const.mul hk
  · have hlift : hper.lift = fun x : AddCircle L => (Real.sqrt L : ℂ)⁻¹ * g x := by
      funext x
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact hper.lift_coe t
    rw [hlift]
    exact hae

end LiebLiniger.FixedPeriod.Conditional
