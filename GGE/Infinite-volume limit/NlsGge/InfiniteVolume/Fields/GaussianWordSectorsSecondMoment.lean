import NlsGge.InfiniteVolume.Fields.GaussianWordSectorsCoeffs

/-!
# DEF-GAUSSIAN-WORD-SECTORS, step (c): the `ε²` coefficient and its expectation

* `|∂ⁿ V̄|² = ‖wordJet n z‖²` (the `m = 1` component of step (a) is `(-i)^n ∂ⁿ V̄`).
* Coordinates of the countable proper-complex Gaussian law: `𝔼 z_m z̄_k = δ_{mk} / S(ξ_m)`.
  The cross terms vanish by independence and centring (`iIndepFun_infinitePi`), so the
  `x`-integral never has to be orthogonalised: the expectation is taken first, on the coordinate side.
* `𝔼 ∫₀ᴸ |∂ⁿV|² dx = ∑_m ξ_m^{2n} / q_m`, with `q_m` the coordinate variance.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ComplexConjugate ENNReal

noncomputable section

namespace NlsGge.Signed.Periodic

theorem iteratedDeriv_conj_fun (V : ℝ → ℂ) (n : ℕ) :
    iteratedDeriv n (fun y => conj (V y)) = fun x => conj (iteratedDeriv n V x) := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    funext x
    exact deriv.star (f := iteratedDeriv n V) (x := x)

/-- The `m = 1` `ε²`-term of step (a) has the same modulus as the `n`-th derivative of `V`. -/
theorem norm_iteratedDeriv_conj_eq (L : ℝ) (N : ℕ) (n : ℕ) (z : ℤ → ℂ) (x : ℝ) :
    ‖(-Complex.I) ^ n * iteratedDeriv n (fun y => conj (fourierPartial L N z y)) x‖
      = ‖wordJet L N n z x‖ := by
  rw [iteratedDeriv_conj_fun]
  dsimp only
  rw [iteratedDeriv_fourierPartial_eq_jet]
  simp [norm_mul, norm_pow]

/-- The `m`-th Fourier summand of `∂ⁿ(fourierPartial)` at `x`, without the coordinate. -/
def modeJet (L : ℝ) (n : ℕ) (m : ℤ) (x : ℝ) : ℂ :=
  (Real.sqrt L : ℂ)⁻¹ * ((Complex.I * (NlsGge.InfiniteVolume.freq L m : ℂ)) ^ n *
    Complex.exp (Complex.I * (NlsGge.InfiniteVolume.freq L m : ℂ) * (x : ℂ)))

theorem wordJet_eq_sum_modeJet (L : ℝ) (N n : ℕ) (z : ℤ → ℂ) (x : ℝ) :
    wordJet L N n z x = ∑ m ∈ NlsGge.Pilot.symmetricModes N, z m * modeJet L n m x := rfl

theorem norm_sq_modeJet (L : ℝ) (hL : 0 < L) (n : ℕ) (m : ℤ) (x : ℝ) :
    ‖modeJet L n m x‖ ^ 2 = (1 / L) * NlsGge.InfiniteVolume.freq L m ^ (2 * n) := by
  have hexp : ‖Complex.exp (Complex.I * (NlsGge.InfiniteVolume.freq L m : ℂ) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have h1 : ‖modeJet L n m x‖ = (Real.sqrt L)⁻¹ * |NlsGge.InfiniteVolume.freq L m| ^ n := by
    unfold modeJet
    rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, hexp, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg L)]
  have hsq : (|NlsGge.InfiniteVolume.freq L m| ^ n) ^ 2 =
      NlsGge.InfiniteVolume.freq L m ^ (2 * n) := by
    rw [← pow_mul, mul_comm n 2, pow_mul, sq_abs, ← pow_mul]
  rw [h1, mul_pow, inv_pow, Real.sq_sqrt hL.le, hsq, one_div]

theorem modeJet_mul_conj (L : ℝ) (hL : 0 < L) (n : ℕ) (m : ℤ) (x : ℝ) :
    modeJet L n m x * conj (modeJet L n m x) = ((1 / L * NlsGge.InfiniteVolume.freq L m ^ (2 * n) : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← norm_sq_modeJet L hL n m x]

theorem integral_modeJet_mul_conj (L : ℝ) (hL : 0 < L) (n : ℕ) (m : ℤ) :
    ∫ x in (0 : ℝ)..L, modeJet L n m x * conj (modeJet L n m x)
      = ((NlsGge.InfiniteVolume.freq L m ^ (2 * n) : ℝ) : ℂ) := by
  simp_rw [modeJet_mul_conj L hL n m]
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  field_simp

theorem integrable_coord_mul_conj (q : ℤ → ℝ) (m k : ℤ) :
    Integrable (fun z : ℤ → ℂ => z m * conj (z k)) (NlsGge.Measure.countableComplexGaussian q) := by
  have hsq : ∀ j, Integrable (fun z : ℤ → ℂ => ‖z j‖ ^ 2)
      (NlsGge.Measure.countableComplexGaussian q) :=
    fun j => NlsGge.Measure.integrable_countableComplexGaussian_sqNorm q j
  refine Integrable.mono' ((hsq m).add (hsq k)) ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (by fun_prop : Continuous fun z : ℤ → ℂ => z m * conj (z k)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_conj]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖z m‖ - ‖z k‖), norm_nonneg (z m), norm_nonneg (z k)]

theorem integral_coord_mean_zero (q : ℤ → ℝ) (j : ℤ) :
    ∫ z : ℤ → ℂ, z j ∂(NlsGge.Measure.countableComplexGaussian q) = 0 := by
  have h := NlsGge.Measure.integral_countableComplexGaussian_neg q (fun z : ℤ → ℂ => z j)
  simp only [integral_neg] at h
  linear_combination (-1 / 2 : ℂ) * h

theorem integral_coord_mul_conj (q : ℤ → ℝ) (hq : ∀ n : ℤ, 0 < q n) (m k : ℤ) :
    ∫ z : ℤ → ℂ, z m * conj (z k) ∂(NlsGge.Measure.countableComplexGaussian q)
      = if m = k then ((1 / q m : ℝ) : ℂ) else 0 := by
  by_cases hmk : m = k
  · subst hmk
    rw [if_pos rfl]
    have h := NlsGge.Measure.integral_countableComplexGaussian_sqNorm q hq m
    have hfun : (fun z : ℤ → ℂ => z m * conj (z m)) =
        fun z => (((‖z m‖ ^ 2 : ℝ)) : ℂ) := by
      funext z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hfun, integral_complex_ofReal, h]
  · rw [if_neg hmk]
    have hiid : iIndepFun (fun i (z : ℤ → ℂ) => z i)
        (NlsGge.Measure.countableComplexGaussian q) := by
      unfold NlsGge.Measure.countableComplexGaussian
      exact iIndepFun_infinitePi (P := fun n : ℤ => NlsGge.Measure.complexGaussian (q n))
        (X := fun _ => id) (fun _ => measurable_id)
    have hind : IndepFun (fun z : ℤ → ℂ => z m) (fun z : ℤ → ℂ => conj (z k))
        (NlsGge.Measure.countableComplexGaussian q) :=
      (hiid.indepFun hmk).comp measurable_id Complex.continuous_conj.measurable
    have hmul := hind.integral_mul_eq_mul_integral
      (by fun_prop : Continuous fun z : ℤ → ℂ => z m).aestronglyMeasurable
      (by fun_prop : Continuous fun z : ℤ → ℂ => conj (z k)).aestronglyMeasurable
    have hz : ∫ z : ℤ → ℂ, conj (z k) ∂(NlsGge.Measure.countableComplexGaussian q) = 0 := by
      rw [integral_conj, integral_coord_mean_zero q k, map_zero]
    simp only [Pi.mul_apply] at hmul
    rw [show (fun z : ℤ → ℂ => z m * conj (z k)) = fun z => z m * conj (z k) from rfl]
    simpa [integral_coord_mean_zero q m, hz] using hmul

theorem continuous_modeJet (L : ℝ) (n : ℕ) (m : ℤ) : Continuous (fun x => modeJet L n m x) := by
  unfold modeJet
  fun_prop

/-- For fixed coordinates, `∫₀ᴸ |∂ⁿV|² dx` is the real part of the finite coordinate bilinear form
`∑_{m,k} z_m z̄_k β_{mk}` with `β_{mk} = ∫₀ᴸ b_m b̄_k dx` (no orthogonality is needed here). -/
theorem integral_norm_sq_wordJet_eq (L : ℝ) (N n : ℕ) (z : ℤ → ℂ) :
    ∫ x in (0 : ℝ)..L, ‖wordJet L N n z x‖ ^ 2 =
      (∑ m ∈ NlsGge.Pilot.symmetricModes N, ∑ k ∈ NlsGge.Pilot.symmetricModes N,
        z m * conj (z k) * ∫ x in (0 : ℝ)..L, modeJet L n m x * conj (modeJet L n k x)).re := by
  have hpt : ∀ x : ℝ, ‖wordJet L N n z x‖ ^ 2 = (∑ m ∈ NlsGge.Pilot.symmetricModes N,
      ∑ k ∈ NlsGge.Pilot.symmetricModes N,
        z m * conj (z k) * (modeJet L n m x * conj (modeJet L n k x))).re := by
    intro x
    rw [norm_sq_eq_re_mul_conj, wordJet_eq_sum_modeJet]
    congr 1
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul]
    ring
  have hint : ∀ m k : ℤ, Continuous (fun x => z m * conj (z k) * (modeJet L n m x * conj (modeJet L n k x))) := by
    intro m k
    exact continuous_const.mul ((continuous_modeJet L n m).mul (Complex.continuous_conj.comp (continuous_modeJet L n k)))
  simp_rw [hpt]
  have hsum : ∫ x in (0 : ℝ)..L, (∑ m ∈ NlsGge.Pilot.symmetricModes N,
      ∑ k ∈ NlsGge.Pilot.symmetricModes N,
        z m * conj (z k) * (modeJet L n m x * conj (modeJet L n k x))) =
      ∑ m ∈ NlsGge.Pilot.symmetricModes N, ∑ k ∈ NlsGge.Pilot.symmetricModes N,
        z m * conj (z k) * ∫ x in (0 : ℝ)..L, modeJet L n m x * conj (modeJet L n k x) := by
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro m _
      rw [intervalIntegral.integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro k _
        rw [intervalIntegral.integral_const_mul]
      · intro k _
        exact ((hint m k).intervalIntegrable _ _)
    · intro m _
      apply Continuous.intervalIntegrable
      apply continuous_finset_sum
      intro k _
      exact hint m k
  have hFc : Continuous (fun x => ∑ m ∈ NlsGge.Pilot.symmetricModes N,
      ∑ k ∈ NlsGge.Pilot.symmetricModes N,
        z m * conj (z k) * (modeJet L n m x * conj (modeJet L n k x))) :=
    continuous_finset_sum _ fun m _ => continuous_finset_sum _ fun k _ => hint m k
  have hre := Complex.reCLM.intervalIntegral_comp_comm
    (hFc.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
  simp only [Complex.reCLM_apply] at hre
  rw [hre, hsum]

/-- Step (c) core: `𝔼 ∫₀ᴸ |∂ⁿV|² dx = ∑_{m} ξ_m^{2n} / q_m` for the countable Gaussian with
coordinate variances `q_m > 0` (here `q_m = S(ξ_m)`). -/
theorem integral_integral_wordJet_sq (q : ℤ → ℝ) (hq : ∀ n : ℤ, 0 < q n) (L : ℝ) (hL : 0 < L)
    (N n : ℕ) :
    ∫ z : ℤ → ℂ, (∫ x in (0 : ℝ)..L, ‖wordJet L N n z x‖ ^ 2)
        ∂(NlsGge.Measure.countableComplexGaussian q)
      = ∑ m ∈ NlsGge.Pilot.symmetricModes N,
          NlsGge.InfiniteVolume.freq L m ^ (2 * n) / q m := by
  simp only [integral_norm_sq_wordJet_eq]
  have hint : Integrable (fun z : ℤ → ℂ => ∑ m ∈ NlsGge.Pilot.symmetricModes N,
      ∑ k ∈ NlsGge.Pilot.symmetricModes N,
        z m * conj (z k) * ∫ x in (0 : ℝ)..L, modeJet L n m x * conj (modeJet L n k x))
      (NlsGge.Measure.countableComplexGaussian q) :=
    integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun k _ =>
      (integrable_coord_mul_conj q m k).mul_const _
  have hre := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [hre]
  have hcomm : ∫ z : ℤ → ℂ, (∑ m ∈ NlsGge.Pilot.symmetricModes N,
      ∑ k ∈ NlsGge.Pilot.symmetricModes N,
        z m * conj (z k) * ∫ x in (0 : ℝ)..L, modeJet L n m x * conj (modeJet L n k x))
        ∂(NlsGge.Measure.countableComplexGaussian q)
      = ∑ m ∈ NlsGge.Pilot.symmetricModes N, ∑ k ∈ NlsGge.Pilot.symmetricModes N,
          (∫ z : ℤ → ℂ, z m * conj (z k) ∂(NlsGge.Measure.countableComplexGaussian q)) *
            ∫ x in (0 : ℝ)..L, modeJet L n m x * conj (modeJet L n k x) := by
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun k _ =>
      (integrable_coord_mul_conj q m k).mul_const _]
    apply Finset.sum_congr rfl
    intro m _
    rw [integral_finsetSum _ fun k _ => (integrable_coord_mul_conj q m k).mul_const _]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_mul_const]
  rw [hcomm]
  have hdiag : ∀ m ∈ NlsGge.Pilot.symmetricModes N,
      ∑ k ∈ NlsGge.Pilot.symmetricModes N,
        (∫ z : ℤ → ℂ, z m * conj (z k) ∂(NlsGge.Measure.countableComplexGaussian q)) *
          ∫ x in (0 : ℝ)..L, modeJet L n m x * conj (modeJet L n k x)
        = ((1 / q m : ℝ) : ℂ) * ((NlsGge.InfiniteVolume.freq L m ^ (2 * n) : ℝ) : ℂ) := by
    intro m hm
    simp only [integral_coord_mul_conj q hq, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos hm, integral_modeJet_mul_conj L hL n m]
  rw [Finset.sum_congr rfl hdiag, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

end NlsGge.Signed.Periodic
