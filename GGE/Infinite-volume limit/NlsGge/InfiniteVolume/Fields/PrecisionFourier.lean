import NlsGge.InfiniteVolume.Fields.PrecisionGevrey
import NlsGge.InfiniteVolume.Fields.FourierLocalization

/-! Physical Fourier dictionary for compact Gevrey precision tests. -/
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology ContDiff
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis
  NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed

/-- Every derivative is supported in the original closed support. -/
theorem tsupport_iteratedDeriv_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (k : ℕ) :
    tsupport (iteratedDeriv k f) ⊆ tsupport f := by
  induction k with
  | zero => simp only [iteratedDeriv_zero, subset_refl]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

/-- Smoothness of every ordinary derivative. -/
theorem contDiff_iteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

/-- Integration by parts for the physical, unnormalized Fourier transform.
All three integrands are integrable by compact support before the identity is used. -/
theorem lineFourier_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (r : ℝ) :
    (∫ x : ℝ, deriv f x * Complex.exp (-((r * x : ℝ) : ℂ) * Complex.I)) =
      (Complex.I * (r : ℂ)) *
        ∫ x : ℝ, f x * Complex.exp (-((r * x : ℝ) : ℂ) * Complex.I) := by
  let z : ℂ := -(Complex.I * (r : ℂ))
  let g : ℝ → ℂ := fun x => Complex.exp (z * (x : ℂ))
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hdf : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.continuous
  have hi : Integrable (fun x => g x * deriv f x) :=
    (hg.mul hdf).integrable_of_hasCompactSupport hc.deriv.mul_left
  have hj : Integrable (fun x => (z * g x) * f x) :=
    ((continuous_const.mul hg).mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hk : Integrable (fun x => g x * f x) :=
    (hg.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := g) (u' := fun x => z * g x) (v := f) (v' := deriv f)
    (fun x _ => hasDerivAt_cexp_mul z x)
    (fun x _ => (hf.differentiable (by norm_num) x).hasDerivAt) hi hj hk
  have heq (x : ℝ) : z * (x : ℂ) = -((r * x : ℝ) : ℂ) * Complex.I := by
    dsimp only [z]
    push_cast
    ring
  simp_rw [show (fun x => (z * g x) * f x) =
      (fun x => z * (g x * f x)) by funext x; ring, integral_const_mul] at h
  simpa only [g, heq, mul_comm (Complex.exp _) _, z, neg_mul, neg_neg] using h

/-- Real-to-complex coercion commutes with every smooth derivative. -/
theorem iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    iteratedDeriv k (fun x => (f x : ℂ)) = fun x => ((iteratedDeriv k f x : ℝ) : ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [iteratedDeriv_succ]
    exact ((contDiff_iteratedDeriv hf k).differentiable (by norm_num) x).hasDerivAt.ofReal_comp.deriv

/-- Exact transform of each derivative, including frequency zero. -/
theorem lineFourier_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) (r : ℝ) :
    (∫ x : ℝ, iteratedDeriv k f x *
      Complex.exp (-((r * x : ℝ) : ℂ) * Complex.I)) =
      (Complex.I * (r : ℂ)) ^ k *
        ∫ x : ℝ, f x * Complex.exp (-((r * x : ℝ) : ℂ) * Complex.I) := by
  induction k with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ k ih =>
    rw [iteratedDeriv_succ,
      lineFourier_deriv (contDiff_iteratedDeriv hf k)
        (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedDeriv_subset f k)),
      ih, pow_succ]
    ring

/-- The physical Fourier transform of every real test derivative. -/
theorem multiplierFT_iteratedDeriv {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (k : ℕ) (r : ℝ) :
    multiplierFT (iteratedDeriv k χ) r =
      (Complex.I * (r : ℂ)) ^ k * multiplierFT χ r := by
  have h := lineFourier_iteratedDeriv (Complex.ofRealCLM.contDiff.comp hχ)
    (hc.comp_left (by simp : Complex.ofReal (0 : ℝ) = 0)) k r
  change (∫ x : ℝ, iteratedDeriv k (fun y => (χ y : ℂ)) x *
    Complex.exp (-((r * x : ℝ) : ℂ) * Complex.I)) = _ at h
  rw [iteratedDeriv_ofReal hχ k] at h
  exact h

/-- The two derivative signs cancel exactly, at every frequency including zero. -/
theorem signed_even_frequency (j : ℕ) (r : ℝ) :
    (-1 : ℂ) ^ j * (Complex.I * (r : ℂ)) ^ (2 * j) = (r : ℂ) ^ (2 * j) := by
  rw [mul_pow, pow_mul Complex.I 2 j, Complex.I_sq, ← mul_assoc,
    ← mul_pow]
  norm_num

/-- A compact Gevrey precision test has exactly the full symbol as Fourier
multiplier. A compact-support integrable majorant justifies the series exchange. -/
theorem multiplierFT_precision_series {p σ b : ℝ} {sc : ℕ → ℝ}
    (hp : 0 < p) (hσ : 0 ≤ σ) (hgap : 2 * σ < p) (hb : 0 < b)
    (hsc : IsConvexReference p b sc) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hcχ : HasCompactSupport χ) (r : ℝ) :
    multiplierFT (fun x => ∑' j : ℕ,
      sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x) r =
      (evenSeries sc r : ℂ) * multiplierFT χ r := by
  classical
  obtain ⟨B, η, hB, hη, hbound, hzero, hcurv⟩ := hsc
  obtain ⟨C, hC, hχbound⟩ := hχ.2
  let M : ℕ → ℝ := fun j =>
    (B * C ^ (0 + 1)) * factorialDerivativeMajorant p σ (b ^ 2 * C ^ 2) 0 j
  have hM : Summable M :=
    (summable_factorialDerivativeMajorant hσ hgap
      (mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos (by linarith))) 0).mul_left _
  let K := tsupport χ
  let e : ℝ → ℂ := fun x => Complex.exp (-((r * x : ℝ) : ℂ) * Complex.I)
  let F : ℕ → ℝ → ℂ := fun j x =>
    ((sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x : ℝ) : ℂ) * e x
  have he (x : ℝ) : ‖e x‖ = 1 := by
    dsimp only [e]
    rw [Complex.norm_exp]
    simp
  have hF (j : ℕ) : Continuous (F j) := by
    dsimp only [F, e]
    exact (Complex.continuous_ofReal.comp
      (continuous_const.mul (contDiff_iteratedDeriv hχ.1 (2 * j)).continuous)).mul (by fun_prop)
  have hdom (j : ℕ) (x : ℝ) : ‖F j x‖ ≤ K.indicator (fun _ => M j) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      dsimp only [F]
      rw [norm_mul, he, mul_one, Complex.norm_real]
      simpa only [Nat.add_zero] using
        precision_derivative_term_le hB.le hC hbound hχbound 0 j x
    · rw [indicator_of_notMem hx]
      have hd : iteratedDeriv (2 * j) χ x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun h => hx (tsupport_iteratedDeriv_subset χ (2 * j) h))
      simp only [F, hd, mul_zero, Complex.ofReal_zero, zero_mul, norm_zero, le_refl]
  have hsum (x : ℝ) : HasSum (F · x)
      (((∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x : ℝ) : ℂ) * e x) := by
    have hs := (precision_derivative_series hσ hgap hb hB.le hC hbound hχbound).1 0 x
    simp only [Nat.add_zero] at hs
    exact (Complex.ofRealCLM.hasSum hs.hasSum).mul_right (e x)
  have hint : Integrable (fun x => ∑' j : ℕ, K.indicator (fun _ => M j) x) := by
    have hi : Integrable (K.indicator (fun _ : ℝ => ∑' j, M j)) :=
      (integrable_indicator_iff hcχ.isClosed.measurableSet).mpr
        (continuous_const.continuousOn.integrableOn_compact hcχ)
    convert hi using 1
    funext x
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, tsum_zero]
  have h := hasSum_integral_of_dominated_convergence
    (fun j => K.indicator (fun _ => M j)) (fun j => (hF j).aestronglyMeasurable)
    (fun j => ae_of_all _ (hdom j))
    (ae_of_all _ (fun x => by
      by_cases hx : x ∈ K
      · simpa only [indicator_of_mem hx] using hM
      · simp only [indicator_of_notMem hx]; exact summable_zero))
    hint (ae_of_all _ hsum)
  have ht (j : ℕ) : (∫ x, F j x) =
      ((sc j * r ^ (2 * j) : ℝ) : ℂ) * multiplierFT χ r := by
    have htfun : F j = fun x => ((sc j : ℂ) * (-1 : ℂ) ^ j) *
        (((iteratedDeriv (2 * j) χ x : ℝ) : ℂ) * e x) := by
      funext x
      dsimp only [F]
      push_cast
      ring
    rw [htfun, integral_const_mul]
    change ((sc j : ℂ) * (-1 : ℂ) ^ j) *
      multiplierFT (iteratedDeriv (2 * j) χ) r = _
    rw [multiplierFT_iteratedDeriv hχ.1 hcχ]
    rw [mul_assoc, ← mul_assoc ((-1 : ℂ) ^ j), signed_even_frequency]
    push_cast
    ring
  simp_rw [ht] at h
  have hsabs := summable_abs_mul_pow_of_bound hp sc hbound r
  have hs : Summable (fun j : ℕ => sc j * r ^ (2 * j)) := by
    apply Summable.of_norm_bounded hsabs
    intro j
    simp only [Real.norm_eq_abs, abs_mul, abs_pow]
    exact le_rfl
  have hsymbol := (Complex.ofRealCLM.hasSum hs.hasSum).mul_right (multiplierFT χ r)
  exact h.tsum_eq.symm.trans hsymbol.tsum_eq

/-- Exact identification of the physical line transform and cell coefficient. -/
theorem cellFourierCoeff_ofReal (χ : ℝ → ℝ) (T : ℝ) (n : ℤ) :
    cellFourierCoeff T (fun x => (χ x : ℂ)) n =
      ((Real.sqrt T : ℂ)⁻¹) * multiplierFT χ (freq T n) := by
  unfold cellFourierCoeff multiplierFT
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  congr 2
  push_cast
  ring

/-- The precision-test dictionary in the source's exact orthonormal cell convention. -/
theorem cellFourierCoeff_precision_series {p σ b : ℝ} {sc : ℕ → ℝ}
    (hp : 0 < p) (hσ : 0 ≤ σ) (hgap : 2 * σ < p) (hb : 0 < b)
    (hsc : IsConvexReference p b sc) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hcχ : HasCompactSupport χ) (T : ℝ) (n : ℤ) :
    cellFourierCoeff T (fun x => ((∑' j : ℕ,
      sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x : ℝ) : ℂ)) n =
      (evenSeries sc (freq T n) : ℂ) *
        cellFourierCoeff T (fun x => (χ x : ℂ)) n := by
  rw [cellFourierCoeff_ofReal, cellFourierCoeff_ofReal,
    multiplierFT_precision_series hp hσ hgap hb hsc hχ hcχ]
  ring

/-- Pairing a genuine weighted smooth field with Qχ is the convergent physical
Fourier row. This supplies the Gevrey test-to-Fourier dictionary for harmonicity. -/
theorem precision_pairing_hasSum {p σ b : ℝ} {sc : ℕ → ℝ}
    (hp : 0 < p) (hσ : 0 ≤ σ) (hgap : 2 * σ < p) (hb : 0 < b)
    (hsc : IsConvexReference p b sc) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hcχ : HasCompactSupport χ) (t : ℝ)
    {L : ℝ} (hL : 0 < L) (z : WeightedCircle (convexSobolevWeight hp hsc t) L) :
    HasSum (fun n : ℤ =>
      ((Real.sqrt L : ℂ)⁻¹ * (evenSeries sc (freq L n) : ℂ) *
        multiplierFT χ (-freq L n)) * (z : ℤ → ℂ) n)
      (∫ x : ℝ, convexFieldOfCoeffs hp hb hsc t hL z x *
        ((∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x : ℝ) : ℂ)) := by
  let Qχ := fun x => ∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x
  have hQ := (convex_precision_series_local hσ hgap hb hsc hχ hcχ).1
  have h := localized_fourier_hasSum hp hb hsc t hL z hQ.1.1.continuous hQ.2 1 0 0
  have hf0 : freq (1 : ℝ) (0 : ℤ) = 0 := by simp only [freq, Int.cast_zero, mul_zero, zero_div]
  have hcell : cellFourierCoeff 1
      (fun x => (Qχ x : ℂ) * convexFieldOfCoeffs hp hb hsc t hL z (x + 0)) 0 =
        ∫ x : ℝ, convexFieldOfCoeffs hp hb hsc t hL z x * (Qχ x : ℂ) := by
    simp only [cellFourierCoeff, hf0, Real.sqrt_one, Complex.ofReal_one,
      inv_one, one_mul, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
      add_zero, mul_comm]
  rw [hcell] at h
  simp only [hf0, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub] at h
  simp_rw [multiplierFT_precision_series hp hσ hgap hb hsc hχ hcχ,
    evenSeries_even] at h
  convert h using 1
  funext n
  ring

end NlsGge.Thermodynamic.GaussianLocalization
