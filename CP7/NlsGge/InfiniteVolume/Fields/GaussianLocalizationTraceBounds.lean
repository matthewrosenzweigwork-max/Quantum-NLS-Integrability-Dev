import NlsGge.InfiniteVolume.Fields.LocalizationEnvelopes
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
Deterministic trace majorants for ST-07. In particular the normalized physical
Sobolev lattice sum is bounded uniformly before all periods at least one.
These estimates do not by themselves identify a random-field second moment.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis
  NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed

/-- Uniform normalized Sobolev lattice sums, including the zero frequency and
arbitrary frequency shifts, in the full range `s > 1/2`. -/
theorem physical_sobolev_lattice_uniform {s : ℝ} (hs : (1 : ℝ) / 2 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ x : ℝ,
      Summable (fun n : ℤ => (1 + (x - freq L n) ^ 2) ^ (-s)) ∧
        L⁻¹ * (∑' n : ℤ, (1 + (x - freq L n) ^ 2) ^ (-s)) ≤ C := by
  let f : ℝ → ℝ := fun t => (1 + t ^ 2) ^ (-s)
  have hf : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add le_rfl ((sq_le_sq₀ hx hy).2 hxy)) (by linarith)
  have hfi : IntegrableOn f (Ioi 0) := by
    have hi := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
      (r := 2 * s) (by simpa only [Module.finrank_self, Nat.cast_one] using (show 1 < 2 * s by linarith))
    have he : -(2 * s) / 2 = -s := by ring
    rw [he] at hi
    exact (by simpa only [Real.norm_eq_abs, sq_abs] using hi : Integrable f).integrableOn
  let I : ℝ := ∫ t in Ioi (0 : ℝ), f t
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t _ => Real.rpow_nonneg (by positivity) _
  refine ⟨2 + I / Real.pi, by positivity, fun L hL x => ?_⟩
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL
  obtain ⟨ht, hbound⟩ := translated_lattice_profile hf hfi
    (fun t _ => Real.rpow_nonneg (by positivity) _) (h := 2 * Real.pi / L)
    (div_pos (mul_pos (by norm_num) Real.pi_pos) hL₀) x
  have heq (n : ℤ) : f |x - (2 * Real.pi / L) * n| =
      (1 + (x - freq L n) ^ 2) ^ (-s) := by
    dsimp only [f, freq]
    rw [sq_abs]
    congr 3
    ring
  simp_rw [heq] at ht hbound
  have hbound' : (∑' n : ℤ, (1 + (x - freq L n) ^ 2) ^ (-s)) ≤
      2 + L * (I / Real.pi) := by
    calc
      _ ≤ 2 * f 0 + 2 * I / (2 * Real.pi / L) := hbound
      _ = _ := by simp only [f, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.one_rpow]; field_simp
  refine ⟨ht, ?_⟩
  have hInv : L⁻¹ ≤ 1 := (inv_le_one₀ hL₀).2 hL
  calc
    _ ≤ L⁻¹ * (2 + L * (I / Real.pi)) := mul_le_mul_of_nonneg_left hbound' (by positivity)
    _ = 2 * L⁻¹ + I / Real.pi := by field_simp
    _ ≤ _ := by linarith only [hInv]

/-- The squared Gevrey envelope in the exact covariance trace matrix. -/
theorem convex_covariance_fourier_envelope {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) (s : ℝ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ x y : ℝ,
      (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s).toFun x /
          evenSeries sc y * ‖multiplierFT χ (x - y)‖ ^ 2 ≤
        K * (1 + y ^ 2) ^ (-s) * Real.exp (-c * |x - y| ^ (1 / σ)) := by
  let w := convexSobolevWeight (lt_trans (by norm_num) hp) hsc s
  obtain ⟨K, c, hK, hc₀, henv⟩ := convex_multiplication_fourier_envelope hp hb hsc hσ hσp hχ hc s
  refine ⟨K ^ 2, 2 * c, sq_pos_of_pos hK, by positivity, fun x y => ?_⟩
  have hsq := (sq_le_sq₀
    (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _))
    (mul_nonneg hK.le (Real.exp_pos _).le)).2 (henv x y)
  change (Real.sqrt (w.toFun x) / Real.sqrt (w.toFun y) *
    ‖multiplierFT χ (x - y)‖) ^ 2 ≤ _ at hsq
  rw [mul_pow, div_pow, Real.sq_sqrt (w.pos x).le, Real.sq_sqrt (w.pos y).le] at hsq
  have he : (Real.exp (-c * |x - y| ^ (1 / σ))) ^ 2 =
      Real.exp (-(2 * c) * |x - y| ^ (1 / σ)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, he] at hsq
  have hid : w.toFun x / evenSeries sc y * ‖multiplierFT χ (x - y)‖ ^ 2 =
      (w.toFun x / w.toFun y * ‖multiplierFT χ (x - y)‖ ^ 2) * (1 + y ^ 2) ^ (-s) := by
    have hS := hsc.evenSeries_pos (lt_trans (by norm_num) hp) y
    have hpow : 0 < (1 + y ^ 2) ^ (-s) := Real.rpow_pos_of_pos (by positivity) _
    dsimp only [w, convexSobolevWeight, sobolevWeight]
    field_simp
  change w.toFun x / evenSeries sc y * ‖multiplierFT χ (x - y)‖ ^ 2 ≤ _
  rw [hid]
  calc
    _ ≤ (K ^ 2 * Real.exp (-(2 * c) * |x - y| ^ (1 / σ))) * (1 + y ^ 2) ^ (-s) :=
      mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (by positivity) _)
    _ = _ := by ring

/-- Uniform bound for the nonnegative double Fourier covariance matrix sum.
Identification with the actual localized Gaussian second moment is a separate
probabilistic step; the sum here is never a totalized divergent real series. -/
theorem convex_covariance_matrix_trace_uniform {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ)
    {s T : ℝ} (hs : (1 : ℝ) / 2 < s) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∑' n : ℤ, ∑' m : ℤ, ENNReal.ofReal ((L * T)⁻¹ *
        ((convexSobolevWeight (lt_trans (by norm_num) hp) hsc s).toFun (freq T m) /
          evenSeries sc (freq L n)) * ‖multiplierFT χ (freq T m - freq L n)‖ ^ 2)) ≤
        ENNReal.ofReal C := by
  let w := convexSobolevWeight (lt_trans (by norm_num) hp) hsc s
  obtain ⟨K, c, hK, hc₀, henv⟩ := convex_covariance_fourier_envelope hp hb hsc hσ hσp hχ hc s
  obtain ⟨Cs, hCs, hsob⟩ := physical_sobolev_lattice_uniform hs
  let I : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-c * t ^ (1 / σ))
  let D : ℝ := 2 + 2 * I / (2 * Real.pi / T)
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨(T⁻¹ * K) * Cs * D, by positivity, fun L hL => ?_⟩
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let f : ℤ → ℝ := fun n => (1 + freq L n ^ 2) ^ (-s)
  let g : ℤ → ℤ → ℝ := fun m n => Real.exp (-c * |freq T m - freq L n| ^ (1 / σ))
  let a : ℝ := (L * T)⁻¹ * K
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hf : ∀ n, 0 ≤ f n := fun n => Real.rpow_nonneg (by positivity) _
  obtain ⟨hfs, hfb⟩ : Summable f ∧ L⁻¹ * (∑' n, f n) ≤ Cs := by
    simpa only [zero_sub, neg_sq] using hsob L hL 0
  have hrows (n : ℤ) : Summable (fun m => g m n) ∧ (∑' m, g m n) ≤ D := by
    obtain ⟨hm, hb⟩ := translated_stretched_exponential_lattice hc₀
      (show 0 < 1 / σ by positivity) (h := 2 * Real.pi / T)
      (div_pos (mul_pos (by norm_num) Real.pi_pos) hT) (freq L n)
    have heq (m : ℤ) : (2 * Real.pi / T) * m = freq T m := by unfold freq; ring
    simpa only [heq, abs_sub_comm (freq L n)] using And.intro hm hb
  have hrow (n : ℤ) : (∑' m, ENNReal.ofReal (g m n)) ≤ ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => (Real.exp_pos _).le) (hrows n).1]
    exact ENNReal.ofReal_le_ofReal (hrows n).2
  have hterm (n m : ℤ) :
      ENNReal.ofReal ((L * T)⁻¹ * (w.toFun (freq T m) / evenSeries sc (freq L n)) *
          ‖multiplierFT χ (freq T m - freq L n)‖ ^ 2) ≤
        ENNReal.ofReal (a * f n) * ENNReal.ofReal (g m n) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg ha (hf n))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (L * T)⁻¹ * (w.toFun (freq T m) / evenSeries sc (freq L n) *
          ‖multiplierFT χ (freq T m - freq L n)‖ ^ 2) := by ring
      _ ≤ (L * T)⁻¹ * (K * f n * g m n) :=
        mul_le_mul_of_nonneg_left (henv _ _) (by positivity)
      _ = _ := by dsimp only [a]; ring
  calc
    _ ≤ ∑' n : ℤ, ∑' m : ℤ, ENNReal.ofReal (a * f n) * ENNReal.ofReal (g m n) :=
      ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum (hterm n)
    _ = ∑' n : ℤ, ENNReal.ofReal (a * f n) * (∑' m : ℤ, ENNReal.ofReal (g m n)) := by
      simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' n : ℤ, ENNReal.ofReal (a * f n) * ENNReal.ofReal D :=
      ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_left (hrow n) (by positivity)
    _ = ENNReal.ofReal ((a * ∑' n : ℤ, f n) * D) := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg ha (hf n)) (hfs.mul_left a), tsum_mul_left,
        ENNReal.ofReal_mul (mul_nonneg ha (tsum_nonneg hf))]
    _ ≤ ENNReal.ofReal ((T⁻¹ * K) * Cs * D) := by
      apply ENNReal.ofReal_le_ofReal
      have he : a * (∑' n : ℤ, f n) = (T⁻¹ * K) * (L⁻¹ * ∑' n : ℤ, f n) := by
        dsimp only [a]
        rw [mul_inv]
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfb (mul_nonneg (inv_nonneg.mpr hT.le) hK.le)) hD

end NlsGge.Thermodynamic.GaussianLocalization
