import Mathlib
import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs

set_option autoImplicit false
open scoped FourierTransform ContDiff Real
open MeasureTheory Complex


/-!
# MO-15 auxiliary: Gevrey multiplier Fourier decay and uniform lattice sums


"The physical lattice sums and the multiplier").  Proved here (no placeholders):

* `pow_mul_norm_multiplierFT_le`: `|q|^m ‖φ̂(q)‖ ≤ 2R C^{m+1} (m!)^σ` for smooth `φ` with
  `tsupport φ ⊆ [-R, R]` and `GevreyBound σ C φ` (integration by parts `m` times).
* `multiplierFT_decay`: `‖φ̂(q)‖ ≤ K exp(-c |q|^{1/σ})`.
* `multiplierFT_translate`: translation changes only the phase.
* lattice sums of decreasing profiles: `tsum_latticeProfile_le` (`∑_{n∈ℤ} e^{-c|hn|^β} ≤ 1 + 2I/h`).
* `multiplier_lattice_bound`: uniformly in `L ≥ 1` and translates `τ`,
  `L⁻¹ ∑_{n∈ℤ} |φ̂_τ(2πn/L)| e^{C₀|2πn/L|^ρ} ≤ K`, for `0 < ρ < 1/σ`.
-/

namespace NlsGge.InfiniteVolume.PositiveEnergy

theorem hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hc : HasCompactSupport f) (m : ℕ) :
    HasCompactSupport (iteratedDeriv m f) := by
  induction m with
  | zero => simpa using hc
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem integrable_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (m : ℕ) : Integrable (iteratedDeriv m f) :=
  (hf.continuous_iteratedDeriv m (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv hc m)

/-- Integration by parts `m` times, in Mathlib's normalization `𝓕 f w = ∫ e(-xw) f x`. -/
theorem pow_mul_norm_fourier_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (m : ℕ) (w : ℝ) :
    (2 * π * |w|) ^ m * ‖𝓕 f w‖ ≤ ∫ x, ‖iteratedDeriv m f x‖ := by
  have h := Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) (n := m) hf
    (fun n _ => integrable_iteratedDeriv hf hc n) (by exact_mod_cast le_top)
  have h2 := congrFun h w
  have h3 : ‖𝓕 (iteratedDeriv m f) w‖ ≤ ∫ x, ‖iteratedDeriv m f x‖ := by
    rw [Real.fourier_real_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp
  rw [h2] at h3
  have : ‖((2 * π * Complex.I * w) ^ m • 𝓕 f w : ℂ)‖ = (2 * π * |w|) ^ m * ‖𝓕 f w‖ := by
    rw [smul_eq_mul, norm_mul, norm_pow]
    congr 2
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  rwa [this] at h3


open NlsGge.InfiniteVolume.Analysis

theorem iteratedDeriv_ofReal_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    iteratedDeriv m (fun x => (g x : ℂ)) = fun x => ((iteratedDeriv m g x : ℝ) : ℂ) := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (fun x => (g x : ℂ)) = fun x => ((deriv g x : ℝ) : ℂ) := by
      ext x
      exact ((hg.differentiable (by simp)) x).hasDerivAt.ofReal_comp.deriv
    rw [hd]
    exact ih (contDiff_infty_iff_deriv.1 hg).2

/-- The multiplier Fourier transform `∫ φ(x) e^{-iqx} dx` (physical frequency `q`). -/
noncomputable def multiplierFT (φ : ℝ → ℝ) (q : ℝ) : ℂ :=
  ∫ x : ℝ, (φ x : ℂ) * Complex.exp (-((q * x : ℝ) : ℂ) * Complex.I)

theorem integral_norm_iteratedDeriv_le {σ C : ℝ} {φ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hs : tsupport φ ⊆ Set.Icc (-R) R) (hG : GevreyBound σ C φ) (m : ℕ) :
    ∫ x, ‖iteratedDeriv m φ x‖ ≤ 2 * R * (C ^ (m + 1) * ((m.factorial : ℝ) ^ σ)) := by
  have hz : ∀ x ∉ Set.Icc (-R) R, ‖iteratedDeriv m φ x‖ = 0 := by
    intro x hx
    have hx' : x ∉ tsupport φ := fun h => hx (hs h)
    have h1 : φ =ᶠ[nhds x] (0 : ℝ → ℝ) := notMem_tsupport_iff_eventuallyEq.1 hx'
    have h2 := h1.iteratedDeriv_eq m
    have h3 : iteratedDeriv m (0 : ℝ → ℝ) x = 0 := by simp
    simp [h2, h3]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (-R) R)
    (f := fun x => ‖iteratedDeriv m φ x‖) (C := C ^ (m + 1) * ((m.factorial : ℝ) ^ σ))
    (by simp) (fun x _ => by simpa using hG m x)
  refine (Real.le_norm_self _).trans (hb.trans (le_of_eq ?_))
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

theorem pow_mul_norm_multiplierFT_le {σ C : ℝ} {φ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Set.Icc (-R) R) (hG : GevreyBound σ C φ)
    (m : ℕ) (q : ℝ) :
    |q| ^ m * ‖multiplierFT φ q‖ ≤ 2 * R * (C ^ (m + 1) * ((m.factorial : ℝ) ^ σ)) := by
  set f : ℝ → ℂ := fun x => (φ x : ℂ) with hf
  have hfs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hφ
  have hcφ : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) hs
  have hfc : HasCompactSupport f :=
    hcφ.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  have h := pow_mul_norm_fourier_le hfs hfc m (q / (2 * π))
  have hw : (2 * π * |q / (2 * π)|) = |q| := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    field_simp
  have hF : 𝓕 f (q / (2 * π)) = multiplierFT φ q := by
    rw [Real.fourier_real_eq_integral_exp_smul, multiplierFT]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, hf]
    rw [mul_comm]
    congr 3
    push_cast
    field_simp
  have hint : ∫ x, ‖iteratedDeriv m f x‖ = ∫ x, ‖iteratedDeriv m φ x‖ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [hf, iteratedDeriv_ofReal_comp hφ m]
  rw [hw, hF, hint] at h
  exact h.trans (integral_norm_iteratedDeriv_le hR hs hG m)

/-- Stretched-exponential decay of the Fourier transform of a compactly supported Gevrey function. -/
theorem multiplierFT_decay {σ C : ℝ} (hσ : 0 < σ) (hC : 1 ≤ C) {φ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Set.Icc (-R) R) (hG : GevreyBound σ C φ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ q : ℝ, ‖multiplierFT φ q‖ ≤ K * Real.exp (-c * |q| ^ (1 / σ)) := by
  have hC0 : 0 < C := by linarith
  refine ⟨4 * R * C + 1, Real.log 2 / (2 * C) ^ (1 / σ), by positivity,
    div_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos (by positivity) _), fun q => ?_⟩
  set t := |q| with ht
  have ht0 : 0 ≤ t := abs_nonneg q
  rcases ht0.eq_or_lt with h0 | hpos
  · have := pow_mul_norm_multiplierFT_le hR hφ hs hG 0 q
    rw [← h0] at *
    have hz : (0:ℝ) ^ σ⁻¹ = 0 := Real.zero_rpow (inv_ne_zero hσ.ne')
    simp [hz] at this ⊢
    have h1 : 0 ≤ R * C := by positivity
    nlinarith
  · set y : ℝ := (t / (2 * C)) ^ (1 / σ) with hy
    have hy0 : 0 ≤ y := Real.rpow_nonneg (by positivity) _
    set m : ℕ := ⌊y⌋₊ with hm
    have hmy : (m : ℝ) ≤ y := Nat.floor_le hy0
    have hym : y < m + 1 := Nat.lt_floor_add_one y
    have hyσ : y ^ σ = t / (2 * C) := by
      rw [hy, ← Real.rpow_mul (by positivity)]
      simp [hσ.ne']
    have hmσ : (m : ℝ) ^ σ ≤ t / (2 * C) := by
      rw [← hyσ]; exact Real.rpow_le_rpow (Nat.cast_nonneg m) hmy hσ.le
    have hfac : ((m.factorial : ℝ)) ^ σ ≤ ((m : ℝ) ^ σ) ^ m := by
      have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
      calc ((m.factorial : ℝ)) ^ σ ≤ ((m : ℝ) ^ m) ^ σ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hσ.le
        _ = ((m : ℝ) ^ σ) ^ m := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
              ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
    have hmain := pow_mul_norm_multiplierFT_le hR hφ hs hG m q
    have hpm : 0 < t ^ m := pow_pos hpos m
    have h2 : t ^ m * ‖multiplierFT φ q‖ ≤ 2 * R * C * (t / 2) ^ m := by
      refine hmain.trans ?_
      have h3 : C ^ m * ((m : ℝ) ^ σ) ^ m ≤ (t / 2) ^ m := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        calc C * (m : ℝ) ^ σ ≤ C * (t / (2 * C)) := by gcongr
          _ = t / 2 := by field_simp
      calc 2 * R * (C ^ (m + 1) * ((m.factorial : ℝ) ^ σ))
          ≤ 2 * R * (C ^ (m + 1) * ((m : ℝ) ^ σ) ^ m) := by gcongr
        _ = 2 * R * C * (C ^ m * ((m : ℝ) ^ σ) ^ m) := by ring
        _ ≤ 2 * R * C * (t / 2) ^ m := by gcongr
    have h4 : ‖multiplierFT φ q‖ ≤ 2 * R * C * (1 / 2) ^ m := by
      have : t ^ m * ‖multiplierFT φ q‖ ≤ t ^ m * (2 * R * C * (1 / 2) ^ m) := by
        refine h2.trans (le_of_eq ?_)
        rw [div_pow, one_div, inv_pow]
        field_simp
      exact le_of_mul_le_mul_left this hpm
    have h5 : (1 / 2 : ℝ) ^ m ≤ 2 * Real.exp (-(Real.log 2 / (2 * C) ^ (1 / σ)) * t ^ (1 / σ)) := by
      have hexp : Real.exp (-(Real.log 2 / (2 * C) ^ (1 / σ)) * t ^ (1 / σ)) =
          (1 / 2 : ℝ) ^ y := by
        rw [hy, Real.div_rpow ht0 (by positivity)]
        have hl : Real.log (1 / 2 : ℝ) = - Real.log 2 := by simp [Real.log_inv]
        rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1 / 2), hl]
        congr 1
        have : (2 * C) ^ (1 / σ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
        field_simp
      rw [hexp]
      have : (1 / 2 : ℝ) ^ y ≥ (1 / 2 : ℝ) ^ ((m : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hym.le
      have h6 : (1 / 2 : ℝ) ^ ((m : ℝ) + 1) = (1 / 2) ^ m * (1 / 2) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]; simp
      linarith
    have hE := Real.exp_pos (-(Real.log 2 / (2 * C) ^ (1 / σ)) * t ^ (1 / σ))
    have hRC : 0 ≤ R * C := by positivity
    calc ‖multiplierFT φ q‖ ≤ 2 * R * C * (1 / 2) ^ m := h4
      _ ≤ 2 * R * C * (2 * Real.exp (-(Real.log 2 / (2 * C) ^ (1 / σ)) * t ^ (1 / σ))) := by
          gcongr
      _ ≤ (4 * R * C + 1) * Real.exp (-(Real.log 2 / (2 * C) ^ (1 / σ)) * t ^ (1 / σ)) := by
          nlinarith

open Set

/-- the decreasing profile `t ↦ exp(-c t^β)` -/
noncomputable def expProfile (c β t : ℝ) : ℝ := Real.exp (-c * t ^ β)

theorem expProfile_antitoneOn {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) :
    AntitoneOn (expProfile c β) (Ici 0) := by
  intro x hx y hy hxy
  unfold expProfile
  apply Real.exp_le_exp.2
  have : x ^ β ≤ y ^ β := Real.rpow_le_rpow hx hxy hβ
  nlinarith

theorem integrableOn_expProfile {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    IntegrableOn (expProfile c β) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := β) (b := c) (by norm_num) hβ hc
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [expProfile]

theorem expProfile_pos (c β t : ℝ) : 0 < expProfile c β t := Real.exp_pos _

/-- natural-number lattice sum of a decreasing profile is bounded by the profile integral over `h`. -/
theorem sum_range_expProfile_le {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    ∑ i ∈ Finset.range N, expProfile c β (h * ((i : ℝ) + 1)) ≤
      (∫ x in Ioi (0 : ℝ), expProfile c β x) / h := by
  set f : ℝ → ℝ := fun x => expProfile c β (h * x) with hf
  have hanti : AntitoneOn f (Icc 0 (0 + (N : ℝ))) := by
    intro x hx y hy hxy
    exact expProfile_antitoneOn hc.le hβ.le (mem_Ici.2 (by nlinarith [hx.1]))
      (mem_Ici.2 (by nlinarith [hy.1, hx.1])) (by nlinarith)
  have h1 := hanti.sum_le_integral
  simp only [zero_add] at h1
  have h2 : ∑ i ∈ Finset.range N, expProfile c β (h * ((i : ℝ) + 1)) =
      ∑ i ∈ Finset.range N, f ((↑(i + 1) : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hf]
  rw [h2]
  refine h1.trans ?_
  have h3 : ∫ x in (0 : ℝ)..(N : ℝ), f x = h⁻¹ • ∫ x in (0 : ℝ)..(h * N), expProfile c β x := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := (N : ℝ))
      (fun x => expProfile c β x) hh.ne'
    simpa [hf] using this
  rw [h3, smul_eq_mul, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hh.le)
  rw [intervalIntegral.integral_of_le (by positivity)]
  exact setIntegral_mono_set (integrableOn_expProfile hc hβ)
    (Filter.Eventually.of_forall fun x => (expProfile_pos c β x).le)
    (Filter.Eventually.of_forall Ioc_subset_Ioi_self)

/-- the lattice profile `n ↦ exp(-c |h n|^β)` on `ℤ` -/
noncomputable def latticeProfile (c β h : ℝ) (n : ℤ) : ℝ := expProfile c β |h * n|

theorem summable_latticeProfile_nat {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) {h : ℝ} (hh : 0 < h) :
    Summable (fun i : ℕ => expProfile c β (h * ((i : ℝ) + 1))) ∧
    ∑' i : ℕ, expProfile c β (h * ((i : ℝ) + 1)) ≤ (∫ x in Ioi (0 : ℝ), expProfile c β x) / h := by
  have hs : Summable (fun i : ℕ => expProfile c β (h * ((i : ℝ) + 1))) :=
    summable_of_sum_range_le (fun i => (expProfile_pos _ _ _).le) (sum_range_expProfile_le hc hβ hh)
  exact ⟨hs, Real.tsum_le_of_sum_range_le (fun i => (expProfile_pos _ _ _).le)
    (sum_range_expProfile_le hc hβ hh)⟩

theorem latticeProfile_zero (c β h : ℝ) (hβ : 0 < β) : latticeProfile c β h 0 = 1 := by
  simp [latticeProfile, expProfile, Real.zero_rpow hβ.ne']

theorem latticeProfile_succ {c β : ℝ} {h : ℝ} (hh : 0 < h) (i : ℕ) :
    latticeProfile c β h ((i : ℤ) + 1) = expProfile c β (h * ((i : ℝ) + 1)) := by
  simp only [latticeProfile]
  congr 1
  push_cast
  rw [abs_of_pos (by positivity)]

theorem latticeProfile_neg_succ {c β : ℝ} {h : ℝ} (hh : 0 < h) (i : ℕ) :
    latticeProfile c β h (-((i : ℤ) + 1)) = expProfile c β (h * ((i : ℝ) + 1)) := by
  simp only [latticeProfile]
  congr 1
  push_cast
  rw [mul_neg, abs_neg, abs_of_pos (by positivity)]

theorem summable_latticeProfile {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) {h : ℝ} (hh : 0 < h) :
    Summable (latticeProfile c β h) := by
  obtain ⟨hs, -⟩ := summable_latticeProfile_nat hc hβ hh
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · rw [← summable_nat_add_iff 1]
    refine hs.congr fun i => ?_
    have := latticeProfile_succ (c := c) (β := β) hh i
    simpa using this.symm
  · refine hs.congr fun i => ?_
    exact (latticeProfile_neg_succ hh i).symm

theorem tsum_latticeProfile_le {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) {h : ℝ} (hh : 0 < h) :
    ∑' n : ℤ, latticeProfile c β h n ≤
      1 + 2 * ((∫ x in Ioi (0 : ℝ), expProfile c β x) / h) := by
  obtain ⟨hs, hle⟩ := summable_latticeProfile_nat hc hβ hh
  have hs1 : Summable (fun n : ℕ => latticeProfile c β h n) := by
    rw [← summable_nat_add_iff 1]
    refine hs.congr fun i => ?_
    have := latticeProfile_succ (c := c) (β := β) hh i
    simpa using this.symm
  have hs2 : Summable (fun n : ℕ => latticeProfile c β h (-((n : ℤ) + 1))) :=
    hs.congr fun i => (latticeProfile_neg_succ hh i).symm
  rw [tsum_of_nat_of_neg_add_one hs1 hs2]
  have e1 : ∑' n : ℕ, latticeProfile c β h n = 1 + ∑' i : ℕ, expProfile c β (h * ((i : ℝ) + 1)) := by
    rw [hs1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, latticeProfile_zero c β h hβ]
    congr 1
    refine tsum_congr fun i => ?_
    have := latticeProfile_succ (c := c) (β := β) hh i
    simpa using this
  have e2 : ∑' n : ℕ, latticeProfile c β h (-((n : ℤ) + 1)) =
      ∑' i : ℕ, expProfile c β (h * ((i : ℝ) + 1)) :=
    tsum_congr fun i => latticeProfile_neg_succ hh i
  rw [e1, e2]
  linarith

theorem multiplierFT_translate (φ : ℝ → ℝ) (τ q : ℝ) :
    ‖multiplierFT (fun x => φ (x - τ)) q‖ = ‖multiplierFT φ q‖ := by
  unfold multiplierFT
  set G : ℝ → ℂ := fun y => (φ y : ℂ) * Complex.exp (-((q * y : ℝ) : ℂ) * Complex.I) with hG
  have h1 : ∀ x : ℝ, (φ (x - τ) : ℂ) * Complex.exp (-((q * x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((q * τ : ℝ) : ℂ) * Complex.I) * G (x - τ) := by
    intro x
    simp only [hG]
    have : Complex.exp (-((q * x : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((q * τ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((q * (x - τ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have : ∫ x : ℝ, (φ (x - τ) : ℂ) * Complex.exp (-((q * x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((q * τ : ℝ) : ℂ) * Complex.I) * ∫ y : ℝ, G y := by
    simp_rw [h1]
    rw [integral_const_mul, integral_sub_right_eq_self G τ]
  rw [this, norm_mul]
  have : ‖Complex.exp (-((q * τ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [this, one_mul]

theorem exp_rpow_absorb {ρ β c C₀ : ℝ} (hρ : 0 < ρ) (hρβ : ρ < β) (hc : 0 < c) (hC₀ : 0 ≤ C₀) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 ≤ t → C₀ * t ^ ρ ≤ (c / 2) * t ^ β + D := by
  set T : ℝ := (2 * C₀ / c) ^ (1 / (β - ρ)) with hT
  refine ⟨C₀ * T ^ ρ, by positivity, fun t ht => ?_⟩
  have hT0 : 0 ≤ T := Real.rpow_nonneg (by positivity) _
  rcases le_total t T with h | h
  · have : t ^ ρ ≤ T ^ ρ := Real.rpow_le_rpow ht h hρ.le
    have : 0 ≤ (c / 2) * t ^ β := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht h hρ.le) hC₀]
  · have hTβ : T ^ (β - ρ) = 2 * C₀ / c := by
      rw [hT, ← Real.rpow_mul (by positivity)]
      rw [one_div, inv_mul_cancel₀ (by linarith)]; simp
    have h1 : T ^ (β - ρ) ≤ t ^ (β - ρ) := Real.rpow_le_rpow hT0 h (by linarith)
    rw [hTβ] at h1
    have h2 : t ^ β = t ^ ρ * t ^ (β - ρ) := by
      rw [← Real.rpow_add' ht (by linarith)]; ring_nf
    have htρ : 0 ≤ t ^ ρ := Real.rpow_nonneg ht _
    have h3 : 2 * C₀ / c * c / 2 = C₀ := by field_simp
    have : C₀ * t ^ ρ ≤ (c / 2) * t ^ β := by
      rw [h2]
      have : (2 * C₀ / c) * (c / 2) ≤ t ^ (β - ρ) * (c / 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h4 : (2 * C₀ / c) * (c / 2) = C₀ := by field_simp
      rw [h4] at this
      nlinarith [mul_le_mul_of_nonneg_left this htρ]
    have : 0 ≤ C₀ * T ^ ρ := by positivity
    linarith

/-- Uniform (in the period `L ≥ 1` and the translation `τ`) lattice sum of the multiplier symbol
against `exp(C₀|q|^ρ)`, for `ρ < 1/σ`: `L⁻¹ ∑_{n∈ℤ} |φ̂_τ(2πn/L)| e^{C₀ |2πn/L|^ρ} ≤ K`. -/
theorem multiplier_lattice_bound {σ C : ℝ} (hσ : 0 < σ) (hC : 1 ≤ C) {φ : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Set.Icc (-R) R)
    (hG : GevreyBound σ C φ) {ρ C₀ : ℝ} (hρ : 0 < ρ) (hρσ : ρ < 1 / σ) (hC₀ : 0 ≤ C₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∀ τ : ℝ,
      Summable (fun n : ℤ => ‖multiplierFT (fun x => φ (x - τ)) (2 * π * n / L)‖ *
        Real.exp (C₀ * |2 * π * n / L| ^ ρ)) ∧
      L⁻¹ * ∑' n : ℤ, ‖multiplierFT (fun x => φ (x - τ)) (2 * π * n / L)‖ *
        Real.exp (C₀ * |2 * π * n / L| ^ ρ) ≤ K := by
  obtain ⟨K₀, c, hK₀, hc, hdec⟩ := multiplierFT_decay hσ hC hR hφ hs hG
  obtain ⟨D, hD0, hD⟩ := exp_rpow_absorb (β := 1 / σ) (c := c) hρ hρσ hc hC₀
  set I : ℝ := ∫ x in Ioi (0 : ℝ), expProfile (c / 2) (1 / σ) x with hI
  have hβ : 0 < 1 / σ := by positivity
  have hc2 : 0 < c / 2 := by positivity
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun x _ => (expProfile_pos _ _ _).le
  refine ⟨K₀ * Real.exp D * (1 + I / π), by positivity, fun L hL τ => ?_⟩
  have hL0 : 0 < L := by linarith
  set h : ℝ := 2 * π / L with hh
  have hh0 : 0 < h := by positivity
  have hpt : ∀ n : ℤ, ‖multiplierFT (fun x => φ (x - τ)) (2 * π * n / L)‖ *
      Real.exp (C₀ * |2 * π * n / L| ^ ρ) ≤ K₀ * Real.exp D * latticeProfile (c / 2) (1 / σ) h n := by
    intro n
    have hξ : |2 * π * n / L| = |h * n| := by
      rw [hh]; congr 1; ring
    rw [multiplierFT_translate, hξ]
    have h1 := hdec (2 * π * n / L)
    rw [hξ] at h1
    have h2 := hD |h * n| (abs_nonneg _)
    unfold latticeProfile expProfile
    calc ‖multiplierFT φ (2 * π * n / L)‖ * Real.exp (C₀ * |h * n| ^ ρ)
        ≤ (K₀ * Real.exp (-c * |h * n| ^ (1 / σ))) * Real.exp (C₀ * |h * n| ^ ρ) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ (K₀ * Real.exp (-c * |h * n| ^ (1 / σ))) *
            Real.exp ((c / 2) * |h * n| ^ (1 / σ) + D) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)
      _ = K₀ * Real.exp D * Real.exp (-(c / 2) * |h * n| ^ (1 / σ)) := by
          rw [mul_assoc, ← Real.exp_add]
          have e : -c * |h * n| ^ (1 / σ) + ((c / 2) * |h * n| ^ (1 / σ) + D) =
              -(c / 2) * |h * n| ^ (1 / σ) + D := by ring
          rw [e, Real.exp_add, mul_assoc, mul_comm (Real.exp (-(c / 2) * |h * n| ^ (1 / σ)))]
  have hsum := summable_latticeProfile hc2 hβ hh0
  have hsum' : Summable (fun n : ℤ => ‖multiplierFT (fun x => φ (x - τ)) (2 * π * n / L)‖ *
        Real.exp (C₀ * |2 * π * n / L| ^ ρ)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hpt (hsum.mul_left _)
  refine ⟨hsum', ?_⟩
  have h3 := hsum'.tsum_le_tsum hpt (hsum.mul_left _)
  rw [tsum_mul_left] at h3
  have h4 := tsum_latticeProfile_le hc2 hβ hh0
  have h5 : 2 * (I / h) = L * (I / π) := by
    rw [hh]; field_simp
  have h6 : ∑' n : ℤ, latticeProfile (c / 2) (1 / σ) h n ≤ 1 + L * (I / π) := by
    linarith
  calc L⁻¹ * ∑' n : ℤ, ‖multiplierFT (fun x => φ (x - τ)) (2 * π * n / L)‖ *
        Real.exp (C₀ * |2 * π * n / L| ^ ρ)
      ≤ L⁻¹ * (K₀ * Real.exp D * (1 + L * (I / π))) := by
        gcongr
        exact h3.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
    _ = K₀ * Real.exp D * (L⁻¹ + I / π) := by field_simp
    _ ≤ K₀ * Real.exp D * (1 + I / π) := by
        have : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
        gcongr

end NlsGge.InfiniteVolume.PositiveEnergy
