import NlsGge.InfiniteVolume.Hierarchy.LocalNorms
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalLocal

/-!
# HI-01 helpers (hard-chain, round 50): the adaptive-radius energy bound



* `positiveEnergy_split`: for `0 < h ≤ r`, pointwise
  `e^H_h ≤ Σ_{k<d} (low terms at h) + (h/r)^{2d} e^H_r` (the source's "positivity gives ... `≤ (h/r)^{2d} E`").
* `lintegral_positiveEnergy_adaptive`: integrated over a set, with `(h/r)^{2d} E_r ≤ 1`, the energy at radius `h`
  is at most the low-order part plus one.
* `adaptive_radius_pow`: for `h = r X^{-1/(2d)}`, `(h/r)^{2d} = X⁻¹`.
* `factorialNormSq_le_of_energy_le`: certified HI-07 (`scaled_factorialNorm_bound`) on one cell: if the cell energy
  at radius `h ≤ 1` is at most `B` and `h B ≤ 1`, then `N_{h,I}² ≤ 4 C e^C B` (the source's "exponential and
  polynomial factors are bounded uniformly for all sufficiently large `L`", via `h_L(B_L+1) → 0`).
The low-order bound `B_L ≤ C L^ε` (jets through order `d−1`) and the sum over the `4L` cells are not in this file.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

open NlsGge.InfiniteVolume.Hierarchy

/-- the `k`-th real coefficient of the positive energy density -/
def energyCoeff (c : ℕ → ℝ≥0) (aH r : ℝ) (k : ℕ) : ℝ :=
  (c k : ℝ) * r ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)

theorem positiveEnergy_eq (c : ℕ → ℝ≥0) (aH r : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    positiveEnergy c aH r u x =
      ∑' k : ℕ, ENNReal.ofReal (energyCoeff c aH r k * NlsGge.Hierarchy.Positive.density k u x) := rfl

theorem energyCoeff_le {c : ℕ → ℝ≥0} {aH h r : ℝ} (hh : 0 < h) (hhr : h ≤ r) {d k : ℕ} (hk : d ≤ k) :
    energyCoeff c aH h k ≤ (h / r) ^ (2 * d) * energyCoeff c aH r k := by
  have hr : 0 < r := lt_of_lt_of_le hh hhr
  have hq0 : 0 ≤ h / r := div_nonneg hh.le hr.le
  have hq1 : h / r ≤ 1 := (div_le_one hr).mpr hhr
  have hD : 0 < (k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH := by positivity
  unfold energyCoeff
  have hpow : h ^ (2 * k) = (h / r) ^ (2 * k) * r ^ (2 * k) := by
    rw [div_pow, div_mul_cancel₀ _ (pow_pos hr _).ne']
  have hmono : (h / r) ^ (2 * k) ≤ (h / r) ^ (2 * d) := pow_le_pow_of_le_one hq0 hq1 (by omega)
  rw [hpow]
  have e : (c k : ℝ) * ((h / r) ^ (2 * k) * r ^ (2 * k)) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH) =
      (h / r) ^ (2 * k) * ((c k : ℝ) * r ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)) := by
    ring
  rw [e]
  have h1 : 0 ≤ (c k : ℝ) := (c k).2
  exact mul_le_mul_of_nonneg_right hmono (by positivity)

/-- pointwise split of the positive energy at a smaller radius -/
theorem positiveEnergy_split (c : ℕ → ℝ≥0) (aH : ℝ) {h r : ℝ} (hh : 0 < h) (hhr : h ≤ r) (d : ℕ)
    (u : ℝ → ℂ) (x : ℝ) :
    positiveEnergy c aH h u x ≤
      (∑ k ∈ Finset.range d,
        ENNReal.ofReal (energyCoeff c aH h k * NlsGge.Hierarchy.Positive.density k u x)) +
      ENNReal.ofReal ((h / r) ^ (2 * d)) * positiveEnergy c aH r u x := by
  set g : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (energyCoeff c aH h k * NlsGge.Hierarchy.Positive.density k u x) with hg
  set G : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (energyCoeff c aH r k * NlsGge.Hierarchy.Positive.density k u x) with hG
  have hsplit : positiveEnergy c aH h u x = (∑ k ∈ Finset.range d, g k) + ∑' k, g (k + d) := by
    rw [positiveEnergy_eq]
    exact (ENNReal.summable.hasSum.sum_range_add).tsum_eq
  rw [hsplit]
  gcongr
  have hr : 0 < r := lt_of_lt_of_le hh hhr
  have htail : ∀ k, g (k + d) ≤ ENNReal.ofReal ((h / r) ^ (2 * d)) * G (k + d) := by
    intro k
    simp only [hg, hG]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hρ := NlsGge.Hierarchy.Positive.density_nonneg (k + d) u x
    have := energyCoeff_le (c := c) (aH := aH) hh hhr (d := d) (k := k + d) (by omega)
    nlinarith
  calc ∑' k, g (k + d) ≤ ∑' k, ENNReal.ofReal ((h / r) ^ (2 * d)) * G (k + d) := ENNReal.tsum_le_tsum htail
    _ = ENNReal.ofReal ((h / r) ^ (2 * d)) * ∑' k, G (k + d) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((h / r) ^ (2 * d)) * ∑' k, G k := by
        exact mul_le_mul_of_nonneg_left (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective d) G) zero_le
    _ = ENNReal.ofReal ((h / r) ^ (2 * d)) * positiveEnergy c aH r u x := by
        rw [positiveEnergy_eq]

/-- integrated: the adaptive-radius energy is the low-order part plus at most one -/
theorem lintegral_positiveEnergy_adaptive (c : ℕ → ℝ≥0) (aH : ℝ) {h r : ℝ} (hh : 0 < h) (hhr : h ≤ r)
    (d : ℕ) {u : ℝ → ℂ} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (I : Set ℝ)
    (hE : ENNReal.ofReal ((h / r) ^ (2 * d)) * ∫⁻ x in I, positiveEnergy c aH r u x ≤ 1) :
    ∫⁻ x in I, positiveEnergy c aH h u x ≤
      (∫⁻ x in I, ∑ k ∈ Finset.range d,
        ENNReal.ofReal (energyCoeff c aH h k * NlsGge.Hierarchy.Positive.density k u x)) + 1 := by
  have hmeas : Measurable (positiveEnergy c aH r u) := by
    have : positiveEnergy c aH r u = fun x => ∑' k : ℕ,
        ENNReal.ofReal (energyCoeff c aH r k * NlsGge.Hierarchy.Positive.density k u x) :=
      funext (positiveEnergy_eq c aH r u)
    rw [this]
    exact Measurable.ennreal_tsum fun k => ENNReal.measurable_ofReal.comp
      (measurable_const.mul (continuous_density hu k).measurable)
  calc ∫⁻ x in I, positiveEnergy c aH h u x
      ≤ ∫⁻ x in I, ((∑ k ∈ Finset.range d,
          ENNReal.ofReal (energyCoeff c aH h k * NlsGge.Hierarchy.Positive.density k u x)) +
          ENNReal.ofReal ((h / r) ^ (2 * d)) * positiveEnergy c aH r u x) :=
        lintegral_mono fun x => positiveEnergy_split c aH hh hhr d u x
    _ ≤ (∫⁻ x in I, ∑ k ∈ Finset.range d,
          ENNReal.ofReal (energyCoeff c aH h k * NlsGge.Hierarchy.Positive.density k u x)) +
        ∫⁻ x in I, ENNReal.ofReal ((h / r) ^ (2 * d)) * positiveEnergy c aH r u x :=
        le_of_eq (lintegral_add_right' _ (hmeas.const_mul _).aemeasurable)
    _ ≤ _ := by
        gcongr
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact hE

/-- the adaptive radius `h = r X^{-1/(2d)}` -/
theorem adaptive_radius_pow {r X : ℝ} (hr : 0 < r) (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d) :
    (r * X ^ (-(1 / (2 * (d : ℝ)))) / r) ^ (2 * d) = X⁻¹ := by
  rw [mul_div_cancel_left₀ _ hr.ne', ← Real.rpow_mul_natCast hX.le]
  have hd' : (2 * (d : ℝ)) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have he : -(1 / (2 * (d : ℝ))) * ((2 * d : ℕ) : ℝ) = -1 := by push_cast; field_simp
  rw [he, Real.rpow_neg_one]

/-- certified HI-07 on one cell, with energy at most `B` and `h B ≤ 1` -/
theorem factorialNormSq_le_of_energy_le (aH : ℝ) (haH : 2 < aH) (cmin cmax : ℝ≥0)
    (hcmin : 0 < cmin) (hcmax : cmin ≤ cmax) :
    ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cmin ≤ c k ∧ c k ≤ cmax) →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ I : Set ℝ, Set.OrdConnected I → (1 : ℝ≥0∞) ≤ volume I →
      ∀ u : SmoothLocal, ∀ B : ℝ, 0 ≤ B → h * B ≤ 1 →
      ∫⁻ x in I, positiveEnergy c aH h u.toFun x ≤ ENNReal.ofReal B →
        factorialNormSq aH h I u ≤ ENNReal.ofReal (4 * C * Real.exp C * B) := by
  obtain ⟨C, hC, hbd⟩ := scaled_factorialNorm_bound aH haH cmin cmax hcmin hcmax
  refine ⟨C, hC, fun c hc h hh hh1 I hI hvol u B hB hhB hEB => ?_⟩
  have hfin : ∫⁻ x in I, positiveEnergy c aH h u.toFun x < ⊤ :=
    lt_of_le_of_lt hEB ENNReal.ofReal_lt_top
  obtain ⟨-, hle⟩ := hbd c hc h hh hh1 I hI hvol u hfin
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  set E := (∫⁻ x in I, positiveEnergy c aH h u.toFun x).toReal with hEdef
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hEB' : E ≤ B := by
    rw [hEdef]
    exact ENNReal.toReal_le_of_le_ofReal hB hEB
  have hs : Real.sqrt (h * E) ≤ 1 := by
    rw [Real.sqrt_le_one]
    calc h * E ≤ h * B := mul_le_mul_of_nonneg_left hEB' hh.le
      _ ≤ 1 := hhB
  have hs0 : 0 ≤ Real.sqrt (h * E) := Real.sqrt_nonneg _
  have h1 : (1 + Real.sqrt (h * E)) ^ 2 ≤ 4 := by nlinarith
  have h2 : Real.exp (C * Real.sqrt (h * E)) ≤ Real.exp C := by
    apply Real.exp_le_exp.mpr; nlinarith
  calc C * E * (1 + Real.sqrt (h * E)) ^ 2 * Real.exp (C * Real.sqrt (h * E))
      ≤ C * B * 4 * Real.exp C := by
        have hexp0 : 0 ≤ Real.exp (C * Real.sqrt (h * E)) := (Real.exp_pos _).le
        have hsq0 : 0 ≤ (1 + Real.sqrt (h * E)) ^ 2 := sq_nonneg _
        gcongr
    _ = 4 * C * Real.exp C * B := by ring

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
