import NlsGge.InfiniteVolume.Hierarchy.UniquenessYoung
import NlsGge.InfiniteVolume.Hierarchy.UniquenessCells
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalAnalytic

/-!
# HI-01 helpers (hard-chain, round 52): weak triangle inequality and the cutoff transfer



* `factorialNormSq_sub_le`: `N²(u − v) ≤ 2N²(u) + 2N²(v)` (the source adds the norms of `u` and `v`; the
  weak form `|a − b|² ≤ 2|a|² + 2|b|²` suffices for `≤ C_J L B_L`).
* `binom_weight_le`: normalized Leibniz coefficients
  `C(k,a) h^k/((k!)²(k+1)^{a_H/2}) ≤ (h^a/(a!)²)·(h^{k−a}/(((k−a)!)²(k−a+1)^{a_H/2}))`.
* `transfer_pointwise`: `α_k |∂^k(g z)(x)| ≤ (c ∗ t(x))_k` with `c_a = h^a G_a/(a!)²` (`G_a ≥ sup|g^{(a)}|`)
  and `t_m(x) = 1_I(x) α_m |z^{(m)}(x)|`, when all derivatives of `g` vanish off `I`.
* `young_ennreal`: the ENNReal (truncated) Young inequality `Σ_k s_k² ≤ (Σ c)² Σ_m t_m²`.
* `cutoff_transfer`: `Σ_k w_k ∫_ℝ |∂^k(gz)|² ≤ (Σ c)² Σ_k w_k ∫_I |∂^k z|²`, i.e.
  `N_{h,ℝ}(g z)² ≤ (Σ c)² N_{h,I}(z)²` with the literal weights of `factorialNormSq` (`p = 4`).
The Gevrey/Cauchy estimate `Σ c ≤ C` for `g = a_S χ(·/L)` is not part of this file.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

open NlsGge.InfiniteVolume.Hierarchy

/-! ## weak triangle inequality -/

theorem contDiff_smoothLocal (u : SmoothLocal) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u.toFun := by
  have := u.contDiffOn
  rw [TopologicalSpace.Opens.coe_top, contDiffOn_univ] at this
  exact this

theorem factorialNormSq_sub_le (aH r : ℝ) (I : Set ℝ) (u v w : SmoothLocal)
    (hw : w.toFun = fun x => u.toFun x - v.toFun x) :
    factorialNormSq aH r I w ≤ 2 * factorialNormSq aH r I u + 2 * factorialNormSq aH r I v := by
  have hu := contDiff_smoothLocal u
  have hv := contDiff_smoothLocal v
  simp only [factorialNormSq_eq]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  have hmu : Measurable fun x => ENNReal.ofReal (‖iteratedDeriv j u.toFun x‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hu.continuous_iteratedDeriv j (by exact_mod_cast le_top)).norm.pow 2).measurable
  have hpt : ∀ x, ENNReal.ofReal (‖iteratedDeriv j w.toFun x‖ ^ 2) ≤
      2 * ENNReal.ofReal (‖iteratedDeriv j u.toFun x‖ ^ 2) + 2 * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2) := by
    intro x
    have hd : iteratedDeriv j w.toFun x = iteratedDeriv j u.toFun x - iteratedDeriv j v.toFun x := by
      rw [hw]
      exact iteratedDeriv_sub (hu.of_le (by exact_mod_cast le_top)).contDiffAt
        (hv.of_le (by exact_mod_cast le_top)).contDiffAt
    rw [hd]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h0 := norm_sub_le (iteratedDeriv j u.toFun x) (iteratedDeriv j v.toFun x)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    nlinarith [sq_nonneg (‖iteratedDeriv j u.toFun x‖ - ‖iteratedDeriv j v.toFun x‖)]
  calc NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH r j *
        ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv j w.toFun x‖ ^ 2)
      ≤ NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH r j *
        ∫⁻ x in I, (2 * ENNReal.ofReal (‖iteratedDeriv j u.toFun x‖ ^ 2) +
          2 * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (lintegral_mono hpt) zero_le
    _ = 2 * (NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH r j *
          ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv j u.toFun x‖ ^ 2)) +
        2 * (NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH r j *
          ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) := by
        rw [lintegral_add_left (hmu.const_mul 2), lintegral_const_mul _ hmu,
          lintegral_const_mul' _ _ (by simp)]
        ring

/-! ## normalized Leibniz coefficients -/

/-- `α_k = h^k / ((k!)² (k+1)^{a_H/2})`, so that the factorial weight is `α_k²` -/
def alphaW (aH h : ℝ) (k : ℕ) : ℝ := h ^ k / ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (aH / 2))

theorem alphaW_nonneg {aH h : ℝ} (hh : 0 ≤ h) (k : ℕ) : 0 ≤ alphaW aH h k := by
  unfold alphaW; positivity

theorem weight_eq_alphaW_sq (aH h : ℝ) (k : ℕ) :
    NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH h k = ENNReal.ofReal (alphaW aH h k ^ 2) := by
  unfold NlsGge.InfiniteVolume.PositiveEnergy.weight alphaW
  congr 1
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← Real.rpow_natCast (((k : ℝ) + 1) ^ (aH / 2)) 2,
    ← Real.rpow_mul hk.le]
  push_cast
  congr 2
  · ring_nf
  · rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · ring_nf

theorem binom_weight_le {aH h : ℝ} (haH : 0 ≤ aH) (hh : 0 ≤ h) {k a : ℕ} (ha : a ≤ k) :
    (k.choose a : ℝ) * alphaW aH h k ≤ (h ^ a / (a.factorial : ℝ) ^ 2) * alphaW aH h (k - a) := by
  unfold alphaW
  have hfa : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hfb : (0 : ℝ) < (k - a).factorial := by exact_mod_cast Nat.factorial_pos (k - a)
  have hfk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hch : (k.choose a : ℝ) * a.factorial * (k - a).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  have hc1 : (1 : ℝ) ≤ k.choose a := by exact_mod_cast Nat.choose_pos ha
  have hab : (a.factorial : ℝ) * (k - a).factorial ≤ k.factorial := by
    nlinarith [mul_pos hfa hfb]
  have hp1 : ((k - a : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by
    have : ((k - a : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k a
    linarith
  have hr : (((k - a : ℕ) : ℝ) + 1) ^ (aH / 2) ≤ ((k : ℝ) + 1) ^ (aH / 2) :=
    Real.rpow_le_rpow (by positivity) hp1 (by positivity)
  have hr0 : 0 < (((k - a : ℕ) : ℝ) + 1) ^ (aH / 2) := by positivity
  have hpow : h ^ k = h ^ a * h ^ (k - a) := by rw [← pow_add, Nat.add_sub_cancel' ha]
  rw [hpow]
  -- `C(k,a)/(k!)² = 1/(a!(k−a)! k!) ≤ 1/((a!)²((k−a)!)²)`
  have key : (k.choose a : ℝ) / ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (aH / 2)) ≤
      1 / (a.factorial : ℝ) ^ 2 * (1 / (((k - a).factorial : ℝ) ^ 2 * (((k - a : ℕ) : ℝ) + 1) ^ (aH / 2))) := by
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hkr : (0 : ℝ) < ((k : ℝ) + 1) ^ (aH / 2) := by positivity
    calc (k.choose a : ℝ) * ((a.factorial : ℝ) ^ 2 * (((k - a).factorial : ℝ) ^ 2 *
          (((k - a : ℕ) : ℝ) + 1) ^ (aH / 2)))
        = k.factorial * ((a.factorial : ℝ) * (k - a).factorial) * (((k - a : ℕ) : ℝ) + 1) ^ (aH / 2) := by
          rw [← hch]; ring
      _ ≤ k.factorial * k.factorial * ((k : ℝ) + 1) ^ (aH / 2) := by gcongr
      _ = (k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (aH / 2) := by ring
  have hh0 : 0 ≤ h ^ a * h ^ (k - a) := by positivity
  calc (k.choose a : ℝ) * (h ^ a * h ^ (k - a) / ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (aH / 2)))
      = h ^ a * h ^ (k - a) * ((k.choose a : ℝ) / ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (aH / 2))) := by
        ring
    _ ≤ h ^ a * h ^ (k - a) * (1 / (a.factorial : ℝ) ^ 2 *
          (1 / (((k - a).factorial : ℝ) ^ 2 * (((k - a : ℕ) : ℝ) + 1) ^ (aH / 2)))) :=
        mul_le_mul_of_nonneg_left key hh0
    _ = _ := by ring

/-! ## pointwise transfer -/

theorem transfer_pointwise {aH h : ℝ} (haH : 0 ≤ aH) (hh : 0 ≤ h) {g z : ℝ → ℂ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hz : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) z)
    (I : Set ℝ) (hgI : ∀ a x, x ∉ I → iteratedDeriv a g x = 0) (G : ℕ → ℝ)
    (hG : ∀ a x, ‖iteratedDeriv a g x‖ ≤ G a) (x : ℝ) (k : ℕ) :
    alphaW aH h k * ‖iteratedDeriv k (fun y => g y * z y) x‖ ≤
      conv (fun a => h ^ a * G a / (a.factorial : ℝ) ^ 2)
        (fun m => I.indicator (fun y => alphaW aH h m * ‖iteratedDeriv m z y‖) x) k := by
  have hL : iteratedDeriv k (fun y => g y * z y) x = ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℂ) * iteratedDeriv i g x * iteratedDeriv (k - i) z x :=
    iteratedDeriv_mul (hg.of_le (by exact_mod_cast le_top)).contDiffAt
      (hz.of_le (by exact_mod_cast le_top)).contDiffAt
  have hα := alphaW_nonneg (aH := aH) hh k
  by_cases hx : x ∈ I
  · rw [hL, conv]
    calc alphaW aH h k * ‖∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℂ) * iteratedDeriv i g x * iteratedDeriv (k - i) z x‖
        ≤ alphaW aH h k * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * G i * ‖iteratedDeriv (k - i) z x‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) hα
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          gcongr
          exact hG i x
      _ = ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * alphaW aH h k) * G i *
            ‖iteratedDeriv (k - i) z x‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.range (k + 1), (h ^ i * G i / (i.factorial : ℝ) ^ 2) *
            I.indicator (fun y => alphaW aH h (k - i) * ‖iteratedDeriv (k - i) z y‖) x := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Set.indicator_of_mem hx]
          have hG0 : 0 ≤ G i := (norm_nonneg _).trans (hG i x)
          have hb := binom_weight_le haH hh hik
          have hn := norm_nonneg (iteratedDeriv (k - i) z x)
          calc (k.choose i : ℝ) * alphaW aH h k * G i * ‖iteratedDeriv (k - i) z x‖
              ≤ (h ^ i / (i.factorial : ℝ) ^ 2) * alphaW aH h (k - i) * G i *
                  ‖iteratedDeriv (k - i) z x‖ := by gcongr
            _ = _ := by ring
  · have h0 : iteratedDeriv k (fun y => g y * z y) x = 0 := by
      rw [hL]
      exact Finset.sum_eq_zero fun i _ => by rw [hgI i x hx]; simp
    rw [h0, norm_zero, mul_zero]
    unfold conv
    exact Finset.sum_nonneg fun i _ => by simp [Set.indicator_of_notMem hx]

/-! ## ENNReal Young -/

theorem young_ennreal {c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n) (hc : Summable c) {s t : ℕ → ℝ}
    (hs0 : ∀ k, 0 ≤ s k) (ht0 : ∀ m, 0 ≤ t m) (hst : ∀ k, s k ≤ conv c t k) :
    ∑' k, ENNReal.ofReal (s k ^ 2) ≤ ENNReal.ofReal ((∑' n, c n) ^ 2) * ∑' m, ENNReal.ofReal (t m ^ 2) := by
  refine ENNReal.tsum_le_of_sum_range_le fun K => ?_
  set tK : ℕ → ℝ := fun m => if m < K then t m else 0 with htK
  have htK0 : ∀ m, 0 ≤ tK m := fun m => by simp only [htK]; split_ifs <;> simp [ht0 m]
  have hsum : Summable fun m => tK m ^ 2 :=
    summable_of_ne_finset_zero (s := Finset.range K) fun m hm => by
      simp only [Finset.mem_range] at hm; simp [htK, hm]
  obtain ⟨hcs, hY⟩ := young_conv_sq hc0 htK0 hc hsum
  have hconv : ∀ k < K, conv c t k = conv c tK k := by
    intro k hk
    unfold conv
    refine Finset.sum_congr rfl fun a ha => ?_
    have : k - a < K := lt_of_le_of_lt (Nat.sub_le k a) hk
    simp [htK, this]
  have hfin : ∑' m, tK m ^ 2 = ∑ m ∈ Finset.range K, t m ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range K) fun m hm => by
      simp only [Finset.mem_range] at hm; simp [htK, hm]]
    exact Finset.sum_congr rfl fun m hm => by simp [htK, Finset.mem_range.mp hm]
  have hreal : ∑ k ∈ Finset.range K, s k ^ 2 ≤ (∑' n, c n) ^ 2 * ∑ m ∈ Finset.range K, t m ^ 2 := by
    calc ∑ k ∈ Finset.range K, s k ^ 2 ≤ ∑ k ∈ Finset.range K, conv c tK k ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [← hconv k (Finset.mem_range.mp hk)]
          exact pow_le_pow_left₀ (hs0 k) (hst k) 2
      _ ≤ ∑' k, conv c tK k ^ 2 := hcs.sum_le_tsum _ (fun k _ => sq_nonneg _)
      _ ≤ _ := by rw [← hfin]; exact hY
  calc ∑ k ∈ Finset.range K, ENNReal.ofReal (s k ^ 2)
      = ENNReal.ofReal (∑ k ∈ Finset.range K, s k ^ 2) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _).symm
    _ ≤ ENNReal.ofReal ((∑' n, c n) ^ 2 * ∑ m ∈ Finset.range K, t m ^ 2) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((∑' n, c n) ^ 2) * ∑ m ∈ Finset.range K, ENNReal.ofReal (t m ^ 2) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_sum_of_nonneg fun m _ => sq_nonneg _]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum _) zero_le

/-! ## the cutoff transfer -/

theorem cutoff_transfer {aH h : ℝ} (haH : 0 ≤ aH) (hh : 0 ≤ h) {g z : ℝ → ℂ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hz : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) z)
    {I : Set ℝ} (hI : MeasurableSet I) (hgI : ∀ a x, x ∉ I → iteratedDeriv a g x = 0) (G : ℕ → ℝ)
    (hG : ∀ a x, ‖iteratedDeriv a g x‖ ≤ G a)
    (hc : Summable fun a => h ^ a * G a / (a.factorial : ℝ) ^ 2) :
    ∑' k, NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH h k *
        ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (fun y => g y * z y) x‖ ^ 2) ≤
      ENNReal.ofReal ((∑' a, h ^ a * G a / (a.factorial : ℝ) ^ 2) ^ 2) *
        ∑' k, NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH h k *
          ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv k z x‖ ^ 2) := by
  set c : ℕ → ℝ := fun a => h ^ a * G a / (a.factorial : ℝ) ^ 2 with hcdef
  have hc0 : ∀ a, 0 ≤ c a := fun a => by
    have : 0 ≤ G a := (norm_nonneg _).trans (hG a 0)
    simp only [hcdef]; positivity
  have hcont : ∀ k, Continuous (fun x => ‖iteratedDeriv k (fun y => g y * z y) x‖) := fun k =>
    ((hg.mul hz).continuous_iteratedDeriv k (by exact_mod_cast le_top)).norm
  have hzc : ∀ m, Continuous (fun x => ‖iteratedDeriv m z x‖) := fun m =>
    (hz.continuous_iteratedDeriv m (by exact_mod_cast le_top)).norm
  -- pointwise Young
  have hpt : ∀ x, ∑' k, ENNReal.ofReal ((alphaW aH h k * ‖iteratedDeriv k (fun y => g y * z y) x‖) ^ 2) ≤
      ENNReal.ofReal ((∑' n, c n) ^ 2) *
        ∑' m, ENNReal.ofReal ((I.indicator (fun y => alphaW aH h m * ‖iteratedDeriv m z y‖) x) ^ 2) := by
    intro x
    refine young_ennreal hc0 hc (fun k => mul_nonneg (alphaW_nonneg hh k) (norm_nonneg _))
      (fun m => ?_) (fun k => transfer_pointwise haH hh hg hz I hgI G hG x k)
    by_cases hx : x ∈ I
    · rw [Set.indicator_of_mem hx]; exact mul_nonneg (alphaW_nonneg hh m) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hx]
  -- integrate
  have hL : ∑' k, NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH h k *
        ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (fun y => g y * z y) x‖ ^ 2) =
      ∫⁻ x, ∑' k, ENNReal.ofReal ((alphaW aH h k * ‖iteratedDeriv k (fun y => g y * z y) x‖) ^ 2) := by
    have hmL : ∀ k, AEMeasurable (fun x =>
        ENNReal.ofReal ((alphaW aH h k * ‖iteratedDeriv k (fun y => g y * z y) x‖) ^ 2)) := fun k =>
      (((continuous_const.mul (hcont k)).pow 2).measurable.ennreal_ofReal).aemeasurable
    rw [lintegral_tsum hmL]
    refine tsum_congr fun k => ?_
    rw [weight_eq_alphaW_sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
  have hR : ∫⁻ x, ∑' m, ENNReal.ofReal ((I.indicator (fun y => alphaW aH h m * ‖iteratedDeriv m z y‖) x) ^ 2) =
      ∑' k, NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH h k *
          ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv k z x‖ ^ 2) := by
    have hmeas : ∀ m, Measurable fun x =>
        ENNReal.ofReal ((I.indicator (fun y => alphaW aH h m * ‖iteratedDeriv m z y‖) x) ^ 2) := fun m =>
      ENNReal.measurable_ofReal.comp (((continuous_const.mul (hzc m)).measurable.indicator hI).pow_const 2)
    rw [lintegral_tsum fun m => (hmeas m).aemeasurable]
    refine tsum_congr fun m => ?_
    have hind : (fun x => ENNReal.ofReal ((I.indicator (fun y => alphaW aH h m * ‖iteratedDeriv m z y‖) x) ^ 2)) =
        I.indicator (fun x => ENNReal.ofReal (alphaW aH h m ^ 2) * ENNReal.ofReal (‖iteratedDeriv m z x‖ ^ 2)) := by
      funext x
      by_cases hx : x ∈ I
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
    rw [hind, lintegral_indicator hI, weight_eq_alphaW_sq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hL, ← hR, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono hpt

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
