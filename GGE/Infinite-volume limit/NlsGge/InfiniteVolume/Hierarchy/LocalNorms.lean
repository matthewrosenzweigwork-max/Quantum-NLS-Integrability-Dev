import NlsGge.InfiniteVolume.Hierarchy.Energy
import NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse

/-!
# Uniform local inverse bounds for HI-07


The independent approved target includes unbounded intervals; this file's
bounded-interval helpers are supporting results only.
-/
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy
namespace LocalNorms
open Finset NlsGge.Hierarchy.Positive PositiveEnergy PositiveEnergy.RiccatiInverse

/-- The damped pointwise bound is uniform over intervals of length at least one half.
The proof repeats the certified finite-partial-sum argument, replacing the
interval-dependent coefficient `|I|⁻¹` by its common upper bound two. -/
theorem riccatiNormSq_le_interval_energy_uniform {p a b θ : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∀ α β : ℝ, (1 / 2 : ℝ) ≤ β - α →
      ∀ (v : SmoothLocal) (x : ℝ), x ∈ Set.Icc α β →
      riccatiNormSq p a b θ v x ≤ C * ∫⁻ y in Set.Icc α β, energy p a b v y := by
  obtain ⟨C₀, hC₀, hshift⟩ := shift_weight_bound (p := p) hb ha hθ0 hθ1
  refine ⟨(3 + C₀).toNNReal, fun α β hlen v x hx => ?_⟩
  have hαβ : α < β := by linarith only [hlen]
  have hL : 0 < β - α := sub_pos.mpr hαβ
  have hu : ContDiff ℝ ∞ v.toFun := contDiffOn_univ.mp (by simpa using v.contDiffOn)
  set E := ∫⁻ y in Set.Icc α β, energy p a b v y
  -- pointwise bounds by the energy
  have hpart : ∀ (J : ℕ) (y : ℝ),
      ENNReal.ofReal (∑ j ∈ range J, wR p a b j * density j v.toFun y) ≤ energy p a b v y := by
    intro J y
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (wR_pos hb j).le
      (density_nonneg j _ y))]
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (range J))
    refine sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (wR_pos hb j).le]
    rfl
  refine ENNReal.tsum_le_of_sum_range_le fun J => ?_
  set f := SJ p a b θ v.toFun J
  set f' := SJ' p a b θ v.toFun J
  have hfd : ∀ y, HasDerivAt f (f' y) y := fun y => hasDerivAt_SJ hu J y
  have hf'c : Continuous f' := continuous_SJ' hu J
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hfd y).continuousAt
  have hf0 : ∀ y, 0 ≤ f y := fun y => SJ_nonneg hb _ J y
  have hint1 : ENNReal.ofReal (∫ y in Set.Icc α β, f y) ≤ E := by
    rw [ofReal_integral_eq_lintegral_ofReal hfc.integrableOn_Icc
      (Filter.Eventually.of_forall hf0)]
    refine lintegral_mono fun y => ?_
    exact (ENNReal.ofReal_le_ofReal (SJ_le hb hθ0.le hθ1.le _ J y)).trans (hpart J y)
  have hint2 : ENNReal.ofReal (∫ y in Set.Icc α β, |f' y|) ≤ ENNReal.ofReal (1 + C₀) * E := by
    rw [ofReal_integral_eq_lintegral_ofReal hf'c.abs.integrableOn_Icc
      (Filter.Eventually.of_forall fun y => abs_nonneg _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    calc ENNReal.ofReal |f' y|
        ≤ ENNReal.ofReal ((1 + C₀) * ∑ j ∈ range (J + 1), wR p a b j * density j v.toFun y) :=
          ENNReal.ofReal_le_ofReal (abs_SJ'_le hb hθ0.le hθ1.le hC₀ hshift _ J y)
      _ = ENNReal.ofReal (1 + C₀) *
          ENNReal.ofReal (∑ j ∈ range (J + 1), wR p a b j * density j v.toFun y) :=
          ENNReal.ofReal_mul (by linarith)
      _ ≤ ENNReal.ofReal (1 + C₀) * energy p a b v y := by gcongr; exact hpart (J + 1) y
  have hsob := le_avg_add_integral_abs_deriv hαβ hfd hf'c hx
  have hpartR : ∑ j ∈ range J, weight p a b j * ENNReal.ofReal (θ ^ (2 * j)) *
      ENNReal.ofReal (‖riccatiCoefficient v.toFun (j + 1) x‖ ^ 2) =
      ENNReal.ofReal (∑ j ∈ range J, wR p a b j * θ ^ (2 * j) *
        ‖riccatiCoefficient v.toFun (j + 1) x‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by
      have := wR_pos (p := p) (a := a) hb j
      have : 0 ≤ θ ^ (2 * j) := by positivity
      positivity)]
    refine sum_congr rfl fun j _ => ?_
    have := wR_pos (p := p) (a := a) hb j
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    rfl
  rw [hpartR]
  have hB0 : 0 ≤ ∫ y in Set.Icc α β, |f' y| :=
    setIntegral_nonneg measurableSet_Icc fun y _ => abs_nonneg _
  calc ENNReal.ofReal (∑ j ∈ range J, wR p a b j * θ ^ (2 * j) *
        ‖riccatiCoefficient v.toFun (j + 1) x‖ ^ 2)
      ≤ ENNReal.ofReal ((β - α)⁻¹ * (∫ y in Set.Icc α β, f y) + ∫ y in Set.Icc α β, |f' y|) :=
        ENNReal.ofReal_le_ofReal ((riccati_partial_le_SJ hb hu J x).trans hsob)
    _ = ENNReal.ofReal (β - α)⁻¹ * ENNReal.ofReal (∫ y in Set.Icc α β, f y) +
        ENNReal.ofReal (∫ y in Set.Icc α β, |f' y|) := by
        have hA0 : 0 ≤ ∫ y in Set.Icc α β, f y :=
          setIntegral_nonneg measurableSet_Icc fun y _ => hf0 y
        rw [ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hL.le) hA0) hB0,
          ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)]
    _ ≤ ENNReal.ofReal (β - α)⁻¹ * E + ENNReal.ofReal (1 + C₀) * E := by gcongr
    _ = (((β - α)⁻¹ + (1 + C₀)).toNNReal : ℝ≥0∞) * E := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by linarith)]
        rfl
    _ ≤ ((3 + C₀).toNNReal : ℝ≥0∞) * E := by
      have hi : (β - α)⁻¹ ≤ (2 : ℝ) := by
        rw [inv_eq_one_div]
        exact (div_le_iff₀ hL).mpr (by linarith only [hlen])
      have hreal : (β - α)⁻¹ + (1 + C₀) ≤ 3 + C₀ := by linarith only [hi]
      have hcoeff : (((β - α)⁻¹ + (1 + C₀)).toNNReal : ℝ≥0∞) ≤
          ((3 + C₀).toNNReal : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal hreal)
      exact mul_le_mul' hcoeff le_rfl

/-- Every interval of volume at least one admits a uniformly long bounded
subinterval around each of its points. This yields the same pointwise bound
on bounded, open and unbounded intervals. -/
theorem riccatiNormSq_le_energy_on_interval {p a b θ : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∀ (I : Set ℝ), Set.OrdConnected I → (1 : ℝ≥0∞) ≤ volume I →
      ∀ (v : SmoothLocal) (x : ℝ), x ∈ I →
      riccatiNormSq p a b θ v x ≤ C * ∫⁻ y in I, energy p a b v y := by
  obtain ⟨C, hC⟩ := riccatiNormSq_le_interval_energy_uniform (p := p) ha hb hθ0 hθ1
  refine ⟨C, fun I hI hvol v x hx => ?_⟩
  have hex : ∃ s ∈ I, ∃ t ∈ I, (1 / 2 : ℝ) < dist s t := by
    by_contra hn
    push Not at hn
    have hd : Metric.ediam I ≤ ENNReal.ofReal (1 / 2 : ℝ) :=
      Metric.ediam_le_iff.mpr fun s hs t ht => by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (hn s hs t ht)
    have hf := hvol.trans ((Real.volume_le_diam I).trans hd)
    norm_num at hf
  obtain ⟨s, hs, t, ht, hst⟩ := hex
  let α := min (min s t) x
  let β := max (max s t) x
  have hα : α ∈ I := min_rec (fun _ => min_rec (fun _ => hs) (fun _ => ht)) (fun _ => hx)
  have hβ : β ∈ I := max_rec (fun _ => max_rec (fun _ => hs) (fun _ => ht)) (fun _ => hx)
  have hsub : Set.Icc α β ⊆ I := hI.out hα hβ
  have hlen : (1 / 2 : ℝ) ≤ β - α := by
    have hdist : dist s t = max s t - min s t := by
      rw [Real.dist_eq, max_sub_min_eq_abs']
    have h1 : α ≤ min s t := min_le_left _ _
    have h2 : max s t ≤ β := le_max_left _ _
    linarith only [hst, hdist, h1, h2]
  exact (hC α β hlen v x ⟨min_le_right _ _, le_max_right _ _⟩).trans
    (mul_le_mul' le_rfl (lintegral_mono_set hsub))

/-- The integrated inverse estimate with a single constant for all bounded
intervals of length at least one half, before any conversion to real norms. -/
theorem riccati_inverse_bound_uniform {p a b : ℝ}
    (hp : 2 < p) (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ α β : ℝ, (1 / 2 : ℝ) ≤ β - α → ∀ v : SmoothLocal,
      (∫⁻ x in Set.Icc α β, energy p a b v x) ≠ ⊤ →
        factorialDerivativeNormSq p a b (Set.Icc α β) v ≤
          (C : ℝ≥0∞) * (∫⁻ x in Set.Icc α β, energy p a b v x) *
            inverseMajorant (p / 2 - 1)
              (C * NNReal.sqrt (∫⁻ x in Set.Icc α β, energy p a b v x).toNNReal) ^ 2 := by
  have hG : ∀ t : ℝ≥0, inverseMajorant (p / 2 - 1) t ≠ ⊤ :=
    fun t => inverseMajorant_ne_top (by linarith only [hp]) t
  -- a fixed admissible damping
  set θ₀ : ℝ := ((2 : ℝ) ^ (-(p / 2 - 1)) + 1) / 2 with hθ₀
  have h2lt := two_rpow_neg_lt_one hp
  have hθ₀a : (2 : ℝ) ^ (-(p / 2 - 1)) < θ₀ := by rw [hθ₀]; linarith
  have hθ₀b : θ₀ < 1 := by rw [hθ₀]; linarith
  have hθ₀0 : 0 < θ₀ := lt_trans (by positivity) hθ₀a
  obtain ⟨C₁, _, hpt⟩ := riccati_inverse_pointwise hp ha hb θ₀ hθ₀a hθ₀b
  obtain ⟨C₂, hC₂⟩ := riccatiNormSq_le_interval_energy_uniform (p := p) ha hb hθ₀0 hθ₀b
  set Cf : ℝ≥0 := 1 + C₁ * NNReal.sqrt C₂ with hCf
  refine ⟨Cf, by positivity, fun α β hlen v hE => ?_⟩
  set E := ∫⁻ x in Set.Icc α β, energy p a b v x with hE_def
  set Gv := inverseMajorant (p / 2 - 1) (Cf * NNReal.sqrt E.toNNReal) with hGv
  have hGv1 : 1 ≤ Gv := one_le_inverseMajorant _ _
  -- the pointwise squared estimate on the interval
  have hptI : ∀ x ∈ Set.Icc α β,
      (∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) ≤
        energy p a b v x * Gv ^ 2 := by
    intro x hx
    have hRe := riccatiNormSq_one_le_energy (p := p) (a := a) (b := b) v x
    by_cases hR : riccatiNorm p a b 1 v x < ⊤
    · have h := hpt v x hR
      -- the damped norm is controlled by the interval energy
      have hθsq := hC₂ α β hlen v x hx
      have hmono : C₁ * (riccatiNorm p a b θ₀ v x).toNNReal ≤ Cf * NNReal.sqrt E.toNNReal := by
        have hsqE : (riccatiNormSq p a b θ₀ v x).toNNReal ≤ C₂ * E.toNNReal := by
          have := ENNReal.toNNReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hE) hθsq
          rwa [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe] at this
        have hRθ : (riccatiNorm p a b θ₀ v x).toNNReal ≤ NNReal.sqrt C₂ * NNReal.sqrt E.toNNReal := by
          rw [riccatiNorm, ENNReal.toNNReal_rpow, ← NNReal.sqrt_mul, NNReal.sqrt_eq_rpow]
          exact NNReal.rpow_le_rpow hsqE (by norm_num)
        calc C₁ * (riccatiNorm p a b θ₀ v x).toNNReal
            ≤ C₁ * (NNReal.sqrt C₂ * NNReal.sqrt E.toNNReal) := by gcongr
          _ = (C₁ * NNReal.sqrt C₂) * NNReal.sqrt E.toNNReal := by ring
          _ ≤ Cf * NNReal.sqrt E.toNNReal := by gcongr; exact le_add_self
      have hGle := inverseMajorant_mono (p / 2 - 1) hmono
      calc (∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2))
          = ((∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2))
              ^ (1 / 2 : ℝ)) ^ 2 := (rpow_half_sq _).symm
        _ ≤ (riccatiNorm p a b 1 v x *
              inverseMajorant (p / 2 - 1) (C₁ * (riccatiNorm p a b θ₀ v x).toNNReal)) ^ 2 := by
            gcongr
        _ = riccatiNormSq p a b 1 v x *
              inverseMajorant (p / 2 - 1) (C₁ * (riccatiNorm p a b θ₀ v x).toNNReal) ^ 2 := by
            rw [mul_pow, riccatiNorm, rpow_half_sq]
        _ ≤ energy p a b v x * Gv ^ 2 := by gcongr
    · have hRtop : riccatiNormSq p a b 1 v x = ⊤ := by
        by_contra hne
        exact hR (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hne)
      have heTop : energy p a b v x = ⊤ := top_le_iff.mp (hRtop ▸ hRe)
      rw [heTop, ENNReal.top_mul (pow_ne_zero 2 (zero_lt_one.trans_le hGv1).ne')]
      exact le_top
  -- Tonelli and integration
  have hmeas : ∀ j : ℕ, AEMeasurable (fun x => weight p a b j *
      ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) (volume.restrict (Set.Icc α β)) :=
    fun j => (((continuous_iteratedDeriv_smoothLocal v j).norm.pow 2).measurable.ennreal_ofReal
      |>.const_mul _).aemeasurable
  have hGv2 : Gv ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (hG _)
  calc factorialDerivativeNormSq p a b (Set.Icc α β) v
      = ∫⁻ x in Set.Icc α β, ∑' j : ℕ, weight p a b j *
          ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2) := by
        rw [lintegral_tsum hmeas, factorialDerivativeNormSq]
        congr 1; funext j
        exact (lintegral_const_mul' (weight p a b j) _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x in Set.Icc α β, energy p a b v x * Gv ^ 2 :=
        setLIntegral_mono' measurableSet_Icc hptI
    _ = E * Gv ^ 2 := lintegral_mul_const' _ _ hGv2
    _ ≤ (Cf : ℝ≥0∞) * E * Gv ^ 2 := by
        gcongr
        calc E = 1 * E := (one_mul E).symm
          _ ≤ (Cf : ℝ≥0∞) * E := by
              gcongr
              exact_mod_cast le_self_add

/-- The same constant on the full source interval domain. The pointwise
bound on internal bounded intervals is integrated directly over `I`, which
is equivalent to passing through increasing internal interval exhaustions. -/
theorem riccati_inverse_bound_interval {p a b : ℝ}
    (hp : 2 < p) (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (I : Set ℝ), Set.OrdConnected I → (1 : ℝ≥0∞) ≤ volume I → ∀ v : SmoothLocal,
      (∫⁻ x in I, energy p a b v x) ≠ ⊤ →
        factorialDerivativeNormSq p a b I v ≤
          (C : ℝ≥0∞) * (∫⁻ x in I, energy p a b v x) *
            inverseMajorant (p / 2 - 1)
              (C * NNReal.sqrt (∫⁻ x in I, energy p a b v x).toNNReal) ^ 2 := by
  have hG : ∀ t : ℝ≥0, inverseMajorant (p / 2 - 1) t ≠ ⊤ :=
    fun t => inverseMajorant_ne_top (by linarith only [hp]) t
  -- a fixed admissible damping
  set θ₀ : ℝ := ((2 : ℝ) ^ (-(p / 2 - 1)) + 1) / 2 with hθ₀
  have h2lt := two_rpow_neg_lt_one hp
  have hθ₀a : (2 : ℝ) ^ (-(p / 2 - 1)) < θ₀ := by rw [hθ₀]; linarith
  have hθ₀b : θ₀ < 1 := by rw [hθ₀]; linarith
  have hθ₀0 : 0 < θ₀ := lt_trans (by positivity) hθ₀a
  obtain ⟨C₁, _, hpt⟩ := riccati_inverse_pointwise hp ha hb θ₀ hθ₀a hθ₀b
  obtain ⟨C₂, hC₂⟩ := riccatiNormSq_le_energy_on_interval (p := p) ha hb hθ₀0 hθ₀b
  set Cf : ℝ≥0 := 1 + C₁ * NNReal.sqrt C₂ with hCf
  refine ⟨Cf, by positivity, fun I hI hvol v hE => ?_⟩
  set E := ∫⁻ x in I, energy p a b v x with hE_def
  set Gv := inverseMajorant (p / 2 - 1) (Cf * NNReal.sqrt E.toNNReal) with hGv
  have hGv1 : 1 ≤ Gv := one_le_inverseMajorant _ _
  -- the pointwise squared estimate on the interval
  have hptI : ∀ x ∈ I,
      (∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) ≤
        energy p a b v x * Gv ^ 2 := by
    intro x hx
    have hRe := riccatiNormSq_one_le_energy (p := p) (a := a) (b := b) v x
    by_cases hR : riccatiNorm p a b 1 v x < ⊤
    · have h := hpt v x hR
      -- the damped norm is controlled by the interval energy
      have hθsq := hC₂ I hI hvol v x hx
      have hmono : C₁ * (riccatiNorm p a b θ₀ v x).toNNReal ≤ Cf * NNReal.sqrt E.toNNReal := by
        have hsqE : (riccatiNormSq p a b θ₀ v x).toNNReal ≤ C₂ * E.toNNReal := by
          have := ENNReal.toNNReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hE) hθsq
          rwa [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe] at this
        have hRθ : (riccatiNorm p a b θ₀ v x).toNNReal ≤ NNReal.sqrt C₂ * NNReal.sqrt E.toNNReal := by
          rw [riccatiNorm, ENNReal.toNNReal_rpow, ← NNReal.sqrt_mul, NNReal.sqrt_eq_rpow]
          exact NNReal.rpow_le_rpow hsqE (by norm_num)
        calc C₁ * (riccatiNorm p a b θ₀ v x).toNNReal
            ≤ C₁ * (NNReal.sqrt C₂ * NNReal.sqrt E.toNNReal) := by gcongr
          _ = (C₁ * NNReal.sqrt C₂) * NNReal.sqrt E.toNNReal := by ring
          _ ≤ Cf * NNReal.sqrt E.toNNReal := by gcongr; exact le_add_self
      have hGle := inverseMajorant_mono (p / 2 - 1) hmono
      calc (∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2))
          = ((∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2))
              ^ (1 / 2 : ℝ)) ^ 2 := (rpow_half_sq _).symm
        _ ≤ (riccatiNorm p a b 1 v x *
              inverseMajorant (p / 2 - 1) (C₁ * (riccatiNorm p a b θ₀ v x).toNNReal)) ^ 2 := by
            gcongr
        _ = riccatiNormSq p a b 1 v x *
              inverseMajorant (p / 2 - 1) (C₁ * (riccatiNorm p a b θ₀ v x).toNNReal) ^ 2 := by
            rw [mul_pow, riccatiNorm, rpow_half_sq]
        _ ≤ energy p a b v x * Gv ^ 2 := by gcongr
    · have hRtop : riccatiNormSq p a b 1 v x = ⊤ := by
        by_contra hne
        exact hR (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hne)
      have heTop : energy p a b v x = ⊤ := top_le_iff.mp (hRtop ▸ hRe)
      rw [heTop, ENNReal.top_mul (pow_ne_zero 2 (zero_lt_one.trans_le hGv1).ne')]
      exact le_top
  -- Tonelli and integration
  have hmeas : ∀ j : ℕ, AEMeasurable (fun x => weight p a b j *
      ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) (volume.restrict I) :=
    fun j => (((continuous_iteratedDeriv_smoothLocal v j).norm.pow 2).measurable.ennreal_ofReal
      |>.const_mul _).aemeasurable
  have hGv2 : Gv ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (hG _)
  calc factorialDerivativeNormSq p a b I v
      = ∫⁻ x in I, ∑' j : ℕ, weight p a b j *
          ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2) := by
        rw [lintegral_tsum hmeas, factorialDerivativeNormSq]
        congr 1; funext j
        exact (lintegral_const_mul' (weight p a b j) _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x in I, energy p a b v x * Gv ^ 2 :=
        setLIntegral_mono' hI.measurableSet hptI
    _ = E * Gv ^ 2 := lintegral_mul_const' _ _ hGv2
    _ ≤ (Cf : ℝ≥0∞) * E * Gv ^ 2 := by
        gcongr
        calc E = 1 * E := (one_mul E).symm
          _ ≤ (Cf : ℝ≥0∞) * E := by
              gcongr
              exact_mod_cast le_self_add

/-- At physical exponent four, the source inverse majorant is exactly
`G₁(t) = (1+t) exp(t)`. The real series is proved summable before conversion. -/
theorem inverseMajorant_one (t : ℝ≥0) :
    inverseMajorant 1 t = ENNReal.ofReal ((1 + (t : ℝ)) * Real.exp t) := by
  have hf : HasSum (fun n : ℕ => (t : ℝ)^n / (n.factorial : ℝ)) (Real.exp t) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (t : ℝ)
  let g : ℕ → ℝ := fun n => (n : ℝ) * (t : ℝ)^n / (n.factorial : ℝ)
  have hshift (n : ℕ) : g (n + 1) = (t : ℝ) * ((t : ℝ)^n / (n.factorial : ℝ)) := by
    dsimp only [g]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hgshift : HasSum (fun n => g (n+1)) ((t : ℝ) * Real.exp t) :=
    (hf.mul_left (t : ℝ)).congr_fun hshift
  have hg : HasSum g ((t : ℝ) * Real.exp t) := by
    simpa only [Finset.sum_range_one, g, Nat.cast_zero, zero_mul, zero_add, div_one,
      zero_div, add_zero] using (hasSum_nat_add_iff 1).mp hgshift
  have hs : HasSum (fun n : ℕ => ((n : ℝ)+1) * (t : ℝ)^n / (n.factorial : ℝ))
      ((1 + (t : ℝ)) * Real.exp t) := by
    convert hg.add hf using 1
    · funext n; dsimp only [g]; ring
    · ring
  unfold inverseMajorant
  simp only [Real.rpow_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq]

/-- Removing the bounded positive coefficients preserves the literal density. -/
theorem energy_le_positiveEnergy (c : ℕ → ℝ≥0) (a h : ℝ)
    (cmin : ℝ≥0) (hc : ∀ k, cmin ≤ c k) (v : SmoothLocal) (x : ℝ) :
    (cmin : ℝ≥0∞) * energy 4 a h v x ≤ positiveEnergy c a h v.toFun x := by
  unfold energy positiveEnergy
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  have hw : 0 ≤ h ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ a) := by
    exact div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg h) k) (by positivity)
  simp only [weight, Real.rpow_ofNat]
  rw [mul_div_assoc, ENNReal.ofReal_mul (mul_nonneg (c k).coe_nonneg hw),
    ENNReal.ofReal_mul (c k).coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_assoc]
  exact mul_le_mul' (by exact_mod_cast hc k) le_rfl

/-- Exact source spatial scaling, with the field amplitude scaled as well. -/
noncomputable def scaledField (h : ℝ) (v : SmoothLocal) : SmoothLocal :=
  SmoothField.ofContDiff (fun y => (h : ℂ) * v.toFun (h * y))
    (contDiff_const.mul ((contDiffOn_univ.mp (by simpa using v.contDiffOn)).comp
      (contDiff_const.mul contDiff_id)))

/-- Homogeneity follows from the actual graded recurrence. -/
theorem gradedComponent_scaled (h : ℝ) (u : ℝ → ℂ) (j m : ℕ) (x : ℝ) :
    gradedComponent j m (fun y => (h : ℂ) * u (h * y)) x =
      (h : ℂ) ^ (j + 1) * gradedComponent j m u (h * x) := by
  induction j generalizing m x with
  | zero =>
      by_cases hm : m = 1
      · subst m
        simp only [gradedComponent_zero_one, map_mul, Complex.conj_ofReal, Nat.zero_add, pow_one]
      · simp only [gradedComponent_zero_of_ne _ _ hm, mul_zero]
  | succ j ih =>
      by_cases hm : m = 0
      · subst m
        simp only [gradedComponent_grade_zero, mul_zero]
      · rw [gradedComponent_succ j m (by omega), gradedComponent_succ j m (by omega)]
        have hd : (fun y => gradedComponent j m (fun z => (h : ℂ) * u (h * z)) y) =
            fun y => (h : ℂ) ^ (j + 1) * gradedComponent j m u (h * y) := funext (ih m)
        rw [hd, deriv_const_mul_field, deriv_comp_mul_left]
        simp only [ih, map_mul, Complex.conj_ofReal, Complex.real_smul, pow_succ]
        ring

/-- Every summand of the specified positive density has the same homogeneity. -/
theorem density_scaled (h : ℝ) (hh : 0 ≤ h) (u : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    density j (fun y => (h : ℂ) * u (h * y)) x = h ^ (2 * (j + 1)) * density j u (h * x) := by
  unfold density
  simp only [gradedComponent_scaled, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hh, mul_pow, ← pow_mul]
  rw [Finset.mul_sum]
  simp only [Nat.mul_comm (j + 1) 2]

/-- Derivatives scale by the same degree as the graded vectors. -/
theorem iteratedDeriv_scaled (h : ℝ) (v : SmoothLocal) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (scaledField h v).toFun x =
      (h : ℂ) ^ (j + 1) * iteratedDeriv j v.toFun (h * x) := by
  change iteratedDeriv j (fun y => (h : ℂ) * v.toFun (h * y)) x = _
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_smul ((contDiffOn_univ.mp
      (by simpa using v.contDiffOn)).of_le (by exact_mod_cast le_top))]
  simp only [Complex.real_smul, Complex.ofReal_pow, pow_succ]
  ring

/-- Change of variables for nonnegative functions, without any finiteness
conversion. A measurable equivalence also covers nonclosed intervals. -/
theorem lintegral_preimage_mul (h : ℝ) (hh : 0 < h) (I : Set ℝ)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in (fun y => h * y) ⁻¹' I, f (h * y)) =
      ENNReal.ofReal h⁻¹ * ∫⁻ x in I, f x := by
  let e := (Homeomorph.mulLeft₀ h hh.ne').toMeasurableEquiv
  change (∫⁻ y in e ⁻¹' I, f (e y)) = _
  rw [← e.measurableEmbedding.lintegral_map f, ← e.restrict_map]
  change (∫⁻ x in I, f x ∂Measure.map (fun y => h * y) volume) = _
  rw [Real.map_volume_mul_left hh.ne', Measure.restrict_smul, lintegral_smul_measure]
  simp only [abs_of_pos (inv_pos.mpr hh), smul_eq_mul]

/-- Exact pointwise scaling of the literal completed hierarchy density. -/
theorem positiveEnergy_scaled (h : ℝ) (hh : 0 ≤ h) (c : ℕ → ℝ≥0)
    (a : ℝ) (v : SmoothLocal) (y : ℝ) :
    positiveEnergy c a 1 (scaledField h v).toFun y =
      ENNReal.ofReal (h ^ 2) * positiveEnergy c a h v.toFun (h * y) := by
  unfold positiveEnergy
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  change ENNReal.ofReal ((↑(c k) * 1 ^ (2 * k) /
      ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ a)) *
      density k (fun y => (h : ℂ) * v.toFun (h * y)) y) = _
  rw [density_scaled h hh]
  rw [← ENNReal.ofReal_mul (sq_nonneg h)]
  congr 1
  rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]
  simp only [one_pow, mul_one]
  ring

/-- Scaling of the extended integral is proved before any real conversion. -/
theorem integral_positiveEnergy_scaled (h : ℝ) (hh : 0 < h) (c : ℕ → ℝ≥0)
    (a : ℝ) (v : SmoothLocal) (I : Set ℝ) :
    (∫⁻ y in (fun y => h * y) ⁻¹' I, positiveEnergy c a 1 (scaledField h v).toFun y) =
      ENNReal.ofReal h * ∫⁻ x in I, positiveEnergy c a h v.toFun x := by
  simp_rw [positiveEnergy_scaled h hh.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_preimage_mul h hh,
    ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg h)]
  have heq : h ^ 2 * h⁻¹ = h := by field_simp
  rw [heq]

/-- The derivative norm obeys the identical integral scaling. -/
theorem factorialNormSq_scaled (h : ℝ) (hh : 0 < h) (a : ℝ) (v : SmoothLocal)
    (I : Set ℝ) :
    factorialNormSq a 1 ((fun y => h * y) ⁻¹' I) (scaledField h v) =
      ENNReal.ofReal h * factorialNormSq a h I v := by
  unfold factorialNormSq factorialDerivativeNormSq
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  have hn (y : ℝ) : ENNReal.ofReal (‖iteratedDeriv k (scaledField h v).toFun y‖ ^ 2) =
      ENNReal.ofReal (h ^ (2 * (k + 1))) *
        ENNReal.ofReal (‖iteratedDeriv k v.toFun (h * y)‖ ^ 2) := by
    rw [iteratedDeriv_scaled]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
      mul_pow, ← pow_mul, Nat.mul_comm (k + 1) 2]
    exact ENNReal.ofReal_mul (pow_nonneg hh.le _)
  simp_rw [hn]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_preimage_mul h hh I (fun x => ENNReal.ofReal (‖iteratedDeriv k v.toFun x‖ ^ 2))]
  unfold weight
  simp only [one_pow]
  rw [Real.rpow_ofNat]
  let d : ℝ := (k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ a
  have hd : 0 < d := by dsimp [d]; positivity
  have heq : (1 / d) * h ^ (2 * (k + 1)) * h⁻¹ = h * (h ^ (2 * k) / d) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    field_simp
  change ENNReal.ofReal (1 / d) * (ENNReal.ofReal (h ^ (2 * (k + 1))) *
    (ENNReal.ofReal h⁻¹ * _)) = ENNReal.ofReal h * (ENNReal.ofReal (h ^ (2 * k) / d) * _)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / d),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / d) * h ^ (2 * (k + 1))), heq,
    ENNReal.ofReal_mul hh.le, mul_assoc]

/-- Radius-one estimate, with bounded positive coefficients removed before
using the inverse theorem and with its exact exponential majorant evaluated. -/
theorem factorialNormSq_unit_bound (a : ℝ) (ha : 0 ≤ a)
    (cmin : ℝ≥0) (hcmin : 0 < cmin) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ℕ → ℝ≥0), (∀ k, cmin ≤ c k) →
      ∀ (I : Set ℝ), Set.OrdConnected I → (1 : ℝ≥0∞) ≤ volume I → ∀ v : SmoothLocal,
      let E := ∫⁻ x in I, positiveEnergy c a 1 v.toFun x
      E < ⊤ → factorialNormSq a 1 I v ≤
        ENNReal.ofReal (C * E.toReal * (1 + Real.sqrt E.toReal) ^ 2 *
          Real.exp (C * Real.sqrt E.toReal)) := by
  obtain ⟨C₀, hC₀, hInv⟩ := riccati_inverse_bound_interval (p := 4) (by norm_num) ha
    (by norm_num : (0 : ℝ) < 1)
  let D : ℝ≥0 := cmin⁻¹
  let K : ℝ := 1 + (C₀ : ℝ) + (D : ℝ) + (C₀ : ℝ) * Real.sqrt D
  have hD : (0 : ℝ) < D := by exact_mod_cast (inv_pos.mpr hcmin)
  have hC₀R : (0 : ℝ) < C₀ := by exact_mod_cast hC₀
  have hA0 : 0 ≤ (C₀ : ℝ) * Real.sqrt D := by positivity
  have hK1 : 1 ≤ K := by dsimp [K]; linarith only [hC₀R, hD, hA0]
  have hKA : (C₀ : ℝ) * Real.sqrt D ≤ K := by dsimp [K]; linarith only [hC₀R, hD]
  let C : ℝ := 1 + (C₀ : ℝ) * D * K ^ 2 + 2 * K
  have hC : 0 < C := by dsimp [C]; positivity
  have hP0 : 0 ≤ (C₀ : ℝ) * D * K ^ 2 := by positivity
  have hCP : (C₀ : ℝ) * D * K ^ 2 ≤ C := by dsimp [C]; linarith only [hK1]
  have hCE : 2 * K ≤ C := by dsimp [C]; linarith only [hP0]
  refine ⟨C, hC, fun c hc I hI hvol v hE => ?_⟩
  let E := ∫⁻ x in I, positiveEnergy c a 1 v.toFun x
  let E₀ := ∫⁻ x in I, energy 4 a 1 v x
  have hEcmp : E₀ ≤ (D : ℝ≥0∞) * E := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun x => ?_
    have hh := mul_le_mul' (le_rfl : (D : ℝ≥0∞) ≤ D)
      (energy_le_positiveEnergy c a 1 cmin hc v x)
    simpa only [← mul_assoc, ← ENNReal.coe_mul, D, inv_mul_cancel₀ hcmin.ne',
      ENNReal.coe_one, one_mul] using hh
  have hE₀ : E₀ < ⊤ := hEcmp.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hE)
  have hEr : E₀.toReal ≤ (D : ℝ) * E.toReal := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hE.ne) hEcmp
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using hh
  let q : ℝ := (C₀ : ℝ) * Real.sqrt E₀.toReal
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ K * Real.sqrt E.toReal := by
    calc q ≤ (C₀ : ℝ) * Real.sqrt ((D : ℝ) * E.toReal) := by
            dsimp only [q]; gcongr
      _ = ((C₀ : ℝ) * Real.sqrt D) * Real.sqrt E.toReal := by
            rw [Real.sqrt_mul hD.le]; ring
      _ ≤ K * Real.sqrt E.toReal := mul_le_mul_of_nonneg_right hKA (Real.sqrt_nonneg _)
  have hn := hInv I hI hvol v hE₀.ne
  rw [show (4 : ℝ) / 2 - 1 = 1 by norm_num, inverseMajorant_one] at hn
  have hqeq : ((C₀ * NNReal.sqrt E₀.toNNReal : ℝ≥0) : ℝ) = q := by
    simp only [NNReal.coe_mul, Real.coe_sqrt, ENNReal.coe_toNNReal_eq_toReal, q]
  change factorialNormSq a 1 I v ≤ (C₀ : ℝ≥0∞) * E₀ *
    ENNReal.ofReal ((1 + ((C₀ * NNReal.sqrt E₀.toNNReal : ℝ≥0) : ℝ)) *
      Real.exp ((C₀ * NNReal.sqrt E₀.toNNReal : ℝ≥0) : ℝ)) ^ 2 at hn
  rw [hqeq] at hn
  have hRfin : (C₀ : ℝ≥0∞) * E₀ * ENNReal.ofReal ((1 + q) * Real.exp q) ^ 2 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hE₀)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hNfin : factorialNormSq a 1 I v < ⊤ := hn.trans_lt hRfin
  have hnr := ENNReal.toReal_mono hRfin.ne hn
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 + q) * Real.exp q)] at hnr
  have hpol : (1 + q) ^ 2 ≤ K ^ 2 * (1 + Real.sqrt E.toReal) ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [hq, hK1]
  have hexp : (Real.exp q) ^ 2 ≤ Real.exp (C * Real.sqrt E.toReal) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hCE (Real.sqrt_nonneg E.toReal)
    norm_num only [Nat.cast_ofNat]
    linarith only [hq, hh]
  have hmain : (factorialNormSq a 1 I v).toReal ≤
      C * E.toReal * (1 + Real.sqrt E.toReal) ^ 2 * Real.exp (C * Real.sqrt E.toReal) := by
    calc (factorialNormSq a 1 I v).toReal
        ≤ (C₀ : ℝ) * E₀.toReal * ((1 + q) ^ 2 * (Real.exp q) ^ 2) := by
            simpa only [mul_pow] using hnr
      _ ≤ (C₀ : ℝ) * ((D : ℝ) * E.toReal) *
          ((K ^ 2 * (1 + Real.sqrt E.toReal) ^ 2) * Real.exp (C * Real.sqrt E.toReal)) := by
            gcongr
      _ = ((C₀ : ℝ) * D * K ^ 2) * E.toReal * (1 + Real.sqrt E.toReal) ^ 2 *
          Real.exp (C * Real.sqrt E.toReal) := by ring
      _ ≤ _ := by gcongr
  apply (ENNReal.toReal_le_toReal hNfin.ne ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact hmain

end LocalNorms

/-- HI-07: the factorial-four local norm at its exact source radius.
The constant is chosen before the coefficient sequence, radius, interval and
field. Extended energy is proved finite before any conversion to real values. -/
theorem scaled_factorialNorm_bound
    (aH : ℝ) (haH : 2 < aH) (cmin cmax : ℝ≥0)
    (hcmin : 0 < cmin) (hcmax : cmin ≤ cmax) :
    ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cmin ≤ c k ∧ c k ≤ cmax) →
      ∀ rH : ℝ, 0 < rH → rH ≤ 1 →
      ∀ I : Set ℝ, Set.OrdConnected I → (1 : ℝ≥0∞) ≤ volume I →
      ∀ u : SmoothLocal,
      let E := ∫⁻ x in I, positiveEnergy c aH rH u.toFun x
      E < ⊤ →
        factorialNormSq aH rH I u < ⊤ ∧
        factorialNormSq aH rH I u ≤
          ENNReal.ofReal (C * E.toReal * (1 + Real.sqrt (rH * E.toReal)) ^ 2 *
            Real.exp (C * Real.sqrt (rH * E.toReal))) := by
  obtain ⟨C, hC, hunit⟩ := LocalNorms.factorialNormSq_unit_bound aH
    (by linarith only [haH]) cmin hcmin
  refine ⟨C, hC, fun c hc r hr hr1 I hI hvol u hE => ?_⟩
  let E := ∫⁻ x in I, positiveEnergy c aH r u.toFun x
  let J := (fun y => r * y) ⁻¹' I
  have hJ : Set.OrdConnected J := hI.preimage_mono
    (fun x y hxy => mul_le_mul_of_nonneg_left hxy hr.le)
  have hJvol : (1 : ℝ≥0∞) ≤ volume J := by
    change (1 : ℝ≥0∞) ≤ volume ((fun y => r * y) ⁻¹' I)
    rw [Real.volume_preimage_mul_left hr.ne', abs_of_pos (inv_pos.mpr hr)]
    have hrinv : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r⁻¹ := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [inv_eq_one_div]
      exact (one_le_div hr).mpr hr1
    simpa only [one_mul] using mul_le_mul' hrinv hvol
  have hEJ : (∫⁻ y in J, positiveEnergy c aH 1 (LocalNorms.scaledField r u).toFun y) < ⊤ := by
    rw [LocalNorms.integral_positiveEnergy_scaled r hr]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE
  have hn := hunit c (fun k => (hc k).1) J hJ hJvol (LocalNorms.scaledField r u) hEJ
  rw [LocalNorms.integral_positiveEnergy_scaled r hr,
    LocalNorms.factorialNormSq_scaled r hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr.le] at hn
  have heq : C * (r * E.toReal) * (1 + Real.sqrt (r * E.toReal)) ^ 2 *
      Real.exp (C * Real.sqrt (r * E.toReal)) =
      r * (C * E.toReal * (1 + Real.sqrt (r * E.toReal)) ^ 2 *
        Real.exp (C * Real.sqrt (r * E.toReal))) := by ring
  change ENNReal.ofReal r * factorialNormSq aH r I u ≤
    ENNReal.ofReal (C * (r * E.toReal) * (1 + Real.sqrt (r * E.toReal)) ^ 2 *
      Real.exp (C * Real.sqrt (r * E.toReal))) at hn
  rw [heq, ENNReal.ofReal_mul hr.le] at hn
  have hfinal := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top).mp hn
  exact ⟨hfinal.trans_lt ENNReal.ofReal_lt_top, hfinal⟩

end NlsGge.InfiniteVolume.Hierarchy
