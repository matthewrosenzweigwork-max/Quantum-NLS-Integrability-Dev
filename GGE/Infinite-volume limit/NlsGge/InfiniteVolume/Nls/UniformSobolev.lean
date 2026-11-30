import NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse

set_option autoImplicit false

/-!
# Interval-length-uniform Sobolev bounds for NS-10 and NS-18


length at least one, the bound `‖f‖_∞ ≤ |J|^{-1}‖f‖_{L¹(J)} + ‖f'‖_{L¹(J)}` is applied on a closed
subinterval `J ⊆ I` of length `1/4` containing the point (one always exists, also for open,
half-open or unbounded `I`), so every constant is independent of the length of `I`.  Applied to the
partial sums `S_J` of the grade-cancellation functional (IN-POSITIVE-INVERSE, stage E) this gives
`sup_I R_θ² ≤ C E_I`; applied to a single `G_m` it gives the NS-18 bound.
-/

namespace NlsGge.InfiniteVolume.Nls

open scoped ENNReal NNReal
open Finset MeasureTheory NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume.PositiveEnergy
open NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse

noncomputable section

/-- An order-connected set of measure at least one contains a closed interval of length `1/4`
through each of its points. -/
theorem exists_Icc_quarter_subset {I : Set ℝ} (hI : I.OrdConnected) (hvol : 1 ≤ volume I)
    {x : ℝ} (hx : x ∈ I) : ∃ α : ℝ, Set.Icc α (α + 1 / 4) ⊆ I ∧ x ∈ Set.Icc α (α + 1 / 4) := by
  by_cases h1 : x - 1 / 4 ∈ I
  · refine ⟨x - 1 / 4, ?_, ?_⟩
    · have := hI.out h1 hx
      rwa [show x - 1 / 4 + 1 / 4 = x by ring]
    · constructor <;> linarith
  by_cases h2 : x + 1 / 4 ∈ I
  · exact ⟨x, hI.out hx h2, ⟨le_refl _, by linarith⟩⟩
  exfalso
  have hsub : I ⊆ Set.Ioo (x - 1 / 4) (x + 1 / 4) := by
    intro y hy
    constructor
    · by_contra hle
      push_neg at hle
      exact h1 (hI.out hy hx ⟨hle, by linarith⟩)
    · by_contra hle
      push_neg at hle
      exact h2 (hI.out hx hy ⟨by linarith, hle⟩)
  have h := hvol.trans (measure_mono hsub)
  rw [Real.volume_Ioo, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h
  linarith

/-- The length-uniform sup bound on an order-connected set of measure at least one, in
extended form. -/
theorem ofReal_le_of_ordConnected {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf' : Continuous f') (hf0 : ∀ y, 0 ≤ f y) {g h : ℝ → ℝ≥0∞}
    (hg : ∀ y, ENNReal.ofReal (f y) ≤ g y) (hh : ∀ y, ENNReal.ofReal |f' y| ≤ h y)
    {I : Set ℝ} (hI : I.OrdConnected) (hvol : 1 ≤ volume I) {x : ℝ} (hx : x ∈ I) :
    ENNReal.ofReal (f x) ≤ 4 * (∫⁻ y in I, g y) + ∫⁻ y in I, h y := by
  obtain ⟨α, hJ, hxJ⟩ := exists_Icc_quarter_subset hI hvol hx
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  have hsob := le_avg_add_integral_abs_deriv (show α < α + 1 / 4 by linarith) hf hf' hxJ
  have hlen : (α + 1 / 4 - α)⁻¹ = (4 : ℝ) := by norm_num
  rw [hlen] at hsob
  have hA0 : 0 ≤ ∫ y in Set.Icc α (α + 1 / 4), f y :=
    setIntegral_nonneg measurableSet_Icc fun y _ => hf0 y
  have hB0 : 0 ≤ ∫ y in Set.Icc α (α + 1 / 4), |f' y| :=
    setIntegral_nonneg measurableSet_Icc fun y _ => abs_nonneg _
  have hint1 : ENNReal.ofReal (∫ y in Set.Icc α (α + 1 / 4), f y) ≤ ∫⁻ y in I, g y := by
    rw [ofReal_integral_eq_lintegral_ofReal hfc.integrableOn_Icc
      (Filter.Eventually.of_forall hf0)]
    exact (lintegral_mono hg).trans (lintegral_mono_set hJ)
  have hint2 : ENNReal.ofReal (∫ y in Set.Icc α (α + 1 / 4), |f' y|) ≤ ∫⁻ y in I, h y := by
    rw [ofReal_integral_eq_lintegral_ofReal hf'.abs.integrableOn_Icc
      (Filter.Eventually.of_forall fun y => abs_nonneg _)]
    exact (lintegral_mono hh).trans (lintegral_mono_set hJ)
  calc ENNReal.ofReal (f x)
      ≤ ENNReal.ofReal (4 * (∫ y in Set.Icc α (α + 1 / 4), f y) +
          ∫ y in Set.Icc α (α + 1 / 4), |f' y|) := ENNReal.ofReal_le_ofReal hsob
    _ = 4 * ENNReal.ofReal (∫ y in Set.Icc α (α + 1 / 4), f y) +
          ENNReal.ofReal (∫ y in Set.Icc α (α + 1 / 4), |f' y|) := by
        rw [ENNReal.ofReal_add (by positivity) hB0, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
    _ ≤ 4 * (∫⁻ y in I, g y) + ∫⁻ y in I, h y := by gcongr

/-- Finite weighted partial sums of the densities are below the extended energy. -/
theorem ofReal_sum_wR_density_le {p a b : ℝ} (hb : 0 < b) (v : SmoothLocal) (J : ℕ) (y : ℝ) :
    ENNReal.ofReal (∑ j ∈ range J, wR p a b j * density j v.toFun y) ≤ energy p a b v y := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (wR_pos hb j).le
    (density_nonneg j _ y))]
  refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (range J))
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (wR_pos hb j).le]
  rfl

/-- One density is controlled by the energy: `ρ_{2j} ≤ w_j^{-1} e`. -/
theorem ofReal_density_le_energy {p a b : ℝ} (hb : 0 < b) (j : ℕ) (v : SmoothLocal) (y : ℝ) :
    ENNReal.ofReal (density j v.toFun y) ≤
      ENNReal.ofReal (1 / wR p a b j) * energy p a b v y := by
  have hw := wR_pos (p := p) (a := a) hb j
  have hle : weight p a b j * ENNReal.ofReal (density j v.toFun y) ≤ energy p a b v y :=
    ENNReal.le_tsum (f := fun j => weight p a b j *
      ENNReal.ofReal (density j v.toFun y)) j
  calc ENNReal.ofReal (density j v.toFun y)
      = ENNReal.ofReal (1 / wR p a b j) *
          (weight p a b j * ENNReal.ofReal (density j v.toFun y)) := by
        rw [weight_eq_ofReal, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          one_div_mul_cancel hw.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (1 / wR p a b j) * energy p a b v y := by gcongr

/-- **Length-uniform interval estimate** (`proof:NS-10`): `sup_I R_θ² ≤ C E_I` with `C`
depending only on `p, a, b, θ`, for every order-connected `I` of measure at least one. -/
theorem riccatiNormSq_le_uniform {p a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∀ I : Set ℝ, I.OrdConnected → 1 ≤ volume I → ∀ (v : SmoothLocal) (x : ℝ),
      x ∈ I → riccatiNormSq p a b θ v x ≤ C * ∫⁻ y in I, energy p a b v y := by
  obtain ⟨C₀, hC₀, hshift⟩ := shift_weight_bound (p := p) hb ha hθ0 hθ1
  refine ⟨(4 + (1 + C₀)).toNNReal, fun I hI hvol v x hx => ?_⟩
  have hu := contDiff_smoothLocal v
  set E := ∫⁻ y in I, energy p a b v y
  refine ENNReal.tsum_le_of_sum_range_le fun J => ?_
  have hbound := ofReal_le_of_ordConnected (f := SJ p a b θ v.toFun J)
    (f' := SJ' p a b θ v.toFun J) (fun y => hasDerivAt_SJ hu J y) (continuous_SJ' hu J)
    (fun y => SJ_nonneg hb _ J y) (g := fun y => energy p a b v y)
    (h := fun y => ENNReal.ofReal (1 + C₀) * energy p a b v y)
    (fun y => (ENNReal.ofReal_le_ofReal (SJ_le hb hθ0.le hθ1.le _ J y)).trans
      (ofReal_sum_wR_density_le hb v J y))
    (fun y => by
      calc ENNReal.ofReal |SJ' p a b θ v.toFun J y|
          ≤ ENNReal.ofReal ((1 + C₀) * ∑ j ∈ range (J + 1), wR p a b j * density j v.toFun y) :=
            ENNReal.ofReal_le_ofReal (abs_SJ'_le hb hθ0.le hθ1.le hC₀ hshift _ J y)
        _ = ENNReal.ofReal (1 + C₀) *
            ENNReal.ofReal (∑ j ∈ range (J + 1), wR p a b j * density j v.toFun y) :=
            ENNReal.ofReal_mul (by linarith)
        _ ≤ ENNReal.ofReal (1 + C₀) * energy p a b v y := by
            gcongr; exact ofReal_sum_wR_density_le hb v (J + 1) y)
    hI hvol hx
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hbound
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
  calc ENNReal.ofReal (∑ j ∈ range J, wR p a b j * θ ^ (2 * j) *
        ‖riccatiCoefficient v.toFun (j + 1) x‖ ^ 2)
      ≤ ENNReal.ofReal (SJ p a b θ v.toFun J x) :=
        ENNReal.ofReal_le_ofReal (riccati_partial_le_SJ hb hu J x)
    _ ≤ 4 * E + ENNReal.ofReal (1 + C₀) * E := hbound
    _ = ((4 + (1 + C₀)).toNNReal : ℝ≥0∞) * E := by
        rw [← ENNReal.ofReal_ofNat 4, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by linarith)]
        rfl

end

end NlsGge.InfiniteVolume.Nls
