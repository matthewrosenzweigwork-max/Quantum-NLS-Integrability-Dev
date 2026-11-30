import NlsGge.InfiniteVolume.Nls.Uniqueness.Dilation
import NlsGge.InfiniteVolume.Nls.LocalNorms
import NlsGge.InfiniteVolume.Nls.Difference.EnergyWindow

set_option autoImplicit false

/-!
# NS-01, transport of the averaged-energy class under the dilation

Source: `proof:NS-01`, second paragraph.  Changing variables `s = b²t`, `x = by`:
`∫_J ∫_{-R}^{R} e_{p,a,1}(ũ) = b^{-1} ∫_{b²J} ∫_{-bR}^{bR} e_{p,a,b}(u)` (`scaled_window`), so local
integrability is preserved and the averaged upper bound holds with the time density
`t ↦ b² g(b²t)` (`class_dilate`).
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NlsGge.InfiniteVolume.Nls.Uniqueness

/-- One-dimensional change of variables on an interval, for `c > 0`. -/
theorem lintegral_Icc_comp_mul {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (α β : ℝ) :
    ∫⁻ y in Icc α β, f (c * y) = ENNReal.ofReal c⁻¹ * ∫⁻ x in Icc (c * α) (c * β), f x := by
  have h := setLIntegral_map (μ := volume) (measurableSet_Icc (a := c * α) (b := c * β)) hf
    (measurable_const_mul c)
  rw [Real.map_volume_mul_left hc.ne', preimage_const_mul_Icc₀ _ _ hc, Measure.restrict_smul,
    lintegral_smul_measure, abs_of_pos (inv_pos.mpr hc), mul_div_cancel_left₀ _ hc.ne',
    mul_div_cancel_left₀ _ hc.ne'] at h
  rw [← h, smul_eq_mul]

/-- The space-time change of variables `s = b²t`, `x = by`. -/
theorem scaled_window {D : ℝ × ℝ → ℝ≥0∞} (hD : Measurable D) {b : ℝ} (hb : 0 < b)
    (τ₀ τ₁ α β : ℝ) :
    ∫⁻ t in Icc τ₀ τ₁, ∫⁻ y in Icc α β, ENNReal.ofReal (b ^ 2) * D (b ^ 2 * t, b * y) =
      ENNReal.ofReal b⁻¹ *
        ∫⁻ s in Icc (b ^ 2 * τ₀) (b ^ 2 * τ₁), ∫⁻ x in Icc (b * α) (b * β), D (s, x) := by
  have hb2 : 0 < b ^ 2 := by positivity
  have hin : ∀ t : ℝ, ∫⁻ y in Icc α β, ENNReal.ofReal (b ^ 2) * D (b ^ 2 * t, b * y) =
      ENNReal.ofReal (b ^ 2) * ENNReal.ofReal b⁻¹ *
        ∫⁻ x in Icc (b * α) (b * β), D (b ^ 2 * t, x) := fun t => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Icc_comp_mul hb (f := fun x => D (b ^ 2 * t, x))
        (hD.comp measurable_prodMk_left) α β, mul_assoc]
  simp only [hin]
  have hK : Measurable fun s : ℝ => ∫⁻ x in Icc (b * α) (b * β), D (s, x) :=
    hD.lintegral_prod_right'
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    lintegral_Icc_comp_mul hb2 hK τ₀ τ₁, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- The averaged-energy class is transported by the dilation `ũ(t,y) = b u(b²t,by)`, with
time density `t ↦ b² g(b²t)`. -/
theorem class_dilate {p a b : ℝ} (hb : 0 < b) {u : SmoothNlsPath}
    (hu : InAveragedEnergyClass p a b u) : InAveragedEnergyClass p a 1 (dilate b u) := by
  obtain ⟨hs, hE, g, hg⟩ := hu
  have hDm : Measurable fun z : ℝ × ℝ => PositiveEnergy.energy p a b (evaluate z.1 u) z.2 :=
    measurable_energy_path p a b u
  have hb2 : 0 < b ^ 2 := by positivity
  have hwin : ∀ (τ₀ τ₁ α β : ℝ),
      ∫⁻ t in Icc τ₀ τ₁, ∫⁻ y in Icc α β,
          PositiveEnergy.energy p a 1 (evaluate t (dilate b u)) y =
        ENNReal.ofReal b⁻¹ * ∫⁻ s in Icc (b ^ 2 * τ₀) (b ^ 2 * τ₁),
          ∫⁻ x in Icc (b * α) (b * β), PositiveEnergy.energy p a b (evaluate s u) x :=
    fun τ₀ τ₁ α β => by
      simp only [energy_dilate p a b u]
      exact scaled_window hDm hb τ₀ τ₁ α β
  have hii : ∀ c d : ℝ, IntervalIntegrable g volume c d := fun c d =>
    intervalIntegrable_iff.mpr ((hg.2.1.integrableOn_isCompact isCompact_uIcc).mono_set
      Set.uIoc_subset_uIcc)
  refine ⟨isSolution_dilate hs, ⟨(measurable_energy_path p a 1 (dilate b u)).aemeasurable,
    fun R hR => ?_⟩, fun t => b ^ 2 * g (b ^ 2 * t), fun t => mul_nonneg hb2.le (hg.1 _), ?_,
    fun τ₀ τ₁ hτ => ?_⟩
  · -- local integrability
    rw [← Set.Icc_prod_Icc, ← lintegral_window_eq
      (measurable_energy_path p a 1 (dilate b u)).aemeasurable]
    simp only
    rw [hwin]
    have h := lintegral_window_lt_top hE (b * -R) (b * R) (b ^ 2 * R)
    rw [← mul_neg] at h
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h
  · -- local integrability of the transported time density
    rw [locallyIntegrable_iff]
    intro k hk
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hk.isBounded
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hM
    have h1 := (hii (b ^ 2 * -|M|) (b ^ 2 * |M|)).comp_mul_left (c := b ^ 2)
    rw [mul_div_cancel_left₀ _ hb2.ne', mul_div_cancel_left₀ _ hb2.ne'] at h1
    have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by linarith [abs_nonneg M])).mp (h1.const_mul (b ^ 2))
    exact h2.mono_set (hM.trans (Icc_subset_Icc (by linarith [le_abs_self M])
      (le_abs_self M)))
  · -- the averaged upper bound
    have hτ' : b ^ 2 * τ₀ < b ^ 2 * τ₁ := mul_lt_mul_of_pos_left hτ hb2
    have hlim := hg.2.2 (b ^ 2 * τ₀) (b ^ 2 * τ₁) hτ'
    set F : ℝ → ℝ≥0∞ := fun R => (ENNReal.ofReal (2 * R))⁻¹ *
      ∫⁻ t in Icc (b ^ 2 * τ₀) (b ^ 2 * τ₁), ∫⁻ x in Icc (-R) R,
        PositiveEnergy.energy p a b (evaluate (t, x).1 u) (t, x).2 with hF
    have hkey : ∀ᶠ R : ℝ in atTop, (ENNReal.ofReal (2 * R))⁻¹ *
        ∫⁻ t in Icc τ₀ τ₁, ∫⁻ y in Icc (-R) R,
          PositiveEnergy.energy p a 1 (evaluate (t, y).1 (dilate b u)) (t, y).2 =
        (F ∘ fun R => b * R) R := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      simp only [hF, Function.comp]
      rw [hwin, ← mul_neg]
      have e1 : ENNReal.ofReal (2 * (b * R)) = ENNReal.ofReal (2 * R) * ENNReal.ofReal b := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
      rw [e1, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
        ENNReal.ofReal_inv_of_pos hb, mul_assoc]
    have hg' : ∫ t in Icc τ₀ τ₁, b ^ 2 * g (b ^ 2 * t) =
        ∫ s in Icc (b ^ 2 * τ₀) (b ^ 2 * τ₁), g s := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ.le,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ'.le,
        intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left]
    rw [limsup_congr hkey, limsup_comp, hg']
    refine le_trans (limsup_le_limsup_of_le ?_) hlim
    exact Tendsto.const_mul_atTop hb tendsto_id

end NlsGge.InfiniteVolume.Nls.Uniqueness
