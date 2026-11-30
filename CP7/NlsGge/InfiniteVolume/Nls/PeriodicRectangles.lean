import NlsGge.InfiniteVolume.Nls.BorelClassJets
import NlsGge.InfiniteVolume.Nls.PeriodicTightness
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Prod

/-!
Finite positive-charge rectangle functionals for NS-14. These are literal
finite sums at the original radius. No canonical charge-mean estimate or
periodic invariance is assumed to have been realized by this file.
-/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Hierarchy.Positive

namespace NlsGge.InfiniteVolume.Nls

/-- Integration on a fixed compact spatial set preserves joint continuity,
including when the parameter space is not locally compact. -/
theorem continuous_setIntegral_of_joint_continuous
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    [SecondCountableTopology Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f))
    {K : Set Y} (hK : IsCompact K) :
    Continuous (fun x => ∫ y in K, f x y ∂μ) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : X → C(K, ℝ) := fun x =>
    ⟨fun y => f x y, hf.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  apply continuous_iff_continuousAt.mpr
  intro x
  have hb : ∀ᶠ x' in 𝓝 x, ‖g x'‖ < ‖g x‖ + 1 :=
    (continuous_norm.comp hg).continuousAt
      (gt_mem_nhds (show ‖g x‖ < ‖g x‖ + 1 from lt_add_one _))
  apply continuousAt_of_dominated (bound := fun _ => ‖g x‖ + 1)
  · exact Eventually.of_forall fun x' =>
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hb] with x' hx'
    apply (ae_restrict_iff' hK.measurableSet).mpr
    exact Eventually.of_forall fun y hy =>
      ((g x').norm_coe_le_norm ⟨y, hy⟩).trans hx'.le
  · exact integrableOn_const hK.measure_ne_top
  · exact Eventually.of_forall fun y =>
      (hf.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- The literal finite nonnegative density, including grade zero. -/
def finiteChargeDensity (p a b : ℝ) (M : ℕ) (u : SmoothNlsPath) (z : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.range (M + 1),
    (b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a)) *
      density j (slice u z.1) z.2

theorem finiteChargeDensity_nonneg (p a b : ℝ) (M : ℕ)
    (u : SmoothNlsPath) (z : ℝ × ℝ) : 0 ≤ finiteChargeDensity p a b M u z := by
  apply Finset.sum_nonneg
  intro j _
  have hc : 0 ≤ b ^ (2 * j) := by rw [pow_mul]; positivity
  exact mul_nonneg (div_nonneg hc (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _))) (density_nonneg _ _ _)

theorem continuous_finiteChargeDensity (p a b : ℝ) (M : ℕ) :
    Continuous (fun q : SmoothNlsPath × (ℝ × ℝ) =>
      finiteChargeDensity p a b M q.1 q.2) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_density j)

/-- The source's finite-charge real rectangle functional. Integrability is
proved below before identifying this integral with a nonnegative integral. -/
def finiteChargeRectangle (p a b : ℝ) (M : ℕ)
    (τ₀ τ₁ x₀ x₁ : ℝ) (u : SmoothNlsPath) : ℝ :=
  ∫ t in Set.Icc τ₀ τ₁, ∫ x in Set.Icc x₀ x₁,
    finiteChargeDensity p a b M u (t, x)

theorem continuous_finiteChargeRectangle (p a b : ℝ) (M : ℕ)
    (τ₀ τ₁ x₀ x₁ : ℝ) :
    Continuous (finiteChargeRectangle p a b M τ₀ τ₁ x₀ x₁) := by
  let : PolishSpace SmoothNlsPath := SmoothNlsPath.polishSpace_smoothNlsPath
  have h₁ : Continuous (fun q : (SmoothNlsPath × ℝ) × ℝ =>
      finiteChargeDensity p a b M q.1.1 (q.1.2, q.2)) :=
    (continuous_finiteChargeDensity p a b M).comp
      (f := fun q : (SmoothNlsPath × ℝ) × ℝ => (q.1.1, (q.1.2, q.2)))
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have h₂ : Continuous (fun q : SmoothNlsPath × ℝ => ∫ x in Set.Icc x₀ x₁,
      finiteChargeDensity p a b M q.1 (q.2, x)) :=
    continuous_setIntegral_of_joint_continuous (X := SmoothNlsPath × ℝ) (Y := ℝ)
      (μ := volume) (f := fun q x => finiteChargeDensity p a b M q.1 (q.2, x))
      h₁ isCompact_Icc
  exact continuous_setIntegral_of_joint_continuous (X := SmoothNlsPath) (Y := ℝ)
    (μ := volume) (f := fun u t => ∫ x in Set.Icc x₀ x₁,
      finiteChargeDensity p a b M u (t, x)) h₂ isCompact_Icc

theorem finiteChargeRectangle_nonneg (p a b : ℝ) (M : ℕ)
    (τ₀ τ₁ x₀ x₁ : ℝ) (u : SmoothNlsPath) :
    0 ≤ finiteChargeRectangle p a b M τ₀ τ₁ x₀ x₁ u :=
  integral_nonneg fun t => integral_nonneg fun x => finiteChargeDensity_nonneg p a b M u (t, x)

/-- Both integrability obligations are discharged using the actual joint
continuous finite differential polynomial and compact intervals. -/
theorem finiteChargeRectangle_ofReal (p a b : ℝ) (M : ℕ)
    (τ₀ τ₁ x₀ x₁ : ℝ) (u : SmoothNlsPath) :
    ENNReal.ofReal (finiteChargeRectangle p a b M τ₀ τ₁ x₀ x₁ u) =
      ∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc x₀ x₁,
        ENNReal.ofReal (finiteChargeDensity p a b M u (t, x)) := by
  have hc : Continuous (fun z : ℝ × ℝ => finiteChargeDensity p a b M u z) :=
    (continuous_finiteChargeDensity p a b M).comp
      (f := fun z : ℝ × ℝ => (u, z)) (continuous_const.prodMk continuous_id)
  have hi (t : ℝ) : IntegrableOn (fun x => finiteChargeDensity p a b M u (t, x))
      (Set.Icc x₀ x₁) :=
    (hc.comp (f := fun x : ℝ => (t, x))
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have ho : Continuous (fun t => ∫ x in Set.Icc x₀ x₁,
      finiteChargeDensity p a b M u (t, x)) :=
    continuous_setIntegral_of_joint_continuous (X := ℝ) (Y := ℝ) (μ := volume)
      (f := fun t x => finiteChargeDensity p a b M u (t, x)) hc isCompact_Icc
  rw [finiteChargeRectangle, ofReal_integral_eq_lintegral_ofReal
    (ho.continuousOn.integrableOn_compact isCompact_Icc)
    (Eventually.of_forall fun t => integral_nonneg fun x =>
      finiteChargeDensity_nonneg p a b M u (t, x))]
  congr 1
  funext t
  exact ofReal_integral_eq_lintegral_ofReal (hi t)
    (Eventually.of_forall fun x => finiteChargeDensity_nonneg p a b M u (t, x))

/-- Concrete finite-charge weak-limit passage. The bound on the approximating
laws is an explicit local premise; this is not the canonical NS-14 theorem. -/
theorem finiteChargeRectangle_le_of_tendsto
    (p a b : ℝ) (M : ℕ) (τ₀ τ₁ x₀ x₁ : ℝ)
    (Pn : ℕ → ProbabilityMeasure SmoothNlsPath) (P : ProbabilityMeasure SmoothNlsPath)
    (hweak : Tendsto Pn atTop (𝓝 P)) (B : ℝ≥0∞)
    (hB : ∀ n, (∫⁻ u, ENNReal.ofReal
      (finiteChargeRectangle p a b M τ₀ τ₁ x₀ x₁ u) ∂(Pn n : Measure SmoothNlsPath)) ≤ B) :
    (∫⁻ u, ENNReal.ofReal (finiteChargeRectangle p a b M τ₀ τ₁ x₀ x₁ u)
      ∂(P : Measure SmoothNlsPath)) ≤ B := by
  let : PolishSpace SmoothNlsPath := SmoothNlsPath.polishSpace_smoothNlsPath
  apply (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (continuous_finiteChargeRectangle p a b M τ₀ τ₁ x₀ x₁)
    (finiteChargeRectangle_nonneg p a b M τ₀ τ₁ x₀ x₁)
    (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hG)).trans
  exact liminf_le_of_frequently_le' (Eventually.of_forall hB).frequently

/-- The nonnegative finite density has exactly the admitted energy weights. -/
theorem finiteChargeDensity_ofReal (p a b : ℝ) (M : ℕ)
    (u : SmoothNlsPath) (z : ℝ × ℝ) :
    ENNReal.ofReal (finiteChargeDensity p a b M u z) =
      ∑ j ∈ Finset.range (M + 1), PositiveEnergy.weight p a b j *
        ENNReal.ofReal (density j (slice u z.1) z.2) := by
  have hc (j : ℕ) :
      0 ≤ b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a) := by
    apply div_nonneg
    · rw [pow_mul]; positivity
    · positivity
  rw [finiteChargeDensity, ENNReal.ofReal_sum_of_nonneg
    (fun j _ => mul_nonneg (hc j) (density_nonneg _ _ _))]
  exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (hc j)

theorem monotone_ofReal_finiteChargeDensity (p a b : ℝ)
    (u : SmoothNlsPath) (z : ℝ × ℝ) :
    Monotone (fun M => ENNReal.ofReal (finiteChargeDensity p a b M u z)) := by
  intro M N hMN
  simp only [finiteChargeDensity_ofReal]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hMN 1))

/-- Full energy is the monotone supremum of the literal finite densities. -/
theorem energy_eq_iSup_finiteChargeDensity (p a b : ℝ)
    (u : SmoothNlsPath) (t x : ℝ) :
    PositiveEnergy.energy p a b (evaluate t u) x =
      ⨆ M : ℕ, ENNReal.ofReal (finiteChargeDensity p a b M u (t, x)) := by
  simp only [finiteChargeDensity_ofReal]
  apply ENNReal.tsum_eq_iSup_sum' (fun M => Finset.range (M + 1))
  intro s
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range s
  exact ⟨n, hn.trans (Finset.range_mono (Nat.le_succ n))⟩

/-- Monotone exhaustion inside both rectangle integrals; no Borel support
class is passed through weak convergence. -/
theorem energy_rectangle_eq_iSup_finiteChargeRectangle (p a b : ℝ)
    (τ₀ τ₁ x₀ x₁ : ℝ) (u : SmoothNlsPath) :
    (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc x₀ x₁,
      PositiveEnergy.energy p a b (evaluate t u) x) =
      ⨆ M : ℕ, ENNReal.ofReal (finiteChargeRectangle p a b M τ₀ τ₁ x₀ x₁ u) := by
  let F : ℕ → ℝ → ℝ → ℝ≥0∞ := fun M t x =>
    ENNReal.ofReal (finiteChargeDensity p a b M u (t, x))
  have hr (M : ℕ) : Continuous (fun z : ℝ × ℝ => finiteChargeDensity p a b M u z) :=
    (continuous_finiteChargeDensity p a b M).comp
      (f := fun z : ℝ × ℝ => (u, z))
      (continuous_const.prodMk continuous_id)
  have hc (M : ℕ) : Measurable (Function.uncurry (F M)) :=
    (hr M).measurable.ennreal_ofReal
  have hm (t : ℝ) : Monotone (fun M => F M t) := by
    intro M N hMN x
    exact monotone_ofReal_finiteChargeDensity p a b u (t, x) hMN
  have hi (t : ℝ) : (∫⁻ x in Set.Icc x₀ x₁, ⨆ M, F M t x) =
      ⨆ M, ∫⁻ x in Set.Icc x₀ x₁, F M t x :=
    lintegral_iSup (μ := volume.restrict (Set.Icc x₀ x₁)) (f := fun M x => F M t x)
      (fun M => (hc M).comp (f := fun x : ℝ => (t, x))
        (measurable_const.prodMk measurable_id)) (hm t)
  have ht (M : ℕ) : Measurable (fun t => ∫⁻ x in Set.Icc x₀ x₁, F M t x) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Icc x₀ x₁))
      (f := Function.uncurry (F M)) (hc M)
  have hmt : Monotone (fun M t => ∫⁻ x in Set.Icc x₀ x₁, F M t x) := by
    intro M N hMN t
    exact lintegral_mono (μ := volume.restrict (Set.Icc x₀ x₁))
      (f := F M t) (g := F N t) (hm t hMN)
  calc
    _ = ∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc x₀ x₁, ⨆ M, F M t x := by
      apply lintegral_congr
      intro t
      apply lintegral_congr
      intro x
      exact energy_eq_iSup_finiteChargeDensity p a b u t x
    _ = ∫⁻ t in Set.Icc τ₀ τ₁, ⨆ M, ∫⁻ x in Set.Icc x₀ x₁, F M t x :=
      lintegral_congr hi
    _ = ⨆ M, ∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc x₀ x₁, F M t x :=
      lintegral_iSup ht hmt
    _ = _ := by
      congr 1
      funext M
      exact (finiteChargeRectangle_ofReal p a b M τ₀ τ₁ x₀ x₁ u).symm

/-- Monotone exhaustion also in probability, for an arbitrary path measure. -/
theorem expected_energy_rectangle_eq_iSup (p a b : ℝ)
    (τ₀ τ₁ x₀ x₁ : ℝ) (P : Measure SmoothNlsPath) :
    (∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc x₀ x₁,
      PositiveEnergy.energy p a b (evaluate t u) x) ∂P) =
      ⨆ M : ℕ, ∫⁻ u, ENNReal.ofReal
        (finiteChargeRectangle p a b M τ₀ τ₁ x₀ x₁ u) ∂P := by
  simp_rw [energy_rectangle_eq_iSup_finiteChargeRectangle]
  apply lintegral_iSup
  · intro M
    exact (continuous_finiteChargeRectangle p a b M τ₀ τ₁ x₀ x₁).measurable.ennreal_ofReal
  · intro M N hMN u
    change ENNReal.ofReal (finiteChargeRectangle p a b M τ₀ τ₁ x₀ x₁ u) ≤
      ENNReal.ofReal (finiteChargeRectangle p a b N τ₀ τ₁ x₀ x₁ u)
    rw [finiteChargeRectangle_ofReal, finiteChargeRectangle_ofReal]
    exact lintegral_mono fun t => lintegral_mono fun x =>
      monotone_ofReal_finiteChargeDensity p a b u (t, x) hMN

/-- The entire limiting-rectangle argument once the source's canonical
finite-charge estimates have actually been established. The finite-bound
premise is explicit; this supporting theorem does not claim to supply it
from ST02 or the periodic-flow Prop. -/
theorem cluster_energy_rectangle_le_of_finite_charge_bounds
    (p a b C : ℝ) (ha : p / 2 < a) (τ₀ τ₁ x₀ x₁ : ℝ)
    (Pn : ℕ → ProbabilityMeasure SmoothNlsPath) (P : ProbabilityMeasure SmoothNlsPath)
    (hweak : Tendsto Pn atTop (𝓝 P))
    (hfinite : ∀ M n : ℕ,
      (∫⁻ u, ENNReal.ofReal (finiteChargeRectangle p a b M τ₀ τ₁ x₀ x₁ u)
        ∂(Pn n : Measure SmoothNlsPath)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (τ₁ - τ₀) * ENNReal.ofReal (x₁ - x₀) *
        ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a))) :
    let bound := ENNReal.ofReal C * ENNReal.ofReal (τ₁ - τ₀) * ENNReal.ofReal (x₁ - x₀) *
      ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a))
    (∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc x₀ x₁,
      PositiveEnergy.energy p a b (evaluate t u) x) ∂(P : Measure SmoothNlsPath)) ≤ bound ∧
      bound < ⊤ := by
  let A : ℝ≥0∞ := ENNReal.ofReal C * ENNReal.ofReal (τ₁ - τ₀) * ENNReal.ofReal (x₁ - x₀)
  let S : ℝ≥0∞ := ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a))
  change _ ≤ A * S ∧ A * S < ⊤
  constructor
  · rw [expected_energy_rectangle_eq_iSup]
    apply iSup_le
    intro M
    exact (finiteChargeRectangle_le_of_tendsto p a b M τ₀ τ₁ x₀ x₁ Pn P hweak
      (A * ∑ j ∈ Finset.range (M + 1),
        ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a)))
      (hfinite M)).trans (mul_le_mul_right (ENNReal.sum_le_tsum (Finset.range (M + 1))) A)
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top) (damping_series_lt_top p a ha)

end NlsGge.InfiniteVolume.Nls
