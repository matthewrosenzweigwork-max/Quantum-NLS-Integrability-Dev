import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.FiniteGapChartDensity
import NlsGge.Signed.ScalarRemainderTailsCarrier

/-!
# Shared Fourier-chart identification (hard-chain, round 36; for FP-01, FP-05, FP-08)

Terra r34 asked for an exact identification of the finite Fourier constructions and Borel measurability of the exact Fourier chart and
its complete-energy density.  One chart, several checked descriptions:

* `fourierChart L hL N z := smoothPartial L hL N (extZeroFun (Modes N) z)` (`Modes N = Icc (-N) N`, zero mode included) — literally FP-05's
  `fourierChart`;
* `fourierChart_coeff`: its orthonormal Fourier coefficients are `z` on the modes and `0` elsewhere;
* `fourierChart_toFun` / `eq_fourierChart_of_toFun`: its field is `x ↦ Σ_{n ∈ Modes N} fourierTerm L (z n) n x` — literally FP-01/FP-08's
  `fourierSynthesis` (`fourierSmooth`), so every smooth field with that formula IS `fourierChart`;
* `coordsToCircle w L N z` (finite coordinates extended by zero in the weighted space `X_{w,L}`) and
  `smoothFromCoefficients_coordsToCircle`: the measurable weighted-carrier realization of `coordsToCircle z` IS `fourierChart z`;
* `measurable_fourierChart`, `measurable_fourierCharge`, `measurable_fourierEnergy`, `measurable_fourierDensity`: Borel measurability of the
  chart, every charge along it, the complete charge energy and `e^{-E}` (any coefficient sequence; summability is not needed for
  measurability of the `tsum`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed

namespace NlsGge.Signed.Periodic.FourierChart

/-- All Fourier indices `-N, …, N`, including zero. -/
abbrev Modes (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- The finite Fourier chart: coordinates on `Modes N` (others zero) to the smooth `L`-periodic field. -/
def fourierChart (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Modes N → ℂ) : SmoothPeriodic L :=
  smoothPartial L hL N (FiniteGap.extZeroFun (Modes N) z)

theorem fourierChart_coeff (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Modes N → ℂ) (m : ℤ) :
    smoothFourierCoefficients L (fourierChart L hL N z) m = FiniteGap.extZeroFun (Modes N) z m := by
  unfold fourierChart
  rw [smoothPartial_fourier]
  by_cases hm : m ∈ NlsGge.Pilot.symmetricModes N
  · rw [if_pos hm]
  · rw [if_neg hm]
    have hm' : m ∉ Modes N := hm
    simp [FiniteGap.extZeroFun, hm']

theorem fourierChart_toFun (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Modes N → ℂ) (x : ℝ) :
    (fourierChart L hL N z).val.toFun x = ∑ n : Modes N, fourierTerm L (z n) n x := by
  change fourierPartial L N (FiniteGap.extZeroFun (Modes N) z) x = _
  rw [fourierPartial_eq_sum_fourierTerm]
  show ∑ n ∈ Modes N, fourierTerm L (FiniteGap.extZeroFun (Modes N) z n) n x = _
  rw [← Finset.sum_coe_sort (Modes N)]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [FiniteGap.extZeroFun, n.2]

/-- Any smooth `L`-periodic field given by the finite synthesis formula is the chart. -/
theorem eq_fourierChart_of_toFun (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Modes N → ℂ) (u : SmoothPeriodic L)
    (h : ∀ x, u.val.toFun x = ∑ n : Modes N, fourierTerm L (z n) n x) :
    u = fourierChart L hL N z := by
  apply Subtype.ext
  apply NlsGge.InfiniteVolume.SmoothField.ext
  funext x
  rw [h x, fourierChart_toFun]

/-- Finite coordinates extended by zero, as an element of the weighted coefficient space `X_{w,L}`. -/
def coordsToCircle (w : PositiveWeight) (L : ℝ) (N : ℕ) (z : Modes N → ℂ) : WeightedCircle w L :=
  ⟨FiniteGap.extZeroFun (Modes N) z, by
    show Memℓp (NlsGge.Pilot.weightedCoordinates _ _) 2
    refine Memℓp.of_exponent_ge (memℓp_zero ?_) (by simp)
    refine (FiniteGap.extZeroFun_support_finite (Modes N) z).subset ?_
    intro n hn
    simp only [Function.mem_support, NlsGge.Pilot.weightedCoordinates] at hn ⊢
    intro h0
    apply hn
    rw [h0, mul_zero]⟩

theorem coordsToCircle_apply (w : PositiveWeight) (L : ℝ) (N : ℕ) (z : Modes N → ℂ) (n : ℤ) :
    (coordsToCircle w L N z : ℤ → ℂ) n = FiniteGap.extZeroFun (Modes N) z n := rfl

/-- **Identification**: the measurable weighted-carrier realization of the coordinate vector is the Fourier chart. -/
theorem smoothFromCoefficients_coordsToCircle {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (s : ℝ) {L : ℝ} (hL : 0 < L) (N : ℕ) (z : Modes N → ℂ) :
    smoothFromCoefficients hp hb hσ s hL
        (coordsToCircle (convexSobolevWeight hp hσ s) L N z) = fourierChart L hL N z := by
  apply smoothFourierCoefficients_injective L hL
  funext m
  rw [smoothFromCoefficients_fourier, fourierChart_coeff]
  rfl

/-- `coordsToCircle` as a real-linear map (finite-dimensional source). -/
def coordsToCircleLinear (w : PositiveWeight) (L : ℝ) (N : ℕ) :
    (Modes N → ℂ) →ₗ[ℝ] WeightedCircle w L where
  toFun := coordsToCircle w L N
  map_add' z z' := by
    apply Subtype.ext; funext n
    show FiniteGap.extZeroFun (Modes N) (z + z') n =
      FiniteGap.extZeroFun (Modes N) z n + FiniteGap.extZeroFun (Modes N) z' n
    unfold FiniteGap.extZeroFun; split_ifs <;> simp
  map_smul' c z := by
    apply Subtype.ext; funext n
    show FiniteGap.extZeroFun (Modes N) (c • z) n = (c : ℂ) * FiniteGap.extZeroFun (Modes N) z n
    unfold FiniteGap.extZeroFun; split_ifs <;> simp [Complex.real_smul]

theorem continuous_coordsToCircle (w : PositiveWeight) (L : ℝ) (N : ℕ) :
    Continuous (coordsToCircle w L N) :=
  (coordsToCircleLinear w L N).continuous_of_finiteDimensional

/-- **Borel measurability of the exact Fourier chart.** -/
theorem measurable_fourierChart (L : ℝ) (hL : 0 < L) (N : ℕ) : Measurable (fourierChart L hL N) := by
  have hp : (0 : ℝ) < 3 := by norm_num
  have hb : (0 : ℝ) < 1 := one_pos
  have hσ := NlsGge.Signed.Periodic.ScalarTails.isConvexReference_factorialWeight 3 1
  have heq : fourierChart L hL N = fun z => smoothFromCoefficients hp hb hσ 0 hL
      (coordsToCircle (convexSobolevWeight hp hσ 0) L N z) :=
    funext fun z => (smoothFromCoefficients_coordsToCircle hp hb hσ 0 hL N z).symm
  rw [heq]
  let H := WeightedCircle (convexSobolevWeight hp hσ 0) L
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  exact (measurable_smoothFromCoefficients hp hb hσ 0 hL).comp
    (continuous_coordsToCircle _ L N).measurable

theorem measurable_fourierCharge (L : ℝ) (hL : 0 < L) (N : ℕ) (j : ℕ) :
    Measurable (fun z : Modes N → ℂ =>
      NlsGge.Hierarchy.Positive.periodCharge j L (fourierChart L hL N z).val.toFun) :=
  (FiniteGap.measurable_periodCharge_smoothLocal L j).comp
    (measurable_subtype_coe.comp (measurable_fourierChart L hL N))

/-- The complete charge energy `z ↦ Σ_j β_j Q_{2j,L}(chart z)` is measurable (as a `tsum` of measurable terms). -/
theorem measurable_fourierEnergy (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Measurable (fun z : Modes N → ℂ =>
      ∑' j : ℕ, β j * NlsGge.Hierarchy.Positive.periodCharge j L (fourierChart L hL N z).val.toFun) :=
  Measurable.tsum fun j => measurable_const.mul (measurable_fourierCharge L hL N j)

/-- **The complete-energy Fourier density `e^{-E_{W,L}(chart z)}` is measurable.** -/
theorem measurable_fourierDensity (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Measurable (fun z : Modes N → ℂ => ENNReal.ofReal (Real.exp (-∑' j : ℕ,
      β j * NlsGge.Hierarchy.Positive.periodCharge j L (fourierChart L hL N z).val.toFun))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_fourierEnergy β L hL N).neg)

end NlsGge.Signed.Periodic.FourierChart
