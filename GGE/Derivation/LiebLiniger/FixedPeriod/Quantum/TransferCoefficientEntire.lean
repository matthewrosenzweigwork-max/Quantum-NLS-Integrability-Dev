import LiebLiniger.FixedPeriod.Quantum.TransferSymbolSeries
import LiebLiniger.FixedPeriod.Quantum.IntegralKernelHilbertSchmidt
import LiebLiniger.FixedPeriod.Quantum.WickWirtinger
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint

 













set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators InnerProductSpace ComplexConjugate Topology

namespace LiebLiniger.FixedPeriod.Quantum

private theorem norm_exp_mul_le {c ζ : ℂ} {C R : ℝ}
    (hC : 0 ≤ C) (hc : ‖c‖ ≤ C) (hζ : ‖ζ‖ ≤ R) :
    ‖Complex.exp (ζ * c)‖ ≤ Real.exp (R * C) := by
  apply (Complex.norm_exp_le_exp_norm _).trans
  apply Real.exp_le_exp.mpr
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hc (norm_nonneg ζ)).trans
    (mul_le_mul_of_nonneg_right hζ hC)

/-- A genuine dominated complex parameter integral. Both value integrability
and the uniform local derivative majorant are earned from the bounded phase. -/
private theorem differentiable_integral_exp_mul
    {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (c w : Ω → ℂ) (hc : AEStronglyMeasurable c ρ) (hw : Integrable w ρ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ᵐ a ∂ρ, ‖c a‖ ≤ C) :
    Differentiable ℂ (fun ζ => ∫ a, Complex.exp (ζ * c a) * w a ∂ρ) := by
  intro ζ₀
  let M : ℝ := Real.exp ((‖ζ₀‖ + 1) * C)
  have hM : 0 ≤ M := (Real.exp_pos _).le
  have hm (ζ : ℂ) :
      AEStronglyMeasurable (fun a => Complex.exp (ζ * c a) * w a) ρ :=
    (Complex.continuous_exp.comp_aestronglyMeasurable (hc.const_mul ζ)).mul
      hw.aestronglyMeasurable
  have hi : Integrable (fun a => Complex.exp (ζ₀ * c a) * w a) ρ := by
    apply (hw.norm.const_mul M).mono' (hm ζ₀)
    filter_upwards [hbound] with a ha
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_exp_mul_le hC ha (by linarith : ‖ζ₀‖ ≤ ‖ζ₀‖ + 1)) (norm_nonneg _)
  have hdm : AEStronglyMeasurable
      (fun a => (Complex.exp (ζ₀ * c a) * c a) * w a) ρ :=
    ((Complex.continuous_exp.comp_aestronglyMeasurable (hc.const_mul ζ₀)).mul hc).mul
      hw.aestronglyMeasurable
  have hd_bound : ∀ᵐ a ∂ρ, ∀ ζ ∈ Metric.ball ζ₀ 1,
      ‖(Complex.exp (ζ * c a) * c a) * w a‖ ≤ (M * C) * ‖w a‖ := by
    filter_upwards [hbound] with a ha
    intro ζ hζ
    have hζ' : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
      have ht : ‖ζ‖ ≤ ‖ζ - ζ₀‖ + ‖ζ₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (ζ - ζ₀) ζ₀
      have hb : ‖ζ - ζ₀‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hζ
      linarith
    rw [norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul (norm_exp_mul_le hC ha hζ') ha (norm_nonneg _) hM
  have hd : ∀ᵐ a ∂ρ, ∀ ζ ∈ Metric.ball ζ₀ 1,
      HasDerivAt (fun z => Complex.exp (z * c a) * w a)
        ((Complex.exp (ζ * c a) * c a) * w a) ζ := by
    exact Filter.Eventually.of_forall fun a ζ _ => by
      -- Use the scalar-field multiplication theorem, whose codomain data
      -- is the same Complex data as the dominated-integral theorem. The
      -- generic normed-algebra multiplication route can select CStar data.
      letI : NormedAlgebra ℂ ℂ := NormedAlgebra.id ℂ
      have hi : HasDerivAt (fun z : ℂ => z * c a) (c a) ζ :=
        hasDerivAt_mul_const (c a)
      have he : HasDerivAt (fun z : ℂ => Complex.exp (z * c a))
          (Complex.exp (ζ * c a) * c a) ζ := hi.cexp
      have ho : HasDerivAt (fun z : ℂ => z * w a) (w a)
          (Complex.exp (ζ * c a)) := hasDerivAt_mul_const (w a)
      simpa only [Function.comp_def, mul_comm (w a)] using! ho.comp ζ he
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun ζ a => Complex.exp (ζ * c a) * w a)
    (F' := fun ζ a => (Complex.exp (ζ * c a) * c a) * w a)
    (bound := fun a => (M * C) * ‖w a‖)
    (Metric.ball_mem_nhds ζ₀ zero_lt_one)
    (Filter.Eventually.of_forall hm) hi hdm hd_bound
    (hw.norm.const_mul (M * C)) hd).2.differentiableAt

/-- Indicator support is handled by the actual restricted measure, before
parameter differentiation. No almost-everywhere representatives are selected. -/
private theorem differentiable_integral_indicator_exp_mul
    {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (S : Set Ω) (hS : MeasurableSet S) (c w : Ω → ℂ)
    (hc : Measurable c) (hw : Integrable w ρ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ a ∈ S, ‖c a‖ ≤ C) :
    Differentiable ℂ
      (fun ζ => ∫ a, S.indicator (fun b => Complex.exp (ζ * c b) * w b) a ∂ρ) := by
  have hb : ∀ᵐ a ∂ρ.restrict S, ‖c a‖ ≤ C :=
    (ae_restrict_mem hS).mono fun a ha => hbound a ha
  have h := differentiable_integral_exp_mul (ρ.restrict S) c w
    hc.aestronglyMeasurable hw.restrict C hC hb
  simpa only [integral_indicator hS] using h

private theorem transferPhaseA_eq_spectral_exp (L s : ℝ) (ζ : ℂ) :
    transferPhaseA L ζ s = Complex.exp (ζ * (Complex.I * ((s - L / 2 : ℝ) : ℂ))) := by
  unfold transferPhaseA
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem transferPhaseD_eq_spectral_exp (L s : ℝ) (ζ : ℂ) :
    transferPhaseD L ζ s = Complex.exp (ζ * (Complex.I * ((s + L / 2 : ℝ) : ℂ))) := by
  unfold transferPhaseD
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Every fixed integrable kernel weight gives an entire literal A integral. -/
theorem differentiable_transferKernelA_integral_spectral {L : ℝ} (hL : 0 ≤ L)
    (r : ℕ) (w : TransferCoordinate r × TransferCoordinate r → ℂ)
    (hw : Integrable w (transferKernelMeasure L r)) :
    Differentiable ℂ (fun ζ => ∫ z, transferKernelA L ζ r z * w z
      ∂transferKernelMeasure L r) := by
  let c : TransferCoordinate r × TransferCoordinate r → ℂ :=
    fun z => Complex.I * ((transferDisplacement z - L / 2 : ℝ) : ℂ)
  have hc : Measurable c := by unfold c transferDisplacement; fun_prop
  have hb (z) (hz : z ∈ transferOrderingA L r) : ‖c z‖ ≤ L / 2 := by
    have hs := transferDisplacement_mem_Icc_A hL hz
    simp only [c, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h := differentiable_integral_indicator_exp_mul (transferKernelMeasure L r)
    (transferOrderingA L r) (measurableSet_transferOrderingA L r) c w hc hw
    (L / 2) (by linarith) hb
  have he : (fun ζ => ∫ z, transferKernelA L ζ r z * w z ∂transferKernelMeasure L r) =
      fun ζ => ∫ z, (transferOrderingA L r).indicator
        (fun a => Complex.exp (ζ * c a) * w a) z ∂transferKernelMeasure L r := by
    funext ζ
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      by_cases hz : z ∈ transferOrderingA L r
      · simp only [transferKernelA, Set.indicator_of_mem hz,
          transferPhaseA_eq_spectral_exp, c]
      · simp only [transferKernelA, Set.indicator_of_notMem hz, zero_mul]
  rw [he]
  exact h

/-- The D phase has the same source x-y displacement sign and its own free phase. -/
theorem differentiable_transferKernelD_integral_spectral {L : ℝ} (hL : 0 ≤ L)
    (r : ℕ) (w : TransferCoordinate r × TransferCoordinate r → ℂ)
    (hw : Integrable w (transferKernelMeasure L r)) :
    Differentiable ℂ (fun ζ => ∫ z, transferKernelD L ζ r z * w z
      ∂transferKernelMeasure L r) := by
  let c : TransferCoordinate r × TransferCoordinate r → ℂ :=
    fun z => Complex.I * ((transferDisplacement z + L / 2 : ℝ) : ℂ)
  have hc : Measurable c := by unfold c transferDisplacement; fun_prop
  have hb (z) (hz : z ∈ transferOrderingD L r) : ‖c z‖ ≤ L / 2 := by
    have hs := transferDisplacement_mem_Icc_D hL hz
    simp only [c, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h := differentiable_integral_indicator_exp_mul (transferKernelMeasure L r)
    (transferOrderingD L r) (measurableSet_transferOrderingD L r) c w hc hw
    (L / 2) (by linarith) hb
  have he : (fun ζ => ∫ z, transferKernelD L ζ r z * w z ∂transferKernelMeasure L r) =
      fun ζ => ∫ z, (transferOrderingD L r).indicator
        (fun a => Complex.exp (ζ * c a) * w a) z ∂transferKernelMeasure L r := by
    funext ζ
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      by_cases hz : z ∈ transferOrderingD L r
      · simp only [transferKernelD, Set.indicator_of_mem hz,
          transferPhaseD_eq_spectral_exp, c]
      · simp only [transferKernelD, Set.indicator_of_notMem hz, zero_mul]
  rw [he]
  exact h

private theorem integrable_transferKernel_weight {L : ℝ} (hL : 0 ≤ L)
    (ζ : ℂ) (r : ℕ) (w : TransferCoordinate r × TransferCoordinate r → ℂ)
    (hw : Integrable w (transferKernelMeasure L r)) :
    Integrable (fun z => transferKernelA L ζ r z * w z) (transferKernelMeasure L r) ∧
    Integrable (fun z => transferKernelD L ζ r z * w z) (transferKernelMeasure L r) := by
  constructor
  · apply (hw.norm.const_mul (Real.exp (L * |ζ.im| / 2))).mono'
      ((measurable_transferKernelA L ζ r).aestronglyMeasurable.mul hw.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun z => by
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (transferKernelA_norm_le hL ζ r z) (norm_nonneg _)
  · apply (hw.norm.const_mul (Real.exp (L * |ζ.im| / 2))).mono'
      ((measurable_transferKernelD L ζ r).aestronglyMeasurable.mul hw.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun z => by
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (transferKernelD_norm_le hL ζ r z) (norm_nonneg _)

theorem differentiable_transferVacuumScalar_spectral (L : ℝ) :
    Differentiable ℂ (transferVacuumScalar L) := by
  unfold transferVacuumScalar
  exact (Complex.differentiable_cos.comp
    ((differentiable_id.mul_const (L : ℂ)).div_const 2)).const_mul 2

/-- Every fixed completed L² test pairs holomorphically with the actual raw
kernel. Finite unscaled length measure earns integrability of the fixed test. -/
theorem differentiable_transferCoefficientRawKernelL2_pairing_spectral
    {L : ℝ} (hL : 0 ≤ L) (r : ℕ) (W : Lp ℂ 2 (transferKernelMeasure L r)) :
    Differentiable ℂ (fun ζ => inner ℂ W (transferCoefficientRawKernelL2 hL ζ r)) := by
  let w : TransferCoordinate r × TransferCoordinate r → ℂ := fun z => conj (W z)
  have hW : Integrable (fun z => W z) (transferKernelMeasure L r) :=
    (Lp.memLp W).integrable (by norm_num)
  have hw : Integrable w (transferKernelMeasure L r) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hW
  have hp (ζ : ℂ) : inner ℂ W (transferCoefficientRawKernelL2 hL ζ r) =
      ∫ z, transferCoefficientRawKernel L ζ r z * w z ∂transferKernelMeasure L r := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_transferCoefficientRawKernel hL ζ r).coeFn_toLp] with z hz
    change inner ℂ (W z) ((memLp_transferCoefficientRawKernel hL ζ r).toLp
      (transferCoefficientRawKernel L ζ r) z) = _
    rw [hz]
    simp only [RCLike.inner_apply, w]
  by_cases hr : r = 0
  · subst r
    have he : (fun ζ => inner ℂ W (transferCoefficientRawKernelL2 hL ζ 0)) =
        fun ζ => transferVacuumScalar L ζ * ∫ z, w z ∂transferKernelMeasure L 0 := by
      funext ζ
      rw [hp, transferCoefficientRawKernel_zero, integral_const_mul]
    rw [he]
    exact (differentiable_transferVacuumScalar_spectral L).mul_const _
  · have he : (fun ζ => inner ℂ W (transferCoefficientRawKernelL2 hL ζ r)) =
        fun ζ => (∫ z, transferKernelA L ζ r z * w z ∂transferKernelMeasure L r) +
          ∫ z, transferKernelD L ζ r z * w z ∂transferKernelMeasure L r := by
      funext ζ
      rw [hp]
      simp only [transferCoefficientRawKernel, if_neg hr, Pi.add_apply, add_mul]
      have hi := integrable_transferKernel_weight hL ζ r w hw
      exact integral_add hi.1 hi.2
    rw [he]
    exact (differentiable_transferKernelA_integral_spectral hL r w hw).add
      (differentiable_transferKernelD_integral_spectral hL r w hw)

/-- The existing separately symmetrized kernel is still the SAME coefficient.
Its fixed bounded averaging operator is moved to the fixed test by adjunction. -/
theorem differentiable_transferCoefficientKernelL2_pairing_spectral
    {L : ℝ} (hL : 0 ≤ L) (r : ℕ) (W : Lp ℂ 2 (transferKernelMeasure L r)) :
    Differentiable ℂ (fun ζ => inner ℂ W (transferCoefficientKernelL2 hL ζ r)) := by
  have he : (fun ζ => inner ℂ W (transferCoefficientKernelL2 hL ζ r)) =
      fun ζ => inner ℂ ((symmetrizeKernelL2 (ι := Fin r) (κ := Fin r)
        (transferIntervalMeasure L)).adjoint W) (transferCoefficientRawKernelL2 hL ζ r) := by
    funext ζ
    exact (ContinuousLinearMap.adjoint_inner_left
      (symmetrizeKernelL2 (ι := Fin r) (κ := Fin r) (transferIntervalMeasure L))
      (transferCoefficientRawKernelL2 hL ζ r) W).symm
  rw [he]
  exact differentiable_transferCoefficientRawKernelL2_pairing_spectral hL r _

section PhysicalCoefficient
variable (L : ℝ) [Fact (0 < L)]

/-- All fixed matrix elements of the actual physical coefficient are entire,
on the genuine complete symmetric sectors with circle length measure. -/
theorem differentiable_transferCoefficientOperator_pairing_spectral (r : ℕ)
    (u v : SymmetricSector (volume : Measure (AddCircle L)) r) :
    Differentiable ℂ (fun ζ => inner ℂ v (transferCoefficientOperator L ζ r u)) := by
  have he : (fun ζ => inner ℂ v (transferCoefficientOperator L ζ r u)) =
      fun ζ => inner ℂ
        (separatedL2 (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
          (physicalIntervalSectorInclusion L r v)
          (conjugateL2 (transferCoordinateMeasure L r) (physicalIntervalSectorInclusion L r u)))
        (transferCoefficientKernelL2 (Fact.out : 0 < L).le ζ r) := by
    funext ζ
    exact transferCoefficientOperator_inner_eq_kernel L ζ r u v
  rw [he]
  exact differentiable_transferCoefficientKernelL2_pairing_spectral (Fact.out : 0 < L).le r _

/-- Q1-025 coefficient holomorphy, for every actual physical field and every
degree. The separately defined scalar vacuum is included. -/
theorem differentiable_transferSymbolCoefficient_spectral (r : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Differentiable ℂ (fun ζ => transferSymbolCoefficient L ζ r u) := by
  by_cases hr : r = 0
  · subst r
    simpa only [transferSymbolCoefficient_zero] using
      differentiable_transferVacuumScalar_spectral L
  · change Differentiable ℂ (fun ζ => if r = 0 then _ else _)
    simp only [if_neg hr, wickKernelPolynomial]
    exact differentiable_transferCoefficientOperator_pairing_spectral L r
      (pureSymmetricTensor (volume : Measure (AddCircle L)) r u)
      (pureSymmetricTensor (volume : Measure (AddCircle L)) r u)

/-- Q1-025 directional coefficient holomorphy. The displayed field derivative
is the actual real Fréchet derivative; only its spectral parameter is complex. -/
theorem differentiable_transferSymbolCoefficient_realDerivative_spectral (r : ℕ)
    (u h : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Differentiable ℂ (fun ζ => (fderiv ℝ (transferSymbolCoefficient L ζ r) u) h) := by
  by_cases hr : r = 0
  · subst r
    have he : (fun ζ => (fderiv ℝ (transferSymbolCoefficient L ζ 0) u) h) =
        fun _ : ℂ => (0 : ℂ) := by
      funext ζ
      have hc : transferSymbolCoefficient L ζ 0 = fun _ => transferVacuumScalar L ζ := rfl
      rw [hc, fderiv_const_apply, ContinuousLinearMap.zero_apply]
    rw [he]
    exact differentiable_const _
  · have he : (fun ζ => (fderiv ℝ (transferSymbolCoefficient L ζ r) u) h) = fun ζ =>
        inner ℂ (pureSymmetricTensor (volume : Measure (AddCircle L)) r u)
          (transferCoefficientOperator L ζ r
            (wickPureTensorDerivative (volume : Measure (AddCircle L)) r u h)) +
        inner ℂ (wickPureTensorDerivative (volume : Measure (AddCircle L)) r u h)
          (transferCoefficientOperator L ζ r
            (pureSymmetricTensor (volume : Measure (AddCircle L)) r u)) := by
      funext ζ
      have hc : transferSymbolCoefficient L ζ r =
          wickKernelPolynomial (volume : Measure (AddCircle L))
            (transferCoefficientOperator L ζ r) := by
        funext v
        simp only [transferSymbolCoefficient, if_neg hr]
      rw [hc, wickKernelPolynomial_fderiv_real_apply]
    rw [he]
    exact (differentiable_transferCoefficientOperator_pairing_spectral L r
      (wickPureTensorDerivative (volume : Measure (AddCircle L)) r u h)
      (pureSymmetricTensor (volume : Measure (AddCircle L)) r u)).add
        (differentiable_transferCoefficientOperator_pairing_spectral L r
          (pureSymmetricTensor (volume : Measure (AddCircle L)) r u)
          (wickPureTensorDerivative (volume : Measure (AddCircle L)) r u h))

end PhysicalCoefficient
end LiebLiniger.FixedPeriod.Quantum
