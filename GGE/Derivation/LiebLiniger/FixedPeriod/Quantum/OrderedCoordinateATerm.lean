import LiebLiniger.FixedPeriod.Quantum.WickOrderedSubsetCoefficient
import LiebLiniger.FixedPeriod.Quantum.IntegralKernelAction
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import LiebLiniger.FixedPeriod.Quantum.WickSectorMap
import Mathlib.MeasureTheory.Function.Holder
import LiebLiniger.FixedPeriod.Quantum.IntegralKernelHilbertSchmidt
import LiebLiniger.FixedPeriod.Quantum.TransferSymbolIntegral
import LiebLiniger.FixedPeriod.Quantum.CircleIntervalSectors
import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientOperator
import LiebLiniger.FixedPeriod.Quantum.IntegralKernelCompactness
import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientKernelBounds
import LiebLiniger.FixedPeriod.Quantum.TransferSectorSeries
import LiebLiniger.FixedPeriod.Quantum.SymmetricTensorBridges
import Mathlib.Logic.Equiv.Fintype
import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientKernel
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-! Whole Q1-014 actual coordinate-action proof, existing source-preserving
coalescence. Checked Q1-013 supplies actual subset normalization and SAME physical
symmetric representatives. This file earns raw-kernel tensor action, compression,
joint integrability, actual circle naturality, interval support and all-stage
ordinary-interval Fubini BEFORE the whole physical A-coordinate endpoint.
No comparison equation is a hypothesis. All new runtime/final gates pending. -/

/- Frozen original LiebLiniger.FixedPeriod.Quantum.KernelTensorIntegrability; 156050e1fecf8a64639607c7bf80b8edcd5ff8a454470a632c14412c4428619b -/
section Q1014Source0

/-! Actual section and joint integrability for the first-block kernel action.
Every integral below is preceded by a genuine integrability theorem. No
identification with fullTensorLift is asserted by this analytic preparation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

section Sections
variable {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F]
variable (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]

/-- An actual product-L² function has L² sections for almost every first coordinate. -/
theorem memLp_two_prod_right_ae {f : X × Y → F} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
  have hs := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hs.prod_right_ae, hf.aestronglyMeasurable.prodMk_left] with x hx hm
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hx

/-- The same section theorem in the second coordinate. -/
theorem memLp_two_prod_left_ae {f : X × Y → F} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x => f (x, y)) 2 μ := by
  have hs := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hs.prod_left_ae, hf.aestronglyMeasurable.prodMk_right] with y hy hm
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hy
end Sections

section TensorIntegrability
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable (μ : Measure X) (ν : Measure Y) (τ : Measure Z)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite τ]

/-- The literal input integral exists almost everywhere in the output and
spectator variables, from the two actual L² hypotheses. -/
theorem kernel_tensor_sections_integrable (K : Lp ℂ 2 (μ.prod ν))
    (ψ : Lp ℂ 2 (ν.prod τ)) :
    ∀ᵐ w ∂μ.prod τ, Integrable (fun y => K (w.1, y) * ψ (y, w.2)) ν := by
  have hK := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := τ)).ae
    (memLp_two_prod_right_ae μ ν (Lp.memLp K))
  have hψ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := τ)).ae
    (memLp_two_prod_left_ae ν τ (Lp.memLp ψ))
  filter_upwards [hK, hψ] with w hwK hwψ
  exact hwK.integrable_mul hwψ

variable [IsFiniteMeasure μ] [IsFiniteMeasure τ]

/-- Before regrouping any iterated integral, its joint product is integrable.
The finite output/spectator measures are the physical finite products of length
measure; the selected input measure need not be normalized. -/
theorem kernel_tensor_joint_integrable (K : Lp ℂ 2 (μ.prod ν))
    (ψ : Lp ℂ 2 (ν.prod τ)) :
    Integrable (fun w : (X × Y) × Z => K w.1 * ψ (w.1.2, w.2)) ((μ.prod ν).prod τ) := by
  have hK : MemLp (fun w : (X × Y) × Z => K w.1) 2 ((μ.prod ν).prod τ) :=
    (Lp.memLp K).comp_fst τ
  have hψ0 := (Lp.memLp ψ).comp_snd μ
  have hψ : MemLp (fun w : (X × Y) × Z => ψ (w.1.2, w.2)) 2 ((μ.prod ν).prod τ) :=
    hψ0.comp_measurePreserving (measurePreserving_prodAssoc μ ν τ)
  exact hK.integrable_mul hψ

/-- Swapping selected-input and spectator blocks is an actual product-measure
isomorphism, so the same integrable product has the intended outer ordering. -/
theorem kernel_tensor_regrouped_integrable (K : Lp ℂ 2 (μ.prod ν))
    (ψ : Lp ℂ 2 (ν.prod τ)) :
    Integrable (fun w : (X × Z) × Y => K (w.1.1, w.2) * ψ (w.2, w.1.2))
      ((μ.prod τ).prod ν) := by
  have hp : MeasurePreserving
      (fun w : (X × Z) × Y => ((w.1.1, w.2), w.1.2))
      ((μ.prod τ).prod ν) ((μ.prod ν).prod τ) :=
    (measurePreserving_prodAssoc μ ν τ).symm.comp
      (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := τ) (ν := ν))).comp
        (measurePreserving_prodAssoc μ τ ν))
  exact hp.integrable_comp_of_integrable (kernel_tensor_joint_integrable μ ν τ K ψ)

/-- The literal first-block integral is a genuine integrable function of
output and spectator, before using Fubini or any L² operator identification. -/
theorem kernel_tensor_integral_integrable (K : Lp ℂ 2 (μ.prod ν))
    (ψ : Lp ℂ 2 (ν.prod τ)) :
    Integrable (fun w : X × Z => ∫ y, K (w.1, y) * ψ (y, w.2) ∂ν) (μ.prod τ) :=
  (kernel_tensor_regrouped_integrable μ ν τ K ψ).integral_prod_left
end TensorIntegrability

end LiebLiniger.FixedPeriod.Quantum
end
end Q1014Source0


/- Frozen original LiebLiniger.FixedPeriod.Quantum.KernelTensorAction; e476e5a84648be2c3f4f04fdcb575ceef5d51268487ec454eb22cd7debc8907b -/
section Q1014Source1

/-! Literal first-block kernel action on the SAME completed Hilbert tensor
operator. The extension is proved in L¹ on finite measures, after genuine
integrability. L² membership and the sharp norm bound are consequences of the
a.e. identity, never hypotheses of the construction. Author candidate only;
compiler checks belong to the single root queue. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

section ElementaryContinuousMaps
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]

/-- Fiber integration is a genuine bounded map on product L¹, constructed
only after the L¹ representative is integrable. -/
def fiberIntegralL1Linear : Lp ℂ 1 (μ.prod ν) →ₗ[ℂ] Lp ℂ 1 μ where
  toFun f := ((L1.integrable_coeFn f).integral_prod_left).toL1
    (fun x => ∫ y, f (x, y) ∂ν)
  map_add' f g := by
    apply Lp.ext
    have hf := (L1.integrable_coeFn f).prod_right_ae
    have hg := (L1.integrable_coeFn g).prod_right_ae
    have hfg := Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g)
    filter_upwards [Integrable.coeFn_toL1 ((L1.integrable_coeFn (f + g)).integral_prod_left),
      Integrable.coeFn_toL1 ((L1.integrable_coeFn f).integral_prod_left),
      Integrable.coeFn_toL1 ((L1.integrable_coeFn g).integral_prod_left),
      Lp.coeFn_add
        (((L1.integrable_coeFn f).integral_prod_left).toL1 (fun x => ∫ y, f (x, y) ∂ν))
        (((L1.integrable_coeFn g).integral_prod_left).toL1 (fun x => ∫ y, g (x, y) ∂ν)),
      hf, hg, hfg] with x h₁ h₂ h₃ h₄ hfi hgi hfgx
    dsimp only [Pi.add_apply] at h₄
    rw [h₁, h₄, h₂, h₃]
    exact (integral_congr_ae hfgx).trans (integral_add hfi hgi)
  map_smul' c f := by
    apply Lp.ext
    have hcf := Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c f)
    filter_upwards [Integrable.coeFn_toL1 ((L1.integrable_coeFn (c • f)).integral_prod_left),
      Integrable.coeFn_toL1 ((L1.integrable_coeFn f).integral_prod_left),
      Lp.coeFn_smul c
        (((L1.integrable_coeFn f).integral_prod_left).toL1 (fun x => ∫ y, f (x, y) ∂ν)), hcf] with x h₁ h₂ h₃ hx
    dsimp only [Pi.smul_apply] at h₃
    simp only [RingHom.id_apply]
    rw [h₁, h₃, h₂]
    exact (integral_congr_ae hx).trans (integral_smul c _)

theorem norm_fiberIntegralL1Linear_le (f : Lp ℂ 1 (μ.prod ν)) :
    ‖fiberIntegralL1Linear μ ν f‖ ≤ ‖f‖ := by
  change ‖((L1.integrable_coeFn f).integral_prod_left).toL1
    (fun x => ∫ y, f (x, y) ∂ν)‖ ≤ ‖f‖
  rw [L1.norm_of_fun_eq_integral_norm, L1.norm_eq_integral_norm]
  calc
    (∫ x, ‖∫ y, f (x, y) ∂ν‖ ∂μ) ≤ ∫ x, ∫ y, ‖f (x, y)‖ ∂ν ∂μ := by
      apply integral_mono_ae
        ((L1.integrable_coeFn f).integral_prod_left.norm)
        ((L1.integrable_coeFn f).norm.integral_prod_left)
      exact Filter.Eventually.of_forall fun x => norm_integral_le_integral_norm _
    _ = ∫ w, ‖f w‖ ∂μ.prod ν := (integral_prod _ (L1.integrable_coeFn f).norm).symm

/-- No normalization or division by the mass of either measure occurs. -/
def fiberIntegralL1 : Lp ℂ 1 (μ.prod ν) →L[ℂ] Lp ℂ 1 μ :=
  (fiberIntegralL1Linear μ ν).mkContinuous 1 (fun f => by
    simpa only [one_mul] using norm_fiberIntegralL1Linear_le μ ν f)

theorem fiberIntegralL1_coeFn (f : Lp ℂ 1 (μ.prod ν)) :
    fiberIntegralL1 μ ν f =ᵐ[μ] fun x => ∫ y, f (x, y) ∂ν :=
  Integrable.coeFn_toL1 ((L1.integrable_coeFn f).integral_prod_left)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The actual constant-one L² vector, including zero measures and empty products. -/
def constantOneL2 : Lp ℂ 2 μ := (memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))

theorem constantOneL2_coeFn : constantOneL2 μ =ᵐ[μ] fun _ => (1 : ℂ) :=
  MemLp.coeFn_toLp (memLp_const (1 : ℂ))

/-- Finite-measure L²→L¹ inclusion, realized as the actual Hölder multiplication
map by constant one. Its continuity is earned before any density extension. -/
def finiteL2ToL1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 1 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ 2 2 1 (constantOneL2 μ)

theorem finiteL2ToL1_coeFn (f : Lp ℂ 2 μ) : finiteL2ToL1 μ f =ᵐ[μ] f := by
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := (1 : ENNReal))
    (ContinuousLinearMap.mul ℂ ℂ) (constantOneL2 μ) f, constantOneL2_coeFn μ] with x hx h1
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 1 (constantOneL2 μ) f) x = f x
  simpa only [h1, ContinuousLinearMap.mul_apply', one_mul] using hx

/-- The genuine separated-product bilinear map, with norm proved upstream. -/
def separatedL2Continuous : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mkContinuous₂ (separatedL2Bilinear μ ν) 1 (fun f g => by
    change ‖separatedL2 μ ν f g‖ ≤ 1 * ‖f‖ * ‖g‖
    rw [norm_separatedL2]
    simpa only [one_mul] using (le_refl (‖f‖ * ‖g‖)))
end ElementaryContinuousMaps

section TensorAction
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable (μ : Measure X) (ν : Measure Y) (τ : Measure Z)
  [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite τ]
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]

/-- Actual regrouping from ((output,spectator),input) to ((output,input),spectator). -/
def kernelTensorRegroup : MeasurePreserving
    (fun w : (X × Z) × Y => ((w.1.1, w.2), w.1.2))
    ((μ.prod τ).prod ν) ((μ.prod ν).prod τ) :=
  (measurePreserving_prodAssoc μ ν τ).symm.comp
    (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := τ) (ν := ν))).comp
      (measurePreserving_prodAssoc μ τ ν))

/-- Lift the SAME kernel to the triple product by an actual spectator tensor. -/
def kernelTensorLiftKernel (K : Lp ℂ 2 (μ.prod ν)) : Lp ℂ 2 ((μ.prod τ).prod ν) :=
  Lp.compMeasurePreserving _ (kernelTensorRegroup μ ν τ)
    (separatedL2 (μ.prod ν) τ K (constantOneL2 τ))

/-- Continuous pullback of the SAME input by an actual output tensor. -/
def kernelTensorLiftInput : Lp ℂ 2 (ν.prod τ) →L[ℂ] Lp ℂ 2 ((μ.prod τ).prod ν) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _
    ((measurePreserving_prodAssoc μ ν τ).comp (kernelTensorRegroup μ ν τ))).toContinuousLinearMap ∘L
      separatedL2Continuous μ (ν.prod τ) (constantOneL2 μ)

theorem kernelTensorLiftKernel_coeFn (K : Lp ℂ 2 (μ.prod ν)) :
    kernelTensorLiftKernel μ ν τ K =ᵐ[(μ.prod τ).prod ν]
      fun w => K (w.1.1, w.2) := by
  have hp := (kernelTensorRegroup μ ν τ).quasiMeasurePreserving.ae_eq_comp
    (separatedL2_coeFn (μ.prod ν) τ K (constantOneL2 τ))
  have h1 := (Measure.quasiMeasurePreserving_snd (μ := μ.prod ν) (ν := τ)).ae_eq_comp
    (constantOneL2_coeFn τ)
  have h1' := (kernelTensorRegroup μ ν τ).quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [Lp.coeFn_compMeasurePreserving
    (separatedL2 (μ.prod ν) τ K (constantOneL2 τ)) (kernelTensorRegroup μ ν τ), hp, h1']
      with w hw hpw h1w
  dsimp only [Function.comp_apply] at hpw h1w
  change (Lp.compMeasurePreserving _ (kernelTensorRegroup μ ν τ)
    (separatedL2 (μ.prod ν) τ K (constantOneL2 τ))) w = _
  exact hw.trans (hpw.trans (by rw [h1w, mul_one]))

theorem kernelTensorLiftInput_coeFn (ψ : Lp ℂ 2 (ν.prod τ)) :
    kernelTensorLiftInput μ ν τ ψ =ᵐ[(μ.prod τ).prod ν]
      fun w => ψ (w.2, w.1.2) := by
  let hp := (measurePreserving_prodAssoc μ ν τ).comp (kernelTensorRegroup μ ν τ)
  have hs := hp.quasiMeasurePreserving.ae_eq_comp
    (separatedL2_coeFn μ (ν.prod τ) (constantOneL2 μ) ψ)
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν.prod τ)).ae_eq_comp
    (constantOneL2_coeFn μ)
  have h1' := hp.quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [Lp.coeFn_compMeasurePreserving
    (separatedL2 μ (ν.prod τ) (constantOneL2 μ) ψ) hp, hs, h1'] with w hw hsw h1w
  dsimp only [Function.comp_apply] at hsw h1w
  change (Lp.compMeasurePreserving _ hp
    (separatedL2 μ (ν.prod τ) (constantOneL2 μ) ψ)) w = _
  exact hw.trans (hsw.trans (by rw [h1w, one_mul]; rfl))

/-- Continuous literal integral action into L¹. It is a composition of actual
Hölder multiplication and contractive L¹ fiber integration. No L²-output
estimate or operator identity is a parameter. -/
def kernelTensorIntegralL1 (K : Lp ℂ 2 (μ.prod ν)) :
    Lp ℂ 2 (ν.prod τ) →L[ℂ] Lp ℂ 1 (μ.prod τ) :=
  fiberIntegralL1 (μ.prod τ) ν ∘L
    ((ContinuousLinearMap.mul ℂ ℂ).holderL ((μ.prod τ).prod ν) 2 2 1
      (kernelTensorLiftKernel μ ν τ K)) ∘L kernelTensorLiftInput μ ν τ

/-- All integrability is supplied by the actual product and fiber theorems
before replacing the representative of the Hölder product under its integral. -/
theorem kernelTensorIntegralL1_coeFn (K : Lp ℂ 2 (μ.prod ν))
    (ψ : Lp ℂ 2 (ν.prod τ)) :
    kernelTensorIntegralL1 μ ν τ K ψ =ᵐ[μ.prod τ]
      fun w => ∫ y, K (w.1, y) * ψ (y, w.2) ∂ν := by
  let H := (ContinuousLinearMap.mul ℂ ℂ).holder 1
    (kernelTensorLiftKernel μ ν τ K) (kernelTensorLiftInput μ ν τ ψ)
  have hh : H =ᵐ[(μ.prod τ).prod ν]
      fun w => K (w.1.1, w.2) * ψ (w.2, w.1.2) := by
    filter_upwards [ContinuousLinearMap.coeFn_holder (r := (1 : ENNReal))
      (ContinuousLinearMap.mul ℂ ℂ)
      (kernelTensorLiftKernel μ ν τ K) (kernelTensorLiftInput μ ν τ ψ),
      kernelTensorLiftKernel_coeFn μ ν τ K, kernelTensorLiftInput_coeFn μ ν τ ψ]
      with w hw hK hψ
    simpa only [ContinuousLinearMap.mul_apply', hK, hψ] using hw
  have hi := kernel_tensor_regrouped_integrable μ ν τ K ψ
  have hs := kernel_tensor_sections_integrable μ ν τ K ψ
  change fiberIntegralL1 (μ.prod τ) ν H =ᵐ[μ.prod τ] _
  filter_upwards [fiberIntegralL1_coeFn (μ.prod τ) ν H, Measure.ae_ae_of_ae_prod hh, hs]
    with w hw hhw hsw
  exact hw.trans (integral_congr_ae hhw)

/-- The SAME genuine completed Hilbert tensor of the existing Riesz operator. -/
def kernelSpatialTensorLift (K : Lp ℂ 2 (μ.prod ν)) :
    Lp ℂ 2 (ν.prod τ) →L[ℂ] Lp ℂ 2 (μ.prod τ) :=
  (spatialTensorEquiv μ τ).toLinearIsometry.toContinuousLinearMap ∘L
    ((integralKernelOperator μ ν K).rTensor (Lp ℂ 2 τ)).completion ∘L
    (spatialTensorEquiv ν τ).symm.toLinearIsometry.toContinuousLinearMap

@[simp] theorem kernelSpatialTensorLift_separated (K : Lp ℂ 2 (μ.prod ν))
    (f : Lp ℂ 2 ν) (g : Lp ℂ 2 τ) :
    kernelSpatialTensorLift μ ν τ K (separatedL2 ν τ f g) =
      separatedL2 μ τ (integralKernelOperator μ ν K f) g := by
  change spatialTensorEquiv μ τ
    (((integralKernelOperator μ ν K).rTensor (Lp ℂ 2 τ)).completion
      ((spatialTensorEquiv ν τ).symm (separatedL2 ν τ f g))) = _
  rw [spatialTensorEquiv_symm_separated, ContinuousLinearMap.completion_apply_coe,
    ContinuousLinearMap.rTensor_tmul, spatialTensorEquiv_tmul]

/-- Literal integral action agrees on each actual separated vector; the input
product AE identity is pulled back jointly before taking sections. -/
theorem kernelTensorIntegralL1_separated (K : Lp ℂ 2 (μ.prod ν))
    (f : Lp ℂ 2 ν) (g : Lp ℂ 2 τ) :
    kernelTensorIntegralL1 μ ν τ K (separatedL2 ν τ f g) =
      finiteL2ToL1 (μ.prod τ) (separatedL2 μ τ (integralKernelOperator μ ν K f) g) := by
  apply Lp.ext
  let hp := (measurePreserving_prodAssoc μ ν τ).comp (kernelTensorRegroup μ ν τ)
  have hψ := hp.quasiMeasurePreserving.ae_eq_comp
    ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν.prod τ)).ae_eq_comp
      (separatedL2_coeFn ν τ f g))
  have hψ' : ∀ᵐ w ∂μ.prod τ, ∀ᵐ y ∂ν,
      separatedL2 ν τ f g (y, w.2) = f y * g w.2 := by
    exact Measure.ae_ae_of_ae_prod hψ
  have hT := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := τ)).ae_eq_comp
    (integralKernelOperator_coeFn μ ν K f)
  filter_upwards [kernelTensorIntegralL1_coeFn μ ν τ K (separatedL2 ν τ f g),
    finiteL2ToL1_coeFn (μ.prod τ) (separatedL2 μ τ (integralKernelOperator μ ν K f) g),
    separatedL2_coeFn μ τ (integralKernelOperator μ ν K f) g, hψ', hT]
    with w hw hinc hsep hψw hTw
  dsimp only [Function.comp_apply] at hTw
  rw [hw, hinc, hsep, hTw]
  calc
    (∫ y, K (w.1, y) * separatedL2 ν τ f g (y, w.2) ∂ν) =
      ∫ y, (K (w.1, y) * f y) * g w.2 ∂ν := by
        apply integral_congr_ae
        filter_upwards [hψw] with y hy
        rw [hy, mul_assoc]
    _ = _ := integral_mul_const _ _

/-- Density is the genuine completion induction for the already established
spatial Hilbert tensor isometry. Both maps into L¹ are continuous beforehand. -/
theorem kernelTensorIntegralL1_eq (K : Lp ℂ 2 (μ.prod ν)) :
    kernelTensorIntegralL1 μ ν τ K =
      finiteL2ToL1 (μ.prod τ) ∘L kernelSpatialTensorLift μ ν τ K := by
  apply ContinuousLinearMap.ext
  intro ψ
  let t := (spatialTensorEquiv ν τ).symm ψ
  have ht : kernelTensorIntegralL1 μ ν τ K (spatialTensorEquiv ν τ t) =
      finiteL2ToL1 (μ.prod τ)
        (kernelSpatialTensorLift μ ν τ K (spatialTensorEquiv ν τ t)) := by
    refine UniformSpace.Completion.induction_on t
      (isClosed_eq
        ((kernelTensorIntegralL1 μ ν τ K).continuous.comp (spatialTensorEquiv ν τ).continuous)
        ((finiteL2ToL1 (μ.prod τ)).continuous.comp
          ((kernelSpatialTensorLift μ ν τ K).continuous.comp (spatialTensorEquiv ν τ).continuous))) ?_
    intro a
    induction a using TensorProduct.induction_on with
    | zero => simp only [UniformSpace.Completion.coe_zero, map_zero]
    | tmul f g =>
      rw [spatialTensorEquiv_tmul, kernelSpatialTensorLift_separated]
      exact kernelTensorIntegralL1_separated μ ν τ K f g
    | add a b ha hb =>
      simp only [map_add, UniformSpace.Completion.coe_add, ha, hb]
  simpa only [t, LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply] using ht

/-- The a.e. action identity on arbitrary complete L² input is a conclusion,
not an assumption; the literal integral is already genuinely integrable. -/
theorem kernelSpatialTensorLift_coeFn (K : Lp ℂ 2 (μ.prod ν))
    (ψ : Lp ℂ 2 (ν.prod τ)) :
    kernelSpatialTensorLift μ ν τ K ψ =ᵐ[μ.prod τ]
      fun w => ∫ y, K (w.1, y) * ψ (y, w.2) ∂ν := by
  have h := kernelTensorIntegralL1_coeFn μ ν τ K ψ
  rw [kernelTensorIntegralL1_eq] at h
  exact (finiteL2ToL1_coeFn (μ.prod τ) (kernelSpatialTensorLift μ ν τ K ψ)).symm.trans h

/-- L² regularity is inherited only after the actual a.e. identification. -/
theorem kernel_tensor_integral_memLp (K : Lp ℂ 2 (μ.prod ν))
    (ψ : Lp ℂ 2 (ν.prod τ)) :
    MemLp (fun w => ∫ y, K (w.1, y) * ψ (y, w.2) ∂ν) 2 (μ.prod τ) :=
  (memLp_congr_ae (kernelSpatialTensorLift_coeFn μ ν τ K ψ)).1
    (Lp.memLp (kernelSpatialTensorLift μ ν τ K ψ))

/-- The sharp existing Hilbert tensor bound is inherited without any finite
volume loss from the auxiliary L¹ extension. -/
theorem norm_kernelSpatialTensorLift_apply_le (K : Lp ℂ 2 (μ.prod ν))
    (ψ : Lp ℂ 2 (ν.prod τ)) :
    ‖kernelSpatialTensorLift μ ν τ K ψ‖ ≤ ‖K‖ * ‖ψ‖ := by
  change ‖spatialTensorEquiv μ τ
    (((integralKernelOperator μ ν K).rTensor (Lp ℂ 2 τ)).completion
      ((spatialTensorEquiv ν τ).symm ψ))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  calc
    _ ≤ ‖((integralKernelOperator μ ν K).rTensor (Lp ℂ 2 τ)).completion‖ *
      ‖(spatialTensorEquiv ν τ).symm ψ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖integralKernelOperator μ ν K‖ * ‖(spatialTensorEquiv ν τ).symm ψ‖ :=
      mul_le_mul_of_nonneg_right
        ((LLFPSectorCandidate.norm_completion_le _).trans
          (ContinuousLinearMap.norm_rTensor_le (Lp ℂ 2 τ) _)) (norm_nonneg _)
    _ ≤ ‖K‖ * ‖ψ‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (norm_integralKernelOperator_le μ ν K) (norm_nonneg _)
end TensorAction

section FirstBlockAction
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Actual fullTensorLift, in the canonical output/spectator grouping, has the
literal first-block integral action on every complete L² vector. -/
theorem fullTensorLift_integral_coeFn (r k : ℕ)
    (K : Lp ℂ 2 ((sectorMeasure μ r).prod (sectorMeasure μ r)))
    (ψ : ProductL2 μ (Fin (r + k))) :
    regroupL2 μ r k
      (fullTensorLift μ (integralKernelOperator (sectorMeasure μ r) (sectorMeasure μ r) K) k ψ)
      =ᵐ[(sectorMeasure μ r).prod (sectorMeasure μ k)]
      fun w => ∫ y, K (w.1, y) * regroupL2 μ r k ψ (y, w.2) ∂sectorMeasure μ r := by
  have h := kernelSpatialTensorLift_coeFn (sectorMeasure μ r) (sectorMeasure μ r)
    (sectorMeasure μ k) K (regroupL2 μ r k ψ)
  change regroupL2 μ r k (unregroupL2 μ r k
    (kernelSpatialTensorLift (sectorMeasure μ r) (sectorMeasure μ r)
      (sectorMeasure μ k) K (regroupL2 μ r k ψ))) =ᵐ[_] _
  rw [regroupL2_unregroupL2]
  exact h
end FirstBlockAction
end LiebLiniger.FixedPeriod.Quantum
end
end Q1014Source1


/- Frozen original LiebLiniger.FixedPeriod.Quantum.WickKernelCompression; 290e18949a4ddb65b4015ce6045543501fb0cdca9b218e06c90615d804193091 -/
section Q1014Source2

/-!
# Actual separately symmetrized kernel operators are raw-kernel compressions

The pairing test is an arbitrary completed symmetric input/output pair, not
only a pure power. Separate kernel permutations fix its actual separated L²
test. The Riesz characterization then removes the kernel average, and the
existing orthogonal sector projections give the full operator compression.
No compression, operator-action, or norm estimate is a hypothesis.

The physical specialization retains the SAME raw transfer kernel and the
unnormalized centered interval measure. All natural degrees, including zero,
are retained. Tensor lifting and circle/interval naturality are separate.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Every actual permutation fixes every vector in the complete symmetric
sector, by the fixed-space characterization of the existing average. -/
theorem permutationL2_symmetricSector_fixed (r : ℕ)
    (u : SymmetricSector μ r) (σ : Equiv.Perm (Fin r)) :
    permutationL2 μ σ (u : ProductL2 μ (Fin r)) = u :=
  (symmetrizeL2_eq_self_iff μ (u : ProductL2 μ (Fin r))).mp
    (symmetricSector_fixed μ r u) σ

/-- Arbitrary complete symmetric input and output vectors give a test fixed
by both actual kernel permutation actions, with the correct conjugated input. -/
theorem kernelPermutationL2_symmetric_pairing_test {p q : ℕ}
    (u : SymmetricSector μ p) (v : SymmetricSector μ q)
    (σ : Equiv.Perm (Fin q) × Equiv.Perm (Fin p)) :
    kernelPermutationL2 μ σ
      (separatedL2 (sectorMeasure μ q) (sectorMeasure μ p)
        (v : ProductL2 μ (Fin q))
        (conjugateL2 (sectorMeasure μ p) (u : ProductL2 μ (Fin p)))) =
      separatedL2 (sectorMeasure μ q) (sectorMeasure μ p)
        (v : ProductL2 μ (Fin q))
        (conjugateL2 (sectorMeasure μ p) (u : ProductL2 μ (Fin p))) := by
  rw [kernelPermutationL2_separated, permutationL2_conjugate,
    permutationL2_symmetricSector_fixed μ q v σ.1,
    permutationL2_symmetricSector_fixed μ p u σ.2]

/-- The defining Riesz pairing for the separately symmetrized kernel equals
the pairing for the SAME raw kernel on all completed symmetric vectors. -/
theorem inner_integralKernelOperator_symmetrizeKernelL2_symmetric {p q : ℕ}
    (K : KernelL2 (ι := Fin q) (κ := Fin p) μ)
    (u : SymmetricSector μ p) (v : SymmetricSector μ q) :
    inner ℂ (v : ProductL2 μ (Fin q))
        (integralKernelOperator (sectorMeasure μ q) (sectorMeasure μ p)
          (symmetrizeKernelL2 μ K) (u : ProductL2 μ (Fin p))) =
      inner ℂ (v : ProductL2 μ (Fin q))
        (integralKernelOperator (sectorMeasure μ q) (sectorMeasure μ p)
          K (u : ProductL2 μ (Fin p))) := by
  rw [inner_integralKernelOperator, inner_integralKernelOperator]
  exact inner_symmetrizeKernelL2_of_fixed μ _ K
    (kernelPermutationL2_symmetric_pairing_test μ u v)

/-- Restricting the source symmetrized-kernel Riesz operator to the genuine
symmetric sectors equals compression of the SAME raw-kernel operator. -/
theorem symmetrizedKernelSectorOperator_eq_raw_compression {p q : ℕ}
    (K : KernelL2 (ι := Fin q) (κ := Fin p) μ) :
    symmetricSectorProjection μ q ∘L
        integralKernelOperator (sectorMeasure μ q) (sectorMeasure μ p)
          (symmetrizeKernelL2 μ K) ∘L
        (symmetricSectorInclusion μ p).toContinuousLinearMap =
      symmetricSectorProjection μ q ∘L
        integralKernelOperator (sectorMeasure μ q) (sectorMeasure μ p) K ∘L
        (symmetricSectorInclusion μ p).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  change inner ℂ v
      (symmetricSectorProjection μ q
        (integralKernelOperator (sectorMeasure μ q) (sectorMeasure μ p)
          (symmetrizeKernelL2 μ K) (u : ProductL2 μ (Fin p)))) =
    inner ℂ v
      (symmetricSectorProjection μ q
        (integralKernelOperator (sectorMeasure μ q) (sectorMeasure μ p)
          K (u : ProductL2 μ (Fin p))))
  rw [inner_symmetricSectorProjection_eq, inner_symmetricSectorProjection_eq]
  exact inner_integralKernelOperator_symmetrizeKernelL2_symmetric μ K u v

/-- On the whole unsymmetrized product-L² spaces, the source sector operator
extended by zero is exactly P_q T_raw P_p. This is proved, not a definition of
the separately symmetrized-kernel operator. -/
theorem fullSectorExtension_symmetrizedKernel_eq_raw_compression {p q : ℕ}
    (K : KernelL2 (ι := Fin q) (κ := Fin p) μ) :
    fullSectorExtension μ
        (symmetricSectorProjection μ q ∘L
          integralKernelOperator (sectorMeasure μ q) (sectorMeasure μ p)
            (symmetrizeKernelL2 μ K) ∘L
          (symmetricSectorInclusion μ p).toContinuousLinearMap) =
      symmetrizeL2 (ι := Fin q) μ ∘L
        integralKernelOperator (sectorMeasure μ q) (sectorMeasure μ p) K ∘L
        symmetrizeL2 (ι := Fin p) μ := by
  rw [symmetrizedKernelSectorOperator_eq_raw_compression]
  apply ContinuousLinearMap.ext
  intro f
  rfl

section PhysicalTransfer

/-- The existing source transfer coefficient, with its actual separately
symmetrized kernel, is compression of its SAME raw physical interval kernel.
This also retains the separately specified scalar vacuum kernel at r=0. -/
theorem transferCoefficientIntervalOperator_eq_raw_kernel_compression
    {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    transferCoefficientIntervalOperator hL ζ r =
      symmetricSectorProjection (transferIntervalMeasure L) r ∘L
        integralKernelOperator (transferCoordinateMeasure L r)
          (transferCoordinateMeasure L r) (transferCoefficientRawKernelL2 hL ζ r) ∘L
        (symmetricSectorInclusion (transferIntervalMeasure L) r).toContinuousLinearMap := by
  simpa only [transferCoefficientIntervalOperator, transferCoefficientKernelL2] using
    symmetrizedKernelSectorOperator_eq_raw_compression (transferIntervalMeasure L)
      (transferCoefficientRawKernelL2 hL ζ r)

/-- The load-bearing raw-kernel operator bridge for the actual source Wick
construction: extend the existing interval coefficient by zero, obtaining
P_r T_raw P_r on every complete r-coordinate vector with unscaled length measure. -/
theorem fullSectorExtension_transferCoefficientIntervalOperator_eq_raw_compression
    {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    fullSectorExtension (transferIntervalMeasure L)
        (transferCoefficientIntervalOperator hL ζ r) =
      symmetrizeL2 (ι := Fin r) (transferIntervalMeasure L) ∘L
        integralKernelOperator (transferCoordinateMeasure L r)
          (transferCoordinateMeasure L r) (transferCoefficientRawKernelL2 hL ζ r) ∘L
        symmetrizeL2 (ι := Fin r) (transferIntervalMeasure L) := by
  simpa only [transferCoefficientIntervalOperator, transferCoefficientKernelL2] using
    fullSectorExtension_symmetrizedKernel_eq_raw_compression (transferIntervalMeasure L)
      (transferCoefficientRawKernelL2 hL ζ r)

end PhysicalTransfer

end LiebLiniger.FixedPeriod.Quantum
end
end Q1014Source2


/- Frozen original LiebLiniger.FixedPeriod.Quantum.WickProjectionAbsorption; a987029bf5448da1cd6d7d3e1375d1b2eb8f21140f3d4234a376ce4bca731a73 -/
section Q1014Source3

/-! Actual block-projection absorption needed before raw kernel coordinate
formulas may be consumed by the separately symmetrized source Wick map.
These are identities of the existing complete tensor operators, not assumed
normalization or kernel-action interfaces. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The completed tensor of a first-block permutation is the genuine full
coordinate permutation on every complete product-L² vector. -/
theorem fullTensorLift_permutationL2 (p k : ℕ) (σ : Equiv.Perm (Fin p))
    (f : ProductL2 μ (Fin (p + k))) :
    fullTensorLift μ (permutationL2 μ σ).toContinuousLinearMap k f =
      permutationL2 μ (firstBlockPermutation p k σ) f := by
  change unregroupL2 μ p k
    (spatialTensorEquiv (sectorMeasure μ p) (sectorMeasure μ k)
      (((permutationL2 μ σ).toContinuousLinearMap.rTensor (ProductL2 μ (Fin k))).completion
        ((spatialTensorEquiv (sectorMeasure μ p) (sectorMeasure μ k)).symm
          (regroupL2 μ p k f)))) = _
  rw [spatialTensorEquiv_firstBlockPermutation, LinearIsometryEquiv.apply_symm_apply,
    ← regroupL2_firstBlockPermutation, unregroupL2_regroupL2]

/-- The actual first-block projection tensors to the finite average of its
actual extended coordinate permutations on all complete vectors. -/
theorem fullTensorLift_symmetrize_formula (p k : ℕ)
    (f : ProductL2 μ (Fin (p + k))) :
    fullTensorLift μ (symmetrizeL2 (ι := Fin p) μ) k f =
      (Fintype.card (Equiv.Perm (Fin p)) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin p), permutationL2 μ (firstBlockPermutation p k σ) f := by
  change unregroupL2 μ p k
    (spatialTensorEquiv (sectorMeasure μ p) (sectorMeasure μ k)
      (((symmetrizeL2 (ι := Fin p) μ).rTensor (ProductL2 μ (Fin k))).completion
        ((spatialTensorEquiv (sectorMeasure μ p) (sectorMeasure μ k)).symm
          (regroupL2 μ p k f)))) = _
  rw [tensorSymmetrize_formula]
  simp only [map_smul, map_sum]
  apply congrArg (fun v : ProductL2 μ (Fin (p + k)) =>
    (Fintype.card (Equiv.Perm (Fin p)) : ℂ)⁻¹ • v)
  apply Finset.sum_congr rfl
  intro σ hσ
  exact fullTensorLift_permutationL2 μ p k σ f

/-- The full output projection absorbs the first-block output projection.
This is proved by reindexing actual permutations, including p=0 and k=0. -/
theorem symmetrizeL2_fullTensorLift_symmetrize (p k : ℕ)
    (f : ProductL2 μ (Fin (p + k))) :
    symmetrizeL2 μ (fullTensorLift μ (symmetrizeL2 (ι := Fin p) μ) k f) =
      symmetrizeL2 μ f := by
  have hc : (Fintype.card (Equiv.Perm (Fin p)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [fullTensorLift_symmetrize_formula, map_smul, map_sum]
  simp only [symmetrizeL2_permutationL2, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem completion_comp_apply
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (B : E →L[ℂ] F) (C : F →L[ℂ] G) (x : UniformSpace.Completion E) :
    (C ∘L B).completion x = C.completion (B.completion x) := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (C ∘L B).completion.continuous (C.completion.continuous.comp B.completion.continuous)) ?_
  intro a
  rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
    ContinuousLinearMap.completion_apply_coe]
  rfl

/-- The spatial complete tensor extension preserves actual operator composition. -/
theorem fullTensorLift_comp_apply {p q s : ℕ}
    (B : ProductL2 μ (Fin p) →L[ℂ] ProductL2 μ (Fin q))
    (C : ProductL2 μ (Fin q) →L[ℂ] ProductL2 μ (Fin s))
    (k : ℕ) (f : ProductL2 μ (Fin (p + k))) :
    fullTensorLift μ (C ∘L B) k f = fullTensorLift μ C k (fullTensorLift μ B k f) := by
  let z := (spatialTensorEquiv (sectorMeasure μ p) (sectorMeasure μ k)).symm (regroupL2 μ p k f)
  change unregroupL2 μ s k
    (spatialTensorEquiv (sectorMeasure μ s) (sectorMeasure μ k)
      (((C ∘L B).rTensor (ProductL2 μ (Fin k))).completion z)) =
    unregroupL2 μ s k
      (spatialTensorEquiv (sectorMeasure μ s) (sectorMeasure μ k)
        ((C.rTensor (ProductL2 μ (Fin k))).completion
          ((spatialTensorEquiv (sectorMeasure μ q) (sectorMeasure μ k)).symm
            (regroupL2 μ q k (unregroupL2 μ q k
              (spatialTensorEquiv (sectorMeasure μ q) (sectorMeasure μ k)
                ((B.rTensor (ProductL2 μ (Fin k))).completion z)))))))
  rw [regroupL2_unregroupL2, LinearIsometryEquiv.symm_apply_apply,
    ContinuousLinearMap.rTensor_comp, completion_comp_apply]

/-- Both source block symmetrizations disappear in their correct places:
input because the SAME vector is symmetric, output because the full output
symmetrizer absorbs it. No assertion about a raw kernel integral is assumed. -/
theorem full_output_symmetrize_absorbs_block_symmetrizations {p q : ℕ}
    (B : ProductL2 μ (Fin p) →L[ℂ] ProductL2 μ (Fin q)) (k : ℕ)
    (f : SymmetricSector μ (p + k)) :
    symmetrizeL2 μ
      (fullTensorLift μ
        (symmetrizeL2 (ι := Fin q) μ ∘L (B ∘L symmetrizeL2 (ι := Fin p) μ)) k
        (f : ProductL2 μ (Fin (p + k)))) =
      symmetrizeL2 μ (fullTensorLift μ B k (f : ProductL2 μ (Fin (p + k)))) := by
  rw [fullTensorLift_comp_apply, fullTensorLift_comp_apply,
    fullTensorLift_symmetrizer_on_symmetric, symmetrizeL2_fullTensorLift_symmetrize]

end LiebLiniger.FixedPeriod.Quantum
end
end Q1014Source3


/- Frozen original LiebLiniger.FixedPeriod.Quantum.CircleIntervalWickNaturality; dff01c98102a329032c99daf89591a8e556558c2c886329dbb288824ae963908 -/
section Q1014Source4

/-! Actual circle/interval naturality of the already constructed completed
Wick tensor maps. All measures are the original length measures. No kernel
coordinate-action, compression identity or desired naturality is a premise. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- Coordinatewise quotient projection respects the actual block concatenation,
including either empty coordinate block. -/
theorem intervalToCircleCoordinates_join (p k : ℕ)
    (z : (Fin p → ℝ) × (Fin k → ℝ)) :
    intervalToCircleCoordinates L (p + k) (joinCoordinates p k z) =
      joinCoordinates p k
        (intervalToCircleCoordinates L p z.1, intervalToCircleCoordinates L k z.2) := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j => simp only [intervalToCircleCoordinates, joinCoordinates_apply_sum, Sum.elim_inl]
  | inr j => simp only [intervalToCircleCoordinates, joinCoordinates_apply_sum, Sum.elim_inr]

private def groupedCircleToIntervalL2 (p k : ℕ) :
    Lp ℂ 2 ((sectorMeasure (volume : Measure (AddCircle L)) p).prod
      (sectorMeasure (volume : Measure (AddCircle L)) k)) →ₗᵢ[ℂ]
    Lp ℂ 2 ((sectorMeasure (transferIntervalMeasure L) p).prod
      (sectorMeasure (transferIntervalMeasure L) k)) :=
  Lp.compMeasurePreservingₗᵢ ℂ
    (Prod.map (intervalToCircleCoordinates L p) (intervalToCircleCoordinates L k))
    ((intervalToCircleCoordinates_measurePreserving L p).prod
      (intervalToCircleCoordinates_measurePreserving L k))

/-- Regrouping and the existing physical unitary are compatible as actual L²
pullbacks. No representative restriction to a fixed section is used. -/
theorem circleIntervalProductL2Equiv_regroup (p k : ℕ)
    (f : ProductL2 (volume : Measure (AddCircle L)) (Fin (p + k))) :
    regroupL2 (transferIntervalMeasure L) p k (circleIntervalProductL2Equiv L (p + k) f) =
      groupedCircleToIntervalL2 L p k (regroupL2 (volume : Measure (AddCircle L)) p k f) := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) =
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  have heq : intervalToCircleCoordinates L (p + k) ∘ joinCoordinates p k =
      joinCoordinates (X := AddCircle L) p k ∘
        Prod.map (intervalToCircleCoordinates L p) (intervalToCircleCoordinates L k) := by
    funext z
    exact intervalToCircleCoordinates_join L p k z
  simp only [heq]

private theorem groupedCircleToIntervalL2_separated (p k : ℕ)
    (f : ProductL2 (volume : Measure (AddCircle L)) (Fin p))
    (g : ProductL2 (volume : Measure (AddCircle L)) (Fin k)) :
    groupedCircleToIntervalL2 L p k
      (separatedL2 (sectorMeasure (volume : Measure (AddCircle L)) p)
        (sectorMeasure (volume : Measure (AddCircle L)) k) f g) =
      separatedL2 (sectorMeasure (transferIntervalMeasure L) p)
        (sectorMeasure (transferIntervalMeasure L) k)
        (circleIntervalProductL2Equiv L p f) (circleIntervalProductL2Equiv L k g) := by
  let ν := sectorMeasure (volume : Measure (AddCircle L)) p
  let τ := sectorMeasure (volume : Measure (AddCircle L)) k
  let ν' := sectorMeasure (transferIntervalMeasure L) p
  let τ' := sectorMeasure (transferIntervalMeasure L) k
  have hmp := (intervalToCircleCoordinates_measurePreserving L p).prod
    (intervalToCircleCoordinates_measurePreserving L k)
  have hp := hmp.quasiMeasurePreserving.ae_eq_comp (separatedL2_coeFn ν τ f g)
  have hf := (Measure.quasiMeasurePreserving_fst (μ := ν') (ν := τ')).ae_eq_comp
    (circleToIntervalProductL2_coeFn L p f)
  have hg := (Measure.quasiMeasurePreserving_snd (μ := ν') (ν := τ')).ae_eq_comp
    (circleToIntervalProductL2_coeFn L k g)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (separatedL2 ν τ f g) hmp, hp,
    separatedL2_coeFn ν' τ' (circleIntervalProductL2Equiv L p f)
      (circleIntervalProductL2Equiv L k g), hf, hg] with z hl hp hr hf hg
  dsimp only [Function.comp_apply, Prod.map] at hp hf hg
  change (groupedCircleToIntervalL2 L p k (separatedL2 ν τ f g)) z = _ at hl
  change (groupedCircleToIntervalL2 L p k (separatedL2 ν τ f g)) z = _
  rw [hl]
  dsimp only [Function.comp_apply, Prod.map]
  rw [hp, hr]
  change _ = (circleToIntervalProductL2 L p f) z.1 * (circleToIntervalProductL2 L k g) z.2
  rw [hf, hg]

/-- The genuine block product of arbitrary L² vectors transports factor by
factor. The factors need not be pure tensors or pointwise chosen functions. -/
theorem circleIntervalProductL2Equiv_unregroup_separated (p k : ℕ)
    (f : ProductL2 (volume : Measure (AddCircle L)) (Fin p))
    (g : ProductL2 (volume : Measure (AddCircle L)) (Fin k)) :
    circleIntervalProductL2Equiv L (p + k)
      (unregroupL2 (volume : Measure (AddCircle L)) p k
        (separatedL2 (sectorMeasure (volume : Measure (AddCircle L)) p)
          (sectorMeasure (volume : Measure (AddCircle L)) k) f g)) =
      unregroupL2 (transferIntervalMeasure L) p k
        (separatedL2 (sectorMeasure (transferIntervalMeasure L) p)
          (sectorMeasure (transferIntervalMeasure L) k)
          (circleIntervalProductL2Equiv L p f) (circleIntervalProductL2Equiv L k g)) := by
  apply (regroupL2 (transferIntervalMeasure L) p k).injective
  rw [circleIntervalProductL2Equiv_regroup, regroupL2_unregroupL2,
    groupedCircleToIntervalL2_separated, regroupL2_unregroupL2]

/-- Naturality on every completed product-L² vector, proved by completion and
algebraic tensor induction from the actual separated-kernel identity. -/
theorem circleIntervalProductL2Equiv_fullTensorLift {p q : ℕ}
    (B : ProductL2 (volume : Measure (AddCircle L)) (Fin p) →L[ℂ]
      ProductL2 (volume : Measure (AddCircle L)) (Fin q)) (k : ℕ)
    (f : ProductL2 (volume : Measure (AddCircle L)) (Fin (p + k))) :
    circleIntervalProductL2Equiv L (q + k)
      (fullTensorLift (volume : Measure (AddCircle L)) B k f) =
      fullTensorLift (transferIntervalMeasure L)
        ((circleIntervalProductL2Equiv L q).toLinearIsometry.toContinuousLinearMap ∘L B ∘L
          (circleIntervalProductL2Equiv L p).symm.toLinearIsometry.toContinuousLinearMap)
        k (circleIntervalProductL2Equiv L (p + k) f) := by
  let μ := (volume : Measure (AddCircle L))
  let B' := (circleIntervalProductL2Equiv L q).toLinearIsometry.toContinuousLinearMap ∘L B ∘L
    (circleIntervalProductL2Equiv L p).symm.toLinearIsometry.toContinuousLinearMap
  let U : UniformSpace.Completion (ProductL2 μ (Fin p) ⊗[ℂ] ProductL2 μ (Fin k)) →L[ℂ]
      ProductL2 μ (Fin (p + k)) :=
    (unregroupL2 μ p k).toContinuousLinearMap ∘L
      (spatialTensorEquiv (sectorMeasure μ p) (sectorMeasure μ k)).toLinearIsometry.toContinuousLinearMap
  let F := (circleIntervalProductL2Equiv L (q + k)).toLinearIsometry.toContinuousLinearMap ∘L
    fullTensorLift μ B k ∘L U
  let G := fullTensorLift (transferIntervalMeasure L) B' k ∘L
    (circleIntervalProductL2Equiv L (p + k)).toLinearIsometry.toContinuousLinearMap ∘L U
  have hFG : ∀ x, F x = G x := by
    intro x
    refine UniformSpace.Completion.induction_on x (isClosed_eq F.continuous G.continuous) ?_
    intro a
    induction a using TensorProduct.induction_on with
    | zero => simp only [UniformSpace.Completion.coe_zero, map_zero]
    | tmul a b =>
      simp only [F, G, U, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      rw [spatialTensorEquiv_tmul, fullTensorLift_separated,
        circleIntervalProductL2Equiv_unregroup_separated,
        circleIntervalProductL2Equiv_unregroup_separated, fullTensorLift_separated]
      simp only [B', ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply]
    | add a b ha hb =>
      simp only [UniformSpace.Completion.coe_add, map_add, ha, hb]
  let x := (spatialTensorEquiv (sectorMeasure μ p) (sectorMeasure μ k)).symm
    (regroupL2 μ p k f)
  have hU : U x = f := by
    simp only [U, x, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [LinearIsometryEquiv.apply_symm_apply, unregroupL2_regroupL2]
  simpa only [F, G, B', μ, ContinuousLinearMap.comp_apply, hU,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry] using hFG x

/-- Actual sector projection intertwines with the SAME physical unitary. -/
theorem circleIntervalSymmetricSectorEquiv_projection (n : ℕ)
    (f : ProductL2 (volume : Measure (AddCircle L)) (Fin n)) :
    circleIntervalSymmetricSectorEquiv L n
      (symmetricSectorProjection (volume : Measure (AddCircle L)) n f) =
      symmetricSectorProjection (transferIntervalMeasure L) n (circleIntervalProductL2Equiv L n f) := by
  apply Subtype.ext
  change circleToIntervalProductL2 L n (symmetrizeL2 (volume : Measure (AddCircle L)) f) =
    symmetrizeL2 (transferIntervalMeasure L) (circleToIntervalProductL2 L n f)
  exact circleToIntervalProductL2_symmetrize L n f

/-- Canonical extension by the actual orthogonal projection transports with no
change to the input or output symmetric-sector operator. -/
theorem circleIntervalProductL2Equiv_fullSectorExtension {p q : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (f : ProductL2 (volume : Measure (AddCircle L)) (Fin p)) :
    circleIntervalProductL2Equiv L q (fullSectorExtension (volume : Measure (AddCircle L)) A f) =
      fullSectorExtension (transferIntervalMeasure L)
        ((circleIntervalSymmetricSectorEquiv L q).toLinearIsometry.toContinuousLinearMap ∘L A ∘L
          (circleIntervalSymmetricSectorEquiv L p).symm.toLinearIsometry.toContinuousLinearMap)
        (circleIntervalProductL2Equiv L p f) := by
  change (circleIntervalSymmetricSectorEquiv L q
    (A (symmetricSectorProjection (volume : Measure (AddCircle L)) p f)) :
      ProductL2 (transferIntervalMeasure L) (Fin q)) = _
  change (circleIntervalSymmetricSectorEquiv L q
      (A (symmetricSectorProjection (volume : Measure (AddCircle L)) p f)) :
        ProductL2 (transferIntervalMeasure L) (Fin q)) =
    (circleIntervalSymmetricSectorEquiv L q
      (A ((circleIntervalSymmetricSectorEquiv L p).symm
        (symmetricSectorProjection (transferIntervalMeasure L) p
          (circleIntervalProductL2Equiv L p f)))) :
        ProductL2 (transferIntervalMeasure L) (Fin q))
  rw [show symmetricSectorProjection (transferIntervalMeasure L) p
      (circleIntervalProductL2Equiv L p f) =
    circleIntervalSymmetricSectorEquiv L p
      (symmetricSectorProjection (volume : Measure (AddCircle L)) p f) from
        (circleIntervalSymmetricSectorEquiv_projection L p f).symm]
  simp only [fullSectorExtension, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- Both the spectator extension and the actual full output projection commute
with the SAME circle/interval transport. -/
theorem circleIntervalSymmetricSectorEquiv_unscaledWickAdded {p q : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) (p + k)) :
    circleIntervalSymmetricSectorEquiv L (q + k)
      (unscaledWickAdded (volume : Measure (AddCircle L)) A k f) =
      unscaledWickAdded (transferIntervalMeasure L)
        ((circleIntervalSymmetricSectorEquiv L q).toLinearIsometry.toContinuousLinearMap ∘L A ∘L
          (circleIntervalSymmetricSectorEquiv L p).symm.toLinearIsometry.toContinuousLinearMap)
        k (circleIntervalSymmetricSectorEquiv L (p + k) f) := by
  let A' := (circleIntervalSymmetricSectorEquiv L q).toLinearIsometry.toContinuousLinearMap ∘L A ∘L
    (circleIntervalSymmetricSectorEquiv L p).symm.toLinearIsometry.toContinuousLinearMap
  have hB : (circleIntervalProductL2Equiv L q).toLinearIsometry.toContinuousLinearMap ∘L
      fullSectorExtension (volume : Measure (AddCircle L)) A ∘L
      (circleIntervalProductL2Equiv L p).symm.toLinearIsometry.toContinuousLinearMap =
      fullSectorExtension (transferIntervalMeasure L) A' := by
    apply ContinuousLinearMap.ext
    intro u
    change circleIntervalProductL2Equiv L q
        (fullSectorExtension (volume : Measure (AddCircle L)) A
          ((circleIntervalProductL2Equiv L p).symm u)) =
      fullSectorExtension (transferIntervalMeasure L) A' u
    simpa only [A', LinearIsometryEquiv.apply_symm_apply] using
      circleIntervalProductL2Equiv_fullSectorExtension L A ((circleIntervalProductL2Equiv L p).symm u)
  change circleIntervalSymmetricSectorEquiv L (q + k)
    (symmetricSectorProjection (volume : Measure (AddCircle L)) (q + k)
      (fullTensorLift (volume : Measure (AddCircle L))
        (fullSectorExtension (volume : Measure (AddCircle L)) A) k f)) = _
  rw [circleIntervalSymmetricSectorEquiv_projection,
    circleIntervalProductL2Equiv_fullTensorLift, hB]
  rfl

/-- The literal source Wick coefficient is unchanged, for every real epsilon;
no positivity restriction is introduced to prove an algebraic transport law. -/
theorem circleIntervalSymmetricSectorEquiv_wickSectorAdded (epsilon : ℝ) {p q : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) (p + k)) :
    circleIntervalSymmetricSectorEquiv L (q + k)
      (wickSectorAdded (volume : Measure (AddCircle L)) epsilon A k f) =
      wickSectorAdded (transferIntervalMeasure L) epsilon
        ((circleIntervalSymmetricSectorEquiv L q).toLinearIsometry.toContinuousLinearMap ∘L A ∘L
          (circleIntervalSymmetricSectorEquiv L p).symm.toLinearIsometry.toContinuousLinearMap)
        k (circleIntervalSymmetricSectorEquiv L (p + k) f) := by
  simp only [wickSectorAdded, ContinuousLinearMap.smul_apply, map_smul,
    circleIntervalSymmetricSectorEquiv_unscaledWickAdded]

/-- The existing exact sector-index cast is transported pointwise. -/
theorem circleIntervalSymmetricSectorEquiv_cast {m n : ℕ} (h : m = n)
    (f : SymmetricSector (volume : Measure (AddCircle L)) m) :
    circleIntervalSymmetricSectorEquiv L n (symmetricSectorCast (volume : Measure (AddCircle L)) h f) =
      symmetricSectorCast (transferIntervalMeasure L) h (circleIntervalSymmetricSectorEquiv L m f) := by
  subst n
  rfl

/-- Guarded finite-sector naturality includes n<p, where both operators are
literally zero, and all vacuum/zero-degree cases. -/
theorem circleIntervalSymmetricSectorEquiv_wickSectorMap (epsilon : ℝ) {p q : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (n : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) n) :
    circleIntervalSymmetricSectorEquiv L (n + q - p)
      (wickSectorMap (volume : Measure (AddCircle L)) epsilon A n f) =
      wickSectorMap (transferIntervalMeasure L) epsilon
        ((circleIntervalSymmetricSectorEquiv L q).toLinearIsometry.toContinuousLinearMap ∘L A ∘L
          (circleIntervalSymmetricSectorEquiv L p).symm.toLinearIsometry.toContinuousLinearMap)
        n (circleIntervalSymmetricSectorEquiv L n f) := by
  by_cases hn : p ≤ n
  · simp only [wickSectorMap, dif_pos hn, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [circleIntervalSymmetricSectorEquiv_cast,
      circleIntervalSymmetricSectorEquiv_wickSectorAdded,
      circleIntervalSymmetricSectorEquiv_cast]
  · simp only [wickSectorMap, dif_neg hn, ContinuousLinearMap.zero_apply, map_zero]

/-- Number-preserving Wick naturality on the actual symmetric sectors. -/
theorem circleIntervalSymmetricSectorEquiv_wickNumberMap (epsilon : ℝ) {r : ℕ}
    (A : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) r) (n : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) n) :
    circleIntervalSymmetricSectorEquiv L n
      (wickNumberMap (volume : Measure (AddCircle L)) epsilon A n f) =
      wickNumberMap (transferIntervalMeasure L) epsilon
        ((circleIntervalSymmetricSectorEquiv L r).toLinearIsometry.toContinuousLinearMap ∘L A ∘L
          (circleIntervalSymmetricSectorEquiv L r).symm.toLinearIsometry.toContinuousLinearMap)
        n (circleIntervalSymmetricSectorEquiv L n f) := by
  simp only [wickNumberMap, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [circleIntervalSymmetricSectorEquiv_cast,
    circleIntervalSymmetricSectorEquiv_wickSectorMap]

/-- The exact physical conjugation direction consumed by the transfer operator:
an actual interval coefficient B, transported to the circle by e_r inverse,
has the SAME Wick action after e_n, with no scale factor. -/
theorem circleInterval_wickNumberMap_isometricConjugate (epsilon : ℝ) {r : ℕ}
    (B : SymmetricSector (transferIntervalMeasure L) r →L[ℂ]
      SymmetricSector (transferIntervalMeasure L) r) (n : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) n) :
    circleIntervalSymmetricSectorEquiv L n
      (wickNumberMap (volume : Measure (AddCircle L)) epsilon
        (isometricConjugateOperator (circleIntervalSymmetricSectorEquiv L r) B) n f) =
      wickNumberMap (transferIntervalMeasure L) epsilon B n
        (circleIntervalSymmetricSectorEquiv L n f) := by
  have hB : (circleIntervalSymmetricSectorEquiv L r).toLinearIsometry.toContinuousLinearMap ∘L
      isometricConjugateOperator (circleIntervalSymmetricSectorEquiv L r) B ∘L
      (circleIntervalSymmetricSectorEquiv L r).symm.toLinearIsometry.toContinuousLinearMap = B := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.comp_apply, isometricConjugateOperator_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply]
  simpa only [hB] using
    circleIntervalSymmetricSectorEquiv_wickNumberMap L epsilon
      (isometricConjugateOperator (circleIntervalSymmetricSectorEquiv L r) B) n f

/-- Direct SAME-coefficient physical consumer: the previously constructed
circle transfer coefficient is the actual unitary conjugate of this exact
centered-interval coefficient. This is not an external transfer identity. -/
theorem circleInterval_wickNumberMap_transferCoefficient (epsilon : ℝ) (ζ : ℂ)
    (r n : ℕ) (f : SymmetricSector (volume : Measure (AddCircle L)) n) :
    circleIntervalSymmetricSectorEquiv L n
      (wickNumberMap (volume : Measure (AddCircle L)) epsilon
        (transferCoefficientOperator L ζ r) n f) =
      wickNumberMap (transferIntervalMeasure L) epsilon
        (transferCoefficientIntervalOperator (Fact.out : 0 < L).le ζ r) n
        (circleIntervalSymmetricSectorEquiv L n f) := by
  exact circleInterval_wickNumberMap_isometricConjugate L epsilon
    (transferCoefficientIntervalOperator (Fact.out : 0 < L).le ζ r) n f

end LiebLiniger.FixedPeriod.Quantum
end
end Q1014Source4


/- Frozen original LiebLiniger.FixedPeriod.Quantum.TransferCoefficientSplit; e79d2a35f831bbcef927be743c6ef01f1c412946396d4618f3bad3ed16e2e3f8 -/
section Q1014Source5

/-! The A/D pieces of the SAME actual transfer coefficient. Each piece is
constructed from the literal separately symmetrized source kernel, with the
same output projection and symmetric input inclusion as the existing combined
coefficient. Positive-degree splitting is proved by the existing raw-kernel
sum and Riesz linearity, after actual raw compression. Degree zero remains the
existing source scalar branch, separately split into its two free phases.
No coordinate-action, transfer-identification or linearity premise is added. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace LiebLiniger.FixedPeriod.Quantum

/-- The actual A piece on the complete symmetric interval sector. -/
def transferCoefficientIntervalAOperator {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    SymmetricSector (transferIntervalMeasure L) r →L[ℂ]
      SymmetricSector (transferIntervalMeasure L) r :=
  symmetricSectorProjection (transferIntervalMeasure L) r ∘L
    integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
      (symmetrizeKernelL2 (transferIntervalMeasure L) (transferKernelAL2 hL ζ r)) ∘L
    (symmetricSectorInclusion (transferIntervalMeasure L) r).toContinuousLinearMap

/-- The actual D piece with the identical input/output projection placement. -/
def transferCoefficientIntervalDOperator {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    SymmetricSector (transferIntervalMeasure L) r →L[ℂ]
      SymmetricSector (transferIntervalMeasure L) r :=
  symmetricSectorProjection (transferIntervalMeasure L) r ∘L
    integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
      (symmetrizeKernelL2 (transferIntervalMeasure L) (transferKernelDL2 hL ζ r)) ∘L
    (symmetricSectorInclusion (transferIntervalMeasure L) r).toContinuousLinearMap

/-- The literal A component equals compression of its SAME unsymmetrized kernel. -/
theorem transferCoefficientIntervalAOperator_eq_raw_compression
    {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    transferCoefficientIntervalAOperator hL ζ r =
      symmetricSectorProjection (transferIntervalMeasure L) r ∘L
        integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
          (transferKernelAL2 hL ζ r) ∘L
        (symmetricSectorInclusion (transferIntervalMeasure L) r).toContinuousLinearMap :=
  symmetrizedKernelSectorOperator_eq_raw_compression (transferIntervalMeasure L)
    (transferKernelAL2 hL ζ r)

/-- The D component has the same actual raw-compression characterization. -/
theorem transferCoefficientIntervalDOperator_eq_raw_compression
    {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    transferCoefficientIntervalDOperator hL ζ r =
      symmetricSectorProjection (transferIntervalMeasure L) r ∘L
        integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
          (transferKernelDL2 hL ζ r) ∘L
        (symmetricSectorInclusion (transferIntervalMeasure L) r).toContinuousLinearMap :=
  symmetrizedKernelSectorOperator_eq_raw_compression (transferIntervalMeasure L)
    (transferKernelDL2 hL ζ r)

/-- For every positive degree, the existing source coefficient is exactly the
sum of these two actual separately symmetrized sector operators. -/
theorem transferCoefficientIntervalOperator_eq_A_add_D
    {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) {r : ℕ} (hr : r ≠ 0) :
    transferCoefficientIntervalOperator hL ζ r =
      transferCoefficientIntervalAOperator hL ζ r +
        transferCoefficientIntervalDOperator hL ζ r := by
  rw [transferCoefficientIntervalOperator_eq_raw_kernel_compression,
    transferCoefficientIntervalAOperator_eq_raw_compression,
    transferCoefficientIntervalDOperator_eq_raw_compression,
    transferCoefficientRawKernelL2_eq_add hL ζ hr, integralKernelOperator_add]
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add]

section PhysicalCircle
variable (L : ℝ) [Fact (0 < L)]

/-- The SAME interval A operator on the actual mass-L circle sector. -/
def transferCoefficientAOperator (ζ : ℂ) (r : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) r :=
  isometricConjugateOperator (circleIntervalSymmetricSectorEquiv L r)
    (transferCoefficientIntervalAOperator (Fact.out : 0 < L).le ζ r)

/-- The SAME interval D operator, transported by the identical unscaled unitary. -/
def transferCoefficientDOperator (ζ : ℂ) (r : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) r :=
  isometricConjugateOperator (circleIntervalSymmetricSectorEquiv L r)
    (transferCoefficientIntervalDOperator (Fact.out : 0 < L).le ζ r)

/-- The actual pre-existing physical coefficient is exactly A+D; no alternative
coefficient family or changed measure is introduced for the coordinate formulas. -/
theorem transferCoefficientOperator_eq_A_add_D (ζ : ℂ) {r : ℕ} (hr : r ≠ 0) :
    transferCoefficientOperator L ζ r =
      transferCoefficientAOperator L ζ r + transferCoefficientDOperator L ζ r := by
  unfold transferCoefficientOperator transferCoefficientAOperator transferCoefficientDOperator
  rw [transferCoefficientIntervalOperator_eq_A_add_D _ ζ hr]
  apply ContinuousLinearMap.ext
  intro u
  simp only [isometricConjugateOperator_apply, ContinuousLinearMap.add_apply, map_add]

/-- Degree zero uses the existing scalar branch on every actual n-sector,
separately retaining its two free phases. It is not a positive-order integral. -/
theorem transferSectorCoefficient_zero_eq_freePhases (ε : ℝ) (ζ : ℂ) (n : ℕ) :
    transferSectorCoefficient L ε ζ n 0 =
      transferPhaseA L ζ 0 • ContinuousLinearMap.id ℂ _ +
        transferPhaseD L ζ 0 • ContinuousLinearMap.id ℂ _ := by
  rw [transferSectorCoefficient_zero, transferVacuumScalar_eq_freePhases]
  exact _root_.add_smul (transferPhaseA L ζ 0) (transferPhaseD L ζ 0)
    (ContinuousLinearMap.id ℂ (SymmetricSector (volume : Measure (AddCircle L)) n))

end PhysicalCircle
end LiebLiniger.FixedPeriod.Quantum
end
end Q1014Source5


/- Frozen original LiebLiniger.FixedPeriod.Quantum.CoordinateReplacementMeasure; 3c1c189dd310121b04c6180c0005ca2f250f6356b024cccd418fd6ca3172503f -/
section Q1014Source6

open MeasureTheory.Measure

/-! The first analytic boundary after Q1-013: selected-coordinate replacement
preserves null sets of wavefunctions under the actual joint product measure.
It is only quasi measure preserving. The unnormalized physical mass is never
silently changed to a probability measure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Replace the first r coordinates, retaining the actual spectator block. -/
def firstBlockCoordinateReplacement (r k : ℕ)
    (z : (Fin (r + k) → X) × (Fin r → X)) : Fin (r + k) → X :=
  joinCoordinates r k (z.2, ((joinCoordinates r k).symm z.1).2)

/-- The joinCoordinates realization is precisely the source concatenated tuple. -/
theorem joinCoordinates_eq_append (r k : ℕ)
    (a : Fin r → X) (b : Fin k → X) : joinCoordinates r k (a, b) = Fin.append a b := by
  funext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin k ≃ Fin (r + k)).surjective i
  cases j with
  | inl j => rw [joinCoordinates_apply_sum, Sum.elim_inl, finSumFinEquiv_apply_left, Fin.append_left]
  | inr j => rw [joinCoordinates_apply_sum, Sum.elim_inr, finSumFinEquiv_apply_right, Fin.append_right]

theorem joinCoordinates_symm_spectator (r k : ℕ) (x : Fin (r + k) → X) (j : Fin k) :
    ((joinCoordinates r k).symm x).2 j = x (Fin.natAdd r j) := by
  have h := congrArg (fun w : Fin (r + k) → X =>
    w ((finSumFinEquiv : Fin r ⊕ Fin k ≃ Fin (r + k)) (Sum.inr j)))
    ((joinCoordinates (X := X) r k).apply_symm_apply x)
  change joinCoordinates r k ((joinCoordinates r k).symm x)
    (finSumFinEquiv (Sum.inr j)) = x (Fin.natAdd r j) at h
  simpa only [joinCoordinates_apply_sum, Sum.elim_inr] using h

/-- Forgetting the old selected coordinates preserves null sets; no probability
normalization or false equality of pushforward measures is asserted. -/
theorem firstBlockCoordinateReplacement_quasiMeasurePreserving (r k : ℕ) :
    QuasiMeasurePreserving (firstBlockCoordinateReplacement (X := X) r k)
      ((sectorMeasure μ (r + k)).prod (sectorMeasure μ r)) (sectorMeasure μ (r + k)) := by
  have hs : QuasiMeasurePreserving
      (fun x : Fin (r + k) → X => ((joinCoordinates r k).symm x).2)
      (sectorMeasure μ (r + k)) (sectorMeasure μ k) :=
    (Measure.quasiMeasurePreserving_snd
      (μ := sectorMeasure μ r) (ν := sectorMeasure μ k)).comp
        ((joinCoordinates_measurePreserving μ r k).symm (joinCoordinates r k)).quasiMeasurePreserving
  have hp := MeasureTheory.QuasiMeasurePreserving.prodMap hs
    ((MeasurePreserving.id (sectorMeasure μ r)).quasiMeasurePreserving)
  exact (joinCoordinates_measurePreserving μ r k).quasiMeasurePreserving.comp
    (measurePreserving_swap.quasiMeasurePreserving.comp hp)

/-- Actual permutation/replacement relation, on every coordinate. -/
theorem selectedCoordinateReplacement_via_permutation (r k : ℕ)
    (σ : Equiv.Perm (Fin (r + k))) (x : Fin (r + k) → X) (y : Fin r → X) :
    selectedCoordinateReplacement (permutationSelectedEmbedding r k σ) x y =
      coordinatePermutation σ.symm
        (firstBlockCoordinateReplacement r k (coordinatePermutation σ x, y)) := by
  have ha := selectedCoordinateReplacement_comp_permutation r k σ x y
  have hb : firstBlockCoordinateReplacement r k (coordinatePermutation σ x, y) =
      Fin.append y (fun j : Fin k => x (σ (Fin.natAdd r j))) := by
    rw [firstBlockCoordinateReplacement, joinCoordinates_eq_append]
    congr 1
    funext j
    rw [joinCoordinates_symm_spectator]
    change coordinatePermutation σ x (Fin.natAdd r j) = x (σ (Fin.natAdd r j))
    exact coordinatePermutation_apply σ x (Fin.natAdd r j)
  funext j
  rw [coordinatePermutation_apply, hb]
  have h := congrFun ha (σ.symm j)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h

/-- Arbitrary selected injective families inherit genuine null-set preservation
from their extending output permutation. No statement about a particular target
integral or operator is used as an assumption. -/
theorem selectedCoordinateReplacement_quasiMeasurePreserving (r k : ℕ)
    (e : Fin r ↪ Fin (r + k)) :
    QuasiMeasurePreserving (fun z : (Fin (r + k) → X) × (Fin r → X) =>
      selectedCoordinateReplacement e z.1 z.2)
      ((sectorMeasure μ (r + k)).prod (sectorMeasure μ r)) (sectorMeasure μ (r + k)) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castAddEmb k : Fin r ↪ Fin (r + k)) e (Fin.castAddEmb k).injective e.injective
  have he : permutationSelectedEmbedding r k σ = e := by
    apply Function.Embedding.ext
    intro i
    exact hσ i
  have hp := (coordinatePermutation_measurePreserving μ σ).prod
    (MeasurePreserving.id (sectorMeasure μ r))
  have hq := (coordinatePermutation_measurePreserving μ σ.symm).quasiMeasurePreserving.comp
    ((firstBlockCoordinateReplacement_quasiMeasurePreserving μ r k).comp hp.quasiMeasurePreserving)
  have hfun : (fun z : (Fin (r + k) → X) × (Fin r → X) => selectedCoordinateReplacement e z.1 z.2) =
      coordinatePermutation σ.symm ∘ firstBlockCoordinateReplacement r k ∘
        Prod.map (coordinatePermutation σ) id := by
    funext z
    rw [← he]
    exact selectedCoordinateReplacement_via_permutation r k σ z.1 z.2
  rw [hfun]
  exact hq

/-- Hence changing an L² wavefunction on a null set changes its selected-slot
replacement only on a null set for the actual joint x/y product measure. -/
theorem selectedCoordinateReplacement_ae_eq {E : Type*} (r k : ℕ)
    (e : Fin r ↪ Fin (r + k)) {f g : (Fin (r + k) → X) → E}
    (hfg : f =ᵐ[sectorMeasure μ (r + k)] g) :
    (fun z : (Fin (r + k) → X) × (Fin r → X) => f (selectedCoordinateReplacement e z.1 z.2)) =ᵐ[
      (sectorMeasure μ (r + k)).prod (sectorMeasure μ r)]
    (fun z => g (selectedCoordinateReplacement e z.1 z.2)) :=
  (selectedCoordinateReplacement_quasiMeasurePreserving μ r k e).ae_eq_comp hfg

end LiebLiniger.FixedPeriod.Quantum
end
end Q1014Source6


/- Frozen original LiebLiniger.FixedPeriod.Quantum.TransferInputIntervals; 1baf0d3b1399e4f0119b6d803c22fd7f50e8896cbf41dcdb7285c308d36e4c63 -/
section Q1014Source7

/-! Literal input intervals of the positive-order A/D kernels. The source
increasing output chamber is restricted to the physical interval interior;
using it in an a.e. formula still requires the explicit endpoint-null proof.
No operator action or integrability statement is assumed here. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

/-- The first input is between alpha and x₀; every later input is between the
preceding selected output and the current selected output. -/
def transferAInputInterval (L : ℝ) {r : ℕ} (x : Fin (r + 1) → ℝ) : Fin (r + 1) → Set ℝ :=
  Fin.cases (Ioo (-L / 2) (x 0)) (fun j : Fin r => Ioo (x j.castSucc) (x j.succ))

@[simp] theorem transferAInputInterval_zero (L : ℝ) {r : ℕ} (x : Fin (r + 1) → ℝ) :
    transferAInputInterval L x 0 = Ioo (-L / 2) (x 0) := rfl

@[simp] theorem transferAInputInterval_succ (L : ℝ) {r : ℕ}
    (x : Fin (r + 1) → ℝ) (j : Fin r) :
    transferAInputInterval L x j.succ = Ioo (x j.castSucc) (x j.succ) := rfl

/-- The actual interlacing support is exactly the displayed independent input
intervals once the output tuple is in its source ordered interior chamber. -/
theorem transferOrderingA_iff_inputIntervals (L : ℝ) {r : ℕ}
    (x y : Fin (r + 1) → ℝ) (hx : StrictMono x)
    (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    (x, y) ∈ transferOrderingA L (r + 1) ↔
      ∀ i, y i ∈ transferAInputInterval L x i := by
  constructor
  · intro hz i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨(hz.1 0).1, (hz.1 0).2.1⟩
    · exact ⟨hz.2 j.castSucc j.succ (by change j.val < j.val + 1; omega),
        (hz.1 j.succ).2.1⟩
  · intro hy
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨(hy 0).1, (hy 0).2, (hxb 0).2⟩
      · exact ⟨(hxb j.castSucc).1.trans (hy j.succ).1,
          (hy j.succ).2, (hxb j.succ).2⟩
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hi
        exact False.elim (Fin.not_lt_zero i hi)
      · intro hi
        have hle : i ≤ j.castSucc := by
          change i.val ≤ j.val
          have hit : i.val < j.val + 1 := hi
          omega
        exact (hx.monotone hle).trans_lt (hy j.succ).1

/-- The last D input lies between x_last and beta; every earlier input is
between its selected output and the next selected output. -/
def transferDInputInterval (L : ℝ) {r : ℕ} (x : Fin (r + 1) → ℝ) : Fin (r + 1) → Set ℝ :=
  Fin.lastCases (Ioo (x (Fin.last r)) (L / 2))
    (fun j : Fin r => Ioo (x j.castSucc) (x j.succ))

@[simp] theorem transferDInputInterval_last (L : ℝ) {r : ℕ} (x : Fin (r + 1) → ℝ) :
    transferDInputInterval L x (Fin.last r) = Ioo (x (Fin.last r)) (L / 2) := by
  simp only [transferDInputInterval, Fin.lastCases_last]

@[simp] theorem transferDInputInterval_castSucc (L : ℝ) {r : ℕ}
    (x : Fin (r + 1) → ℝ) (j : Fin r) :
    transferDInputInterval L x j.castSucc = Ioo (x j.castSucc) (x j.succ) := by
  simp only [transferDInputInterval, Fin.lastCases_castSucc]

/-- The literal D interlacing support gives the source final-beta intervals. -/
theorem transferOrderingD_iff_inputIntervals (L : ℝ) {r : ℕ}
    (x y : Fin (r + 1) → ℝ) (hx : StrictMono x)
    (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    (x, y) ∈ transferOrderingD L (r + 1) ↔
      ∀ i, y i ∈ transferDInputInterval L x i := by
  constructor
  · intro hz i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [transferDInputInterval_last]
      exact ⟨(hz.1 (Fin.last r)).2.1, (hz.1 (Fin.last r)).2.2⟩
    · rw [transferDInputInterval_castSucc]
      exact ⟨(hz.1 j.castSucc).2.1,
        hz.2 j.castSucc j.succ (by change j.val < j.val + 1; omega)⟩
  · intro hy
    have hyLast : x (Fin.last r) < y (Fin.last r) ∧ y (Fin.last r) < L / 2 := by
      simpa only [transferDInputInterval_last, mem_Ioo] using hy (Fin.last r)
    have hyCast (j : Fin r) : x j.castSucc < y j.castSucc ∧ y j.castSucc < x j.succ := by
      simpa only [transferDInputInterval_castSucc, mem_Ioo] using hy j.castSucc
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact ⟨(hxb (Fin.last r)).1, hyLast.1, hyLast.2⟩
      · exact ⟨(hxb j.castSucc).1, (hyCast j).1,
          (hyCast j).2.trans (hxb j.succ).2⟩
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro hj
        exact False.elim (not_lt_of_ge (Fin.le_last j) hj)
      · intro hj
        have hle : i.succ ≤ j := by
          change i.val + 1 ≤ j.val
          have hit : i.val < j.val := hj
          omega
        exact (hyCast i).2.trans_le (hx.monotone hle)

/-- Physical interval endpoints form null sets; its a.e. coordinate lies in
its interior. This is proved for the actual unnormalized restricted volume. -/
theorem ae_transferInterval_mem_Ioo (L : ℝ) :
    ∀ᵐ t ∂transferIntervalMeasure L, t ∈ Ioo (-L / 2) (L / 2) := by
  have hα : ∀ᵐ t ∂volume.restrict (Icc (-L / 2) (L / 2)), t ≠ -L / 2 :=
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (-L / 2))
  have hβ : ∀ᵐ t ∂volume.restrict (Icc (-L / 2) (L / 2)), t ≠ L / 2 :=
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (L / 2))
  filter_upwards [ae_restrict_mem measurableSet_Icc, hα, hβ] with t ht hαt hβt
  exact ⟨lt_of_le_of_ne ht.1 hαt.symm, lt_of_le_of_ne ht.2 hβt⟩

/-- The whole physical finite product has every coordinate in the interval
interior almost everywhere, including the empty product. -/
theorem ae_transferCoordinates_mem_Ioo (L : ℝ) (n : ℕ) :
    ∀ᵐ x ∂transferCoordinateMeasure L n, ∀ i, x i ∈ Ioo (-L / 2) (L / 2) := by
  apply Filter.eventually_all.mpr
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => transferIntervalMeasure L) i).ae
    (ae_transferInterval_mem_Ioo L)

/-- No extra interior hypothesis remains in the physical a.e. A support identity. -/
theorem ae_transferOrderingA_iff_inputIntervals (L : ℝ) (r : ℕ) :
    ∀ᵐ x ∂transferCoordinateMeasure L (r + 1), StrictMono x →
      ∀ y : Fin (r + 1) → ℝ, (x, y) ∈ transferOrderingA L (r + 1) ↔
        ∀ i, y i ∈ transferAInputInterval L x i := by
  filter_upwards [ae_transferCoordinates_mem_Ioo L (r + 1)] with x hxb
  intro hx y
  exact transferOrderingA_iff_inputIntervals L x y hx hxb

/-- The physical a.e. D support identity uses exactly the source final-beta interval. -/
theorem ae_transferOrderingD_iff_inputIntervals (L : ℝ) (r : ℕ) :
    ∀ᵐ x ∂transferCoordinateMeasure L (r + 1), StrictMono x →
      ∀ y : Fin (r + 1) → ℝ, (x, y) ∈ transferOrderingD L (r + 1) ↔
        ∀ i, y i ∈ transferDInputInterval L x i := by
  filter_upwards [ae_transferCoordinates_mem_Ioo L (r + 1)] with x hxb
  intro hx y
  exact transferOrderingD_iff_inputIntervals L x y hx hxb

end LiebLiniger.FixedPeriod.Quantum
end
end Q1014Source7


/- Frozen original LiebLiniger.FixedPeriod.Quantum.TransferACoordinate; c66360fe5f81eda38d77f81acc79e70995137a57373459514109c4026a704b29 -/
section Q1014Source8

/-! The source A coordinate formula on the SAME actual physical Wick operator.
The increasing-subset coefficient comes from the actual finite fibers. The
completed kernel action, raw compression, projection absorption and physical
naturality are consumed as proved provider declarations, not hypotheses.
Author candidate; all imported new providers and this file require actual gates. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- The literal A integrand before output averaging. The selected input block
is replaced, and every spectator coordinate is retained. -/
def transferAFirstBlockIntegrand (L : ℝ) (ζ : ℂ) (r k : ℕ)
    (φ : (Fin (r + k) → ℝ) → ℂ) (x : Fin (r + k) → ℝ) (y : Fin r → ℝ) : ℂ :=
  transferKernelA L ζ r (((joinCoordinates r k).symm x).1, y) *
    φ (joinCoordinates r k (y, ((joinCoordinates r k).symm x).2))

/-- The exact increasing-subset sum with raw A kernel; no normalization is
inserted into its subset coefficient. -/
def transferASelectedIntegral (L : ℝ) (ζ : ℂ) (r k : ℕ)
    (φ : (Fin (r + k) → ℝ) → ℂ) (x : Fin (r + k) → ℝ) : ℂ :=
  ∑ s : Set.powersetCard (Fin (r + k)) r,
    ∫ y, transferKernelA L ζ r
      (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
      φ (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y)
      ∂transferCoordinateMeasure L r

private theorem joinCoordinates_symm_selected {X : Type*} [MeasurableSpace X] (r k : ℕ)
    (x : Fin (r + k) → X) (i : Fin r) :
    ((joinCoordinates r k).symm x).1 i = x (Fin.castAdd k i) := by
  have h := congrArg (fun z : Fin (r + k) → X => z (Fin.castAdd k i))
    ((joinCoordinates (X := X) r k).apply_symm_apply x)
  simpa only [← finSumFinEquiv_apply_left, joinCoordinates_apply_sum, Sum.elim_inl] using h

private theorem transferAFirstBlockIntegrand_permutation (L : ℝ) (ζ : ℂ) (r k : ℕ)
    (φ : (Fin (r + k) → ℝ) → ℂ) (σ : Equiv.Perm (Fin (r + k)))
    (x : Fin (r + k) → ℝ) (y : Fin r → ℝ) :
    transferAFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y =
      transferKernelA L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
        φ (Fin.append y (fun j => x (σ (Fin.natAdd r j)))) := by
  have hleft : ((joinCoordinates r k).symm (coordinatePermutation σ x)).1 =
      x ∘ permutationSelectedEmbedding r k σ := by
    funext i
    rw [joinCoordinates_symm_selected, coordinatePermutation_apply]
    rfl
  have hright : ((joinCoordinates r k).symm (coordinatePermutation σ x)).2 =
      fun j : Fin k => x (σ (Fin.natAdd r j)) := by
    funext j
    rw [joinCoordinates_symm_spectator, coordinatePermutation_apply]
  simp only [transferAFirstBlockIntegrand, hleft, hright, joinCoordinates_eq_append]

section IntervalAction
variable {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r k : ℕ)

/-- The input representative is the actual globally symmetric average of the
SAME completed interval-sector vector. -/
private def intervalAWavefunction
    (u : SymmetricSector (transferIntervalMeasure L) (r + k)) :
    (Fin (r + k) → ℝ) → ℂ :=
  symmetricSectorRepresentative (transferIntervalMeasure L) (r + k) u

/-- Genuine joint integrability and arbitrary-complete-input raw kernel
formula, before finite output averaging. All representative substitutions are
pulled back jointly; no fixed null-set slice is presumed valid. -/
private theorem transferAFirstBlock_actual
    (u : SymmetricSector (transferIntervalMeasure L) (r + k)) :
    Integrable (fun z => transferAFirstBlockIntegrand L ζ r k
        (intervalAWavefunction r k u) z.1 z.2)
      ((transferCoordinateMeasure L (r + k)).prod (transferCoordinateMeasure L r)) ∧
    fullTensorLift (transferIntervalMeasure L)
        (integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
          (transferKernelAL2 hL ζ r)) k (u : ProductL2 (transferIntervalMeasure L) (Fin (r + k)))
      =ᵐ[transferCoordinateMeasure L (r + k)]
        fun x => ∫ y, transferAFirstBlockIntegrand L ζ r k
          (intervalAWavefunction r k u) x y ∂transferCoordinateMeasure L r := by
  let μ := transferIntervalMeasure L
  let ν := transferCoordinateMeasure L r
  let τ := transferCoordinateMeasure L k
  let K := transferKernelAL2 hL ζ r
  let ψ := regroupL2 μ r k (u : ProductL2 μ (Fin (r + k)))
  let E := Prod.map (joinCoordinates (X := ℝ) r k).symm (id : (Fin r → ℝ) → (Fin r → ℝ))
  have hE : MeasurePreserving E ((transferCoordinateMeasure L (r + k)).prod ν)
      ((ν.prod τ).prod ν) :=
    (joinCoordinates_measurePreserving μ r k).symm.prod (MeasurePreserving.id ν)
  have hgroup : ψ =ᵐ[ν.prod τ] fun z => intervalAWavefunction r k u (joinCoordinates r k z) := by
    have hu := (joinCoordinates_measurePreserving μ r k).quasiMeasurePreserving.ae_eq_comp
      (symmetricSectorRepresentative_ae μ (r + k) u)
    filter_upwards [Lp.coeFn_compMeasurePreserving (u : ProductL2 μ (Fin (r + k)))
      (joinCoordinates_measurePreserving μ r k), hu] with z hz huz
    exact hz.trans huz.symm
  have hK : K =ᵐ[ν.prod ν] transferKernelA L ζ r :=
    MemLp.coeFn_toLp (memLp_transferKernelA hL ζ r)
  have hKjoint := ((Measure.quasiMeasurePreserving_fst (μ := ν.prod ν) (ν := τ)).comp
    (kernelTensorRegroup ν ν τ).quasiMeasurePreserving).ae_eq_comp hK
  have hψjoint := ((Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν.prod τ)).comp
    (((measurePreserving_prodAssoc ν ν τ).comp
      (kernelTensorRegroup ν ν τ)).quasiMeasurePreserving)).ae_eq_comp hgroup
  have hj : (fun z : ((Fin r → ℝ) × (Fin k → ℝ)) × (Fin r → ℝ) =>
      K (z.1.1, z.2) * ψ (z.2, z.1.2)) =ᵐ[(ν.prod τ).prod ν]
      fun z => transferAFirstBlockIntegrand L ζ r k (intervalAWavefunction r k u)
        (joinCoordinates r k z.1) z.2 := by
    filter_upwards [hKjoint, hψjoint] with z hzK hzψ
    dsimp only [Function.comp_apply] at hzK hzψ
    change ψ (z.2, z.1.2) = intervalAWavefunction r k u
      (joinCoordinates r k (z.2, z.1.2)) at hzψ
    simp only [transferAFirstBlockIntegrand, MeasurableEquiv.symm_apply_apply, hzK, hzψ]
  have hfull := hE.quasiMeasurePreserving.ae_eq_comp hj
  have hfullLiteral : (fun z : (Fin (r + k) → ℝ) × (Fin r → ℝ) =>
      K (((joinCoordinates r k).symm z.1).1, z.2) *
        ψ (z.2, ((joinCoordinates r k).symm z.1).2))
      =ᵐ[(transferCoordinateMeasure L (r + k)).prod ν]
      fun z => transferAFirstBlockIntegrand L ζ r k
        (intervalAWavefunction r k u) z.1 z.2 := by
    filter_upwards [hfull] with z hz
    change K (((joinCoordinates r k).symm z.1).1, z.2) *
        ψ (z.2, ((joinCoordinates r k).symm z.1).2) =
      transferAFirstBlockIntegrand L ζ r k (intervalAWavefunction r k u)
        (joinCoordinates r k ((joinCoordinates r k).symm z.1)) z.2 at hz
    simpa only [MeasurableEquiv.apply_symm_apply] using hz
  have hint := hE.integrable_comp_of_integrable
    (kernel_tensor_regrouped_integrable ν ν τ K ψ)
  have hraw : Integrable (fun z => transferAFirstBlockIntegrand L ζ r k
      (intervalAWavefunction r k u) z.1 z.2)
      ((transferCoordinateMeasure L (r + k)).prod ν) := by
    change Integrable (fun z : (Fin (r + k) → ℝ) × (Fin r → ℝ) =>
      K (((joinCoordinates r k).symm z.1).1, z.2) *
        ψ (z.2, ((joinCoordinates r k).symm z.1).2))
      ((transferCoordinateMeasure L (r + k)).prod ν) at hint
    exact hint.congr hfullLiteral
  refine ⟨hraw, ?_⟩
  let F := kernelSpatialTensorLift ν ν τ K ψ
  have hF := (joinCoordinates_measurePreserving μ r k).symm.quasiMeasurePreserving.ae_eq_comp
    (kernelSpatialTensorLift_coeFn ν ν τ K ψ)
  have hU := Lp.coeFn_compMeasurePreserving F (joinCoordinates_measurePreserving μ r k).symm
  have hj' : ∀ᵐ x ∂transferCoordinateMeasure L (r + k),
      (fun y => K (((joinCoordinates r k).symm x).1, y) *
        ψ (y, ((joinCoordinates r k).symm x).2)) =ᵐ[ν]
      fun y => transferAFirstBlockIntegrand L ζ r k (intervalAWavefunction r k u) x y := by
    exact Measure.ae_ae_of_ae_prod hfullLiteral
  filter_upwards [hF, hU, hj'] with x hFx hUx hx
  change (unregroupL2 μ r k F) x = _
  exact hUx.trans (hFx.trans (integral_congr_ae hx))

/-- Exact source number coefficient on n=r+k, with existing index casts
eliminated. This is an equality of the actual constructed maps. -/
private theorem wickNumberMap_added (ε : ℝ)
    (A : SymmetricSector (transferIntervalMeasure L) r →L[ℂ]
      SymmetricSector (transferIntervalMeasure L) r) :
    wickNumberMap (transferIntervalMeasure L) ε A (r + k) =
      ((ε ^ r * ((r + k).descFactorial r : ℝ) : ℝ) : ℂ) •
        unscaledWickAdded (transferIntervalMeasure L) A k := by
  let μ := transferIntervalMeasure L
  have hTwoCast {i j n : ℕ} (hij : i = j) (hjn : j = n)
      (v : SymmetricSector μ i) :
      (symmetricSectorCast μ hjn).toLinearIsometry.toContinuousLinearMap
        ((symmetricSectorCast μ hij).toLinearIsometry.toContinuousLinearMap v) =
      (symmetricSectorCast μ (hij.trans hjn)).toLinearIsometry.toContinuousLinearMap v := by
    cases hij
    cases hjn
    rfl
  have hTransport {i j : ℕ} (hij : i = j) (v : SymmetricSector μ (r + j)) :
      (symmetricSectorCast μ (congrArg (fun n => r + n) hij)).toLinearIsometry.toContinuousLinearMap
        (unscaledWickAdded μ A i
          ((symmetricSectorCast μ (congrArg (fun n => r + n) hij.symm)).toLinearIsometry.toContinuousLinearMap v)) =
      unscaledWickAdded μ A j v := by
    cases hij
    rfl
  have hn : r ≤ r + k := Nat.le_add_right r k
  have hsub : r + k - r = k := by omega
  have hpn : r + (r + k - r) = r + k := by omega
  have hCoefficient : LLFPSectorCandidate.wickCoefficient ε r r (r + (r + k - r)) =
      ε ^ r * ((r + k).descFactorial r : ℝ) := by
    rw [hpn]
    exact LLFPSectorCandidate.wickCoefficient_number ε r (r + k) hn
  apply ContinuousLinearMap.ext
  intro u
  unfold wickNumberMap wickSectorMap
  rw [dite_eq_left hn]
  simp only [ContinuousLinearMap.comp_apply, wickSectorAdded, smul_apply]
  rw [hCoefficient]
  simp only [map_smul]
  apply congrArg (fun v : SymmetricSector μ (r + k) =>
    (((ε ^ r * ((r + k).descFactorial r : ℝ) : ℝ) : ℂ) • v))
  rw [hTwoCast]
  change (symmetricSectorCast μ (congrArg (fun n => r + n) hsub)).toLinearIsometry.toContinuousLinearMap
      (unscaledWickAdded μ A (r + k - r)
        ((symmetricSectorCast μ (congrArg (fun n => r + n) hsub.symm)).toLinearIsometry.toContinuousLinearMap u)) =
    unscaledWickAdded μ A k u
  exact hTransport hsub u

/-- Raw compression and the actual output-block absorption remove both small
kernel averages in their correct positions, on the SAME symmetric input. -/
private theorem wickIntervalA_raw_output (ε : ℝ)
    (u : SymmetricSector (transferIntervalMeasure L) (r + k)) :
    (wickNumberMap (transferIntervalMeasure L) ε
      (transferCoefficientIntervalAOperator hL ζ r) (r + k) u :
        ProductL2 (transferIntervalMeasure L) (Fin (r + k))) =
      ((ε ^ r * ((r + k).descFactorial r : ℝ) : ℝ) : ℂ) •
        symmetrizeL2 (transferIntervalMeasure L)
          (fullTensorLift (transferIntervalMeasure L)
            (integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
              (transferKernelAL2 hL ζ r)) k
            (u : ProductL2 (transferIntervalMeasure L) (Fin (r + k)))) := by
  rw [wickNumberMap_added]
  change (((ε ^ r * ((r + k).descFactorial r : ℝ) : ℝ) : ℂ) •
    (unscaledWickAdded (transferIntervalMeasure L)
      (transferCoefficientIntervalAOperator hL ζ r) k u :
      ProductL2 (transferIntervalMeasure L) (Fin (r + k)))) = _
  apply congrArg (fun z : ProductL2 (transferIntervalMeasure L) (Fin (r + k)) =>
    (((ε ^ r * ((r + k).descFactorial r : ℝ) : ℝ) : ℂ) • z))
  change symmetrizeL2 (transferIntervalMeasure L)
    (fullTensorLift (transferIntervalMeasure L)
      (fullSectorExtension (transferIntervalMeasure L)
        (transferCoefficientIntervalAOperator hL ζ r)) k u) = _
  have hc := fullSectorExtension_symmetrizedKernel_eq_raw_compression
    (transferIntervalMeasure L) (transferKernelAL2 hL ζ r)
  change fullSectorExtension (transferIntervalMeasure L)
    (transferCoefficientIntervalAOperator hL ζ r) = _ at hc
  rw [hc]
  exact full_output_symmetrize_absorbs_block_symmetrizations (transferIntervalMeasure L)
    (integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
      (transferKernelAL2 hL ζ r)) k u

/-- The actual completed interval A Wick coefficient, with coefficient-one
increasing-subset integral and no residual factorial. -/
theorem wickIntervalA_coordinate_raw (ε : ℝ)
    (u : SymmetricSector (transferIntervalMeasure L) (r + k)) :
    ∀ᵐ x ∂transferCoordinateMeasure L (r + k), StrictMono x →
      (wickNumberMap (transferIntervalMeasure L) ε
        (transferCoefficientIntervalAOperator hL ζ r) (r + k) u :
          ProductL2 (transferIntervalMeasure L) (Fin (r + k))) x =
        (ε : ℂ) ^ r * transferASelectedIntegral L ζ r k (intervalAWavefunction r k u) x := by
  classical
  let μ := transferIntervalMeasure L
  let n := r + k
  let φ := intervalAWavefunction r k u
  let F := fullTensorLift μ
    (integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
      (transferKernelAL2 hL ζ r)) k (u : ProductL2 μ (Fin n))
  have ha := transferAFirstBlock_actual hL ζ r k u
  have hperm : ∀ σ : Equiv.Perm (Fin n),
      Integrable (fun z => transferAFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ z.1) z.2)
        ((transferCoordinateMeasure L n).prod (transferCoordinateMeasure L r)) := by
    intro σ
    exact ((coordinatePermutation_measurePreserving μ σ).prod
      (MeasurePreserving.id (transferCoordinateMeasure L r))).integrable_comp_of_integrable ha.1
  have hInt : ∀ᵐ x ∂transferCoordinateMeasure L n,
      ∀ σ : Equiv.Perm (Fin n), Integrable
        (fun y => transferAFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y)
        (transferCoordinateMeasure L r) := by
    apply Filter.eventually_all.mpr
    intro σ
    exact (hperm σ).prod_right_ae
  have hF : ∀ᵐ x ∂transferCoordinateMeasure L n, ∀ σ : Equiv.Perm (Fin n),
      F (coordinatePermutation σ x) =
        ∫ y, transferAFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y
          ∂transferCoordinateMeasure L r := by
    apply Filter.eventually_all.mpr
    intro σ
    exact (coordinatePermutation_measurePreserving μ σ).quasiMeasurePreserving.ae_eq_comp ha.2
  have hout := Lp.coeFn_smul
    (((ε ^ r * (n.descFactorial r : ℝ) : ℝ) : ℂ)) (symmetrizeL2 μ F)
  rw [← wickIntervalA_raw_output hL ζ r k ε u] at hout
  filter_upwards [hInt, hF, (rawSymmetricRepresentative_ae μ n F).symm, hout]
    with x hIx hFx hPx hOut
  intro hx
  have hsubset (s : Set.powersetCard (Fin n) r) : Integrable
      (fun y => transferKernelA L ζ r
        (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
        φ (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y))
      (transferCoordinateMeasure L r) := by
    let e := (s.val.orderEmbOfFin s.property).toEmbedding
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (Fin.castAddEmb k : Fin r ↪ Fin n) e (Fin.castAddEmb k).injective e.injective
    have he : permutationSelectedEmbedding r k σ = e := by
      apply Function.Embedding.ext
      intro i
      exact hσ i
    have ht : (fun y => transferAFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y) =
        fun y => transferKernelA L ζ r (x ∘ e, y) *
          φ (selectedCoordinateReplacement e x y) := by
      funext y
      rw [transferAFirstBlockIntegrand_permutation,
        symmetric_wavefunction_selected_replacement r k φ
          (fun τ z => symmetricSectorRepresentative_permutation μ n u τ z), he]
    exact ht ▸ hIx σ
  have hsum : ((n.descFactorial r : ℂ) •
      ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin n),
          ∫ y, transferAFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y
            ∂transferCoordinateMeasure L r)) = transferASelectedIntegral L ζ r k φ x := by
    calc
      _ = ∫ y, (n.descFactorial r : ℂ) •
          ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ •
            ∑ σ : Equiv.Perm (Fin n),
              transferAFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y)
            ∂transferCoordinateMeasure L r := by
        rw [integral_smul, integral_smul, integral_finsetSum _ (fun σ _ => hIx σ)]
      _ = ∫ y, ∑ s : Set.powersetCard (Fin n) r,
          transferKernelA L ζ r (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
            φ (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y)
            ∂transferCoordinateMeasure L r := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          simp_rw [transferAFirstBlockIntegrand_permutation]
          exact transferKernelA_symmetric_wavefunction_output_average L ζ r k φ
            (fun τ z => symmetricSectorRepresentative_permutation μ n u τ z) x hx y
      _ = _ := integral_finsetSum _ (fun s _ => hsubset s)
  dsimp only [Pi.smul_apply, smul_eq_mul] at hOut
  rw [hOut, hPx]
  unfold rawSymmetricRepresentative
  have heps : ((ε ^ r * (n.descFactorial r : ℝ) : ℝ) : ℂ) =
      (ε : ℂ) ^ r * (n.descFactorial r : ℂ) := by push_cast; rfl
  rw [heps, mul_assoc, ← hsum]
  congr 1
  simp only [smul_eq_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro σ hσ
  have hcoord : x ∘ σ = coordinatePermutation σ x := by
    funext i
    exact (coordinatePermutation_apply σ x i).symm
  rw [hcoord, hFx σ]
end IntervalAction

section PhysicalAction
variable (L : ℝ) [Fact (0 < L)]

/-- SAME physical circle coefficient: an actual A-only constituent of the
existing A+D transfer coefficient, transported by the approved mass-L unitary.
The conclusion is on the ordered chamber only, a.e., not global ordering. -/
theorem wickA_coordinate_raw (ε : ℝ) (ζ : ℂ) (r k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) (r + k)) :
    ∀ᵐ x ∂transferCoordinateMeasure L (r + k), StrictMono x →
      physicalTransferWavefunction L (r + k)
        (wickNumberMap (volume : Measure (AddCircle L)) ε
          (transferCoefficientAOperator L ζ r) (r + k) f) x =
      (ε : ℂ) ^ r * transferASelectedIntegral L ζ r k
        (physicalTransferWavefunction L (r + k) f) x := by
  let u := circleIntervalSymmetricSectorEquiv L (r + k) f
  have hn := circleInterval_wickNumberMap_isometricConjugate L ε
    (transferCoefficientIntervalAOperator (Fact.out : 0 < L).le ζ r) (r + k) f
  have hw := physicalTransferWavefunction_ae L (r + k)
    (wickNumberMap (volume : Measure (AddCircle L)) ε
      (transferCoefficientAOperator L ζ r) (r + k) f)
  rw [show transferCoefficientAOperator L ζ r =
    isometricConjugateOperator (circleIntervalSymmetricSectorEquiv L r)
      (transferCoefficientIntervalAOperator (Fact.out : 0 < L).le ζ r) from rfl, hn] at hw
  filter_upwards [hw, wickIntervalA_coordinate_raw (Fact.out : 0 < L).le ζ r k ε u]
    with x hx hxA
  intro hmono
  exact hx.trans (hxA hmono)
end PhysicalAction

section SuccessiveIntervals

/-- The literal positive-order A formula, as one integral over the product of
its independent successive intervals. The product Lebesgue measure is not
normalized. The single-input case s=0 is included. -/
def transferAIntervalFormula (L : ℝ) (ζ : ℂ) (s k : ℕ)
    (φ : (Fin ((s + 1) + k) → ℝ) → ℂ) (x : Fin ((s + 1) + k) → ℝ) : ℂ :=
  Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
    ∑ t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1),
      ∫ y in Set.pi Set.univ
          (transferAInputInterval L (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)),
        Complex.exp (Complex.I * ζ *
          ((∑ j, (x ((t.val.orderEmbOfFin t.property) j) - y j) : ℝ) : ℂ)) *
          φ (selectedCoordinateReplacement (t.val.orderEmbOfFin t.property).toEmbedding x y)
        ∂(Measure.pi fun _ : Fin (s + 1) => (volume : Measure ℝ))

private theorem restrict_transferAInputIntervals (L : ℝ) (s : ℕ)
    (x : Fin (s + 1) → ℝ) (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    (transferCoordinateMeasure L (s + 1)).restrict
        (Set.pi Set.univ (transferAInputInterval L x)) =
      (Measure.pi fun _ : Fin (s + 1) => (volume : Measure ℝ)).restrict
        (Set.pi Set.univ (transferAInputInterval L x)) := by
  have hs : Set.pi Set.univ (transferAInputInterval L x) ⊆
      Set.pi Set.univ (fun _ : Fin (s + 1) => Set.Icc (-L / 2) (L / 2)) := by
    intro y hy i hi
    refine Fin.cases ?_ (fun j => ?_) i
    · have hy0 : -L / 2 < y 0 ∧ y 0 < x 0 := hy 0 (Set.mem_univ 0)
      exact ⟨hy0.1.le, (hy0.2.trans (hxb 0).2).le⟩
    · have hyj : x j.castSucc < y j.succ ∧ y j.succ < x j.succ :=
        hy j.succ (Set.mem_univ j.succ)
      exact ⟨((hxb j.castSucc).1.trans hyj.1).le,
        (hyj.2.trans (hxb j.succ).2).le⟩
  change (Measure.pi fun _ : Fin (s + 1) =>
      (volume : Measure ℝ).restrict (Set.Icc (-L / 2) (L / 2))).restrict _ = _
  rw [← Measure.restrict_pi_pi, Measure.restrict_restrict_of_subset hs]

private theorem transferAIntegral_eq_intervals (L : ℝ) (ζ : ℂ) (s : ℕ)
    (x : Fin (s + 1) → ℝ) (hx : StrictMono x)
    (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) (g : (Fin (s + 1) → ℝ) → ℂ) :
    (∫ y, transferKernelA L ζ (s + 1) (x, y) * g y
        ∂transferCoordinateMeasure L (s + 1)) =
      Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
        ∫ y in Set.pi Set.univ (transferAInputInterval L x),
          Complex.exp (Complex.I * ζ * ((∑ j, (x j - y j) : ℝ) : ℂ)) * g y
          ∂(Measure.pi fun _ : Fin (s + 1) => (volume : Measure ℝ)) := by
  let B := Set.pi Set.univ (transferAInputInterval L x)
  let q := fun y : Fin (s + 1) → ℝ =>
    Complex.exp (Complex.I * ζ * ((∑ j, (x j - y j) : ℝ) : ℂ)) * g y
  have hB : MeasurableSet B := by
    apply MeasurableSet.univ_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurableSet_Ioo
    · exact measurableSet_Ioo
  have ht (y : Fin (s + 1) → ℝ) :
      transferKernelA L ζ (s + 1) (x, y) * g y =
        Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) * B.indicator q y := by
    have ho := transferOrderingA_iff_inputIntervals L x y hx hxb
    have hyiff : y ∈ B ↔ (x, y) ∈ transferOrderingA L (s + 1) := by
      simpa only [B, Set.mem_pi, Set.mem_univ, true_implies] using ho.symm
    by_cases hy : y ∈ B
    · have hz := hyiff.mp hy
      simp only [transferKernelA, Set.indicator_of_mem hz, Set.indicator_of_mem hy,
        transferPhaseA, transferDisplacement, q, mul_assoc]
    · have hz : (x, y) ∉ transferOrderingA L (s + 1) := fun hz => hy (hyiff.mpr hz)
      simp only [transferKernelA, Set.indicator_of_notMem hz, Set.indicator_of_notMem hy,
        zero_mul, mul_zero]
  calc
    _ = ∫ y, Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) * B.indicator q y
        ∂transferCoordinateMeasure L (s + 1) :=
      integral_congr_ae (Filter.Eventually.of_forall ht)
    _ = Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
        ∫ y in B, q y ∂transferCoordinateMeasure L (s + 1) := by
      rw [integral_const_mul, integral_indicator hB]
    _ = _ := by rw [restrict_transferAInputIntervals L s x hxb]

/-- All subset terms use the actual successive input intervals, with no hidden
factorial, endpoint or measure scale. This is a pointwise support rewrite after
the actual integrability proof in the Wick action theorem. -/
private theorem transferASelectedIntegral_eq_intervals (L : ℝ) (ζ : ℂ) (s k : ℕ)
    (φ : (Fin ((s + 1) + k) → ℝ) → ℂ) (x : Fin ((s + 1) + k) → ℝ)
    (hx : StrictMono x) (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    transferASelectedIntegral L ζ (s + 1) k φ x = transferAIntervalFormula L ζ s k φ x := by
  classical
  unfold transferASelectedIntegral transferAIntervalFormula
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  apply transferAIntegral_eq_intervals L ζ s
    (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
    (hx.comp (t.val.orderEmbOfFin t.property).strictMono)
    (fun i => hxb ((t.val.orderEmbOfFin t.property) i))

/-- Source positive-order A coordinate formula on the SAME physical coefficient.
The statement quantifies arbitrary completed symmetric input, and is a.e. on
the ordered chamber. The epsilon power, initial alpha endpoint, x-y phase,
subset coefficient one and unnormalized Lebesgue integrals are literal. -/
theorem wickA_coordinate_formula (L : ℝ) [Fact (0 < L)] (ε : ℝ) (ζ : ℂ) (s k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) ((s + 1) + k)) :
    ∀ᵐ x ∂transferCoordinateMeasure L ((s + 1) + k), StrictMono x →
      physicalTransferWavefunction L ((s + 1) + k)
        (wickNumberMap (volume : Measure (AddCircle L)) ε
          (transferCoefficientAOperator L ζ (s + 1)) ((s + 1) + k) f) x =
        (ε : ℂ) ^ (s + 1) * transferAIntervalFormula L ζ s k
          (physicalTransferWavefunction L ((s + 1) + k) f) x := by
  filter_upwards [wickA_coordinate_raw L ε ζ (s + 1) k f,
    ae_transferCoordinates_mem_Ioo L ((s + 1) + k)] with x hx hxb
  intro hmono
  exact (hx hmono).trans (congrArg (fun z : ℂ => (ε : ℂ) ^ (s + 1) * z)
    (transferASelectedIntegral_eq_intervals L ζ s k _ x hmono hxb))

end SuccessiveIntervals

section OrdinarySuccessiveIntegrals

/-- Literal successive ordinary oriented interval integrals. Empty input uses
the scalar empty tuple; no alternative function carrier is introduced. -/
def successiveOrdinaryIntervalIntegral : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) →
    ((Fin n → ℝ) → ℂ) → ℂ
  | 0, _, _, g => g Fin.elim0
  | n + 1, a, b, g => ∫ t in a 0..b 0,
      successiveOrdinaryIntervalIntegral n (fun i => a i.succ) (fun i => b i.succ)
        (fun y => g (Fin.cons t y))

/-- Actual convergence of every successive integration stage: the current
outer function is interval integrable, and the remaining stages exist for
a.e. first coordinate. This property is concluded from product integrability. -/
def SuccessiveIntervalIntegrable : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) →
    ((Fin n → ℝ) → ℂ) → Prop
  | 0, _, _, _ => True
  | n + 1, a, b, g =>
      IntervalIntegrable (fun t => successiveOrdinaryIntervalIntegral n
        (fun i => a i.succ) (fun i => b i.succ) (fun y => g (Fin.cons t y))) volume (a 0) (b 0) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioo (a 0) (b 0)),
        SuccessiveIntervalIntegrable n (fun i => a i.succ) (fun i => b i.succ)
          (fun y => g (Fin.cons t y))

/-- Genuine recursive Fubini for an arbitrary, possibly nonseparated integrand.
Actual AE sections and outer integrability are earned BEFORE each integral
identity. Ordered endpoints and null singleton endpoints justify Ioo→ordinary
interval integration without any endpoint value assumption. -/
theorem successiveOrdinaryIntervalIntegral_fubini (n : ℕ)
    (a b : Fin n → ℝ) (g : (Fin n → ℝ) → ℂ)
    (hab : ∀ i, a i ≤ b i)
    (hg : Integrable g (Measure.pi fun i => (volume : Measure ℝ).restrict (Set.Ioo (a i) (b i)))) :
    SuccessiveIntervalIntegrable n a b g ∧
      successiveOrdinaryIntervalIntegral n a b g =
        ∫ y, g y ∂(Measure.pi fun i => (volume : Measure ℝ).restrict (Set.Ioo (a i) (b i))) := by
  induction n with
  | zero =>
    refine ⟨trivial, ?_⟩
    have hc : g = fun _ : Fin 0 → ℝ => g Fin.elim0 := by
      funext x
      exact congrArg g (Subsingleton.elim x Fin.elim0)
    change g Fin.elim0 = _
    rw [hc, integral_const]
    simp only [measureReal_def, Measure.pi_empty_univ, ENNReal.toReal_one, one_smul]
  | succ n ih =>
    let μ : Fin (n + 1) → Measure ℝ := fun i => volume.restrict (Set.Ioo (a i) (b i))
    let a' : Fin n → ℝ := fun i => a i.succ
    let b' : Fin n → ℝ := fun i => b i.succ
    have hp := (measurePreserving_piFinSuccAbove μ (0 : Fin (n + 1))).symm
    have hpair : Integrable (fun z : ℝ × (Fin n → ℝ) => g (Fin.cons z.1 z.2))
        ((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) := by
      have hComp := hp.integrable_comp_of_integrable hg
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero, Fin.zero_succAbove, Equiv.coe_fn_mk, cast_eq] at hComp
      apply hComp.congr
      exact Filter.Eventually.of_forall (fun z => rfl)
    have hsections := hpair.prod_right_ae
    have hrec : ∀ᵐ t ∂μ 0,
        SuccessiveIntervalIntegrable n a' b' (fun y => g (Fin.cons t y)) ∧
        successiveOrdinaryIntervalIntegral n a' b' (fun y => g (Fin.cons t y)) =
          ∫ y, g (Fin.cons t y) ∂(Measure.pi fun i : Fin n => μ i.succ) := by
      filter_upwards [hsections] with t ht
      exact ih a' b' (fun y => g (Fin.cons t y)) (fun i => hab i.succ) ht
    have hout : Integrable (fun t => successiveOrdinaryIntervalIntegral n a' b'
        (fun y => g (Fin.cons t y))) (μ 0) :=
      hpair.integral_prod_left.congr (hrec.mono (fun t ht => ht.2.symm))
    have hordinary : IntervalIntegrable (fun t => successiveOrdinaryIntervalIntegral n a' b'
        (fun y => g (Fin.cons t y))) volume (a 0) (b 0) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (hab 0)).mpr hout
    refine ⟨⟨hordinary, hrec.mono (fun t ht => ht.1)⟩, ?_⟩
    change (∫ t in a 0..b 0, successiveOrdinaryIntervalIntegral n a' b'
      (fun y => g (Fin.cons t y))) = _
    calc
      _ = ∫ t in Set.Ioo (a 0) (b 0), successiveOrdinaryIntervalIntegral n a' b'
          (fun y => g (Fin.cons t y)) := by
        rw [intervalIntegral.integral_of_le (hab 0), integral_Ioc_eq_integral_Ioo]
      _ = ∫ t, ∫ y, g (Fin.cons t y)
          ∂(Measure.pi fun i : Fin n => μ i.succ) ∂μ 0 :=
        integral_congr_ae (hrec.mono (fun t ht => ht.2))
      _ = ∫ z : ℝ × (Fin n → ℝ), g (Fin.cons z.1 z.2)
          ∂((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) :=
        (integral_prod _ hpair).symm
      _ = _ := by
        simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.insertNth_zero, Fin.zero_succAbove, Equiv.coe_fn_mk, cast_eq,
          Function.comp_apply] using hp.integral_comp' g

/-- Actual lower endpoints of the source A intervals: alpha first, then the
previous selected output. Upper endpoints are the selected outputs themselves. -/
def transferAInputLower (L : ℝ) {s : ℕ} (x : Fin (s + 1) → ℝ) : Fin (s + 1) → ℝ :=
  Fin.cases (-L / 2) (fun j => x j.castSucc)

private theorem transferAInputInterval_eq_lower (L : ℝ) {s : ℕ}
    (x : Fin (s + 1) → ℝ) : transferAInputInterval L x =
      fun i => Set.Ioo (transferAInputLower L x i) (x i) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem transferAInputLower_le (L : ℝ) {s : ℕ} (x : Fin (s + 1) → ℝ)
    (hx : StrictMono x) (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    ∀ i, transferAInputLower L x i ≤ x i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (hxb 0).1.le
  · exact (hx (show j.castSucc < j.succ by change j.val < j.val + 1; omega)).le

/-- Every actual selected raw A integrand is integrable a.e. in the output.
This extracts the convergence fact used inside the earlier action proof, so
it can be consumed explicitly by the ordinary-interval Fubini characterization. -/
theorem transferA_selected_integrable_ae {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r k : ℕ)
    (u : SymmetricSector (transferIntervalMeasure L) (r + k)) :
    ∀ᵐ x ∂transferCoordinateMeasure L (r + k),
      ∀ t : Set.powersetCard (Fin (r + k)) r, Integrable
        (fun y => transferKernelA L ζ r (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding, y) *
          symmetricSectorRepresentative (transferIntervalMeasure L) (r + k) u
            (selectedCoordinateReplacement (t.val.orderEmbOfFin t.property).toEmbedding x y))
        (transferCoordinateMeasure L r) := by
  classical
  let μ := transferIntervalMeasure L
  let φ := intervalAWavefunction r k u
  have hactual := (transferAFirstBlock_actual hL ζ r k u).1
  have hs : ∀ᵐ x ∂transferCoordinateMeasure L (r + k),
      ∀ σ : Equiv.Perm (Fin (r + k)), Integrable
        (fun y => transferAFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y)
        (transferCoordinateMeasure L r) := by
    apply Filter.eventually_all.mpr
    intro σ
    exact (((coordinatePermutation_measurePreserving μ σ).prod
      (MeasurePreserving.id (transferCoordinateMeasure L r))).integrable_comp_of_integrable hactual).prod_right_ae
  filter_upwards [hs] with x hx
  intro t
  let e := (t.val.orderEmbOfFin t.property).toEmbedding
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castAddEmb k : Fin r ↪ Fin (r + k)) e (Fin.castAddEmb k).injective e.injective
  have he : permutationSelectedEmbedding r k σ = e := by
    apply Function.Embedding.ext
    intro i
    exact hσ i
  have ht : (fun y => transferAFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y) =
      fun y => transferKernelA L ζ r (x ∘ e, y) * φ (selectedCoordinateReplacement e x y) := by
    funext y
    rw [transferAFirstBlockIntegrand_permutation,
      symmetric_wavefunction_selected_replacement r k φ
        (fun τ z => symmetricSectorRepresentative_permutation μ (r + k) u τ z), he]
  exact ht ▸ hx σ

/-- The actual positive-order subset phase/wavefunction, before the free phase. -/
def transferASelectedPhaseIntegrand (L : ℝ) (ζ : ℂ) {r n : ℕ}
    (φ : (Fin n → ℝ) → ℂ) (e : Fin r ↪ Fin n) (x : Fin n → ℝ) (y : Fin r → ℝ) : ℂ :=
  Complex.exp (Complex.I * ζ * ((∑ j, (x (e j) - y j) : ℝ) : ℂ)) *
    φ (selectedCoordinateReplacement e x y)

private theorem transferA_phase_integrableOn {L : ℝ} (ζ : ℂ) (s : ℕ)
    {n : ℕ} (φ : (Fin n → ℝ) → ℂ) (e : Fin (s + 1) ↪ Fin n) (x : Fin n → ℝ)
    (hx : StrictMono (x ∘ e))
    (hxb : ∀ i, -L / 2 < x (e i) ∧ x (e i) < L / 2)
    (hi : Integrable (fun y => transferKernelA L ζ (s + 1) (x ∘ e, y) *
        φ (selectedCoordinateReplacement e x y)) (transferCoordinateMeasure L (s + 1))) :
    Integrable (transferASelectedPhaseIntegrand L ζ φ e x)
      (Measure.pi fun i : Fin (s + 1) => (volume : Measure ℝ).restrict
        (Set.Ioo (transferAInputLower L (x ∘ e) i) (x (e i)))) := by
  let B := Set.pi Set.univ (transferAInputInterval L (x ∘ e))
  let C := Complex.exp (-Complex.I * ζ * (L : ℂ) / 2)
  let q := transferASelectedPhaseIntegrand L ζ φ e x
  have hB : MeasurableSet B := by
    dsimp only [B]
    rw [transferAInputInterval_eq_lower]
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have heq : (fun y => transferKernelA L ζ (s + 1) (x ∘ e, y) *
      φ (selectedCoordinateReplacement e x y)) = fun y => C * B.indicator q y := by
    funext y
    have ho := transferOrderingA_iff_inputIntervals L (x ∘ e) y hx hxb
    have hyiff : y ∈ B ↔ (x ∘ e, y) ∈ transferOrderingA L (s + 1) := by
      simpa only [B, Set.mem_pi, Set.mem_univ, true_implies] using ho.symm
    by_cases hy : y ∈ B
    · have hz := hyiff.mp hy
      simp only [transferKernelA, Set.indicator_of_mem hz, Set.indicator_of_mem hy,
        transferPhaseA, transferDisplacement, C, q, transferASelectedPhaseIntegrand,
        Function.comp_apply, mul_assoc]
    · have hz : (x ∘ e, y) ∉ transferOrderingA L (s + 1) := fun hz => hy (hyiff.mpr hz)
      simp only [transferKernelA, Set.indicator_of_notMem hz, Set.indicator_of_notMem hy,
        zero_mul, mul_zero]
  have hmult : Integrable (fun y => C * B.indicator q y) (transferCoordinateMeasure L (s + 1)) :=
    heq ▸ hi
  have hq : Integrable (B.indicator q) (transferCoordinateMeasure L (s + 1)) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _)) _).mp hmult
  have hqB := (integrable_indicator_iff hB).mp hq
  change Integrable q ((transferCoordinateMeasure L (s + 1)).restrict B) at hqB
  rw [restrict_transferAInputIntervals L s (x ∘ e) hxb] at hqB
  change Integrable q ((Measure.pi fun _ : Fin (s + 1) => (volume : Measure ℝ)).restrict B) at hqB
  dsimp only [B] at hqB
  rw [transferAInputInterval_eq_lower, Measure.restrict_pi_pi] at hqB
  exact hqB

/-- The literal manuscript A formula written with successive ordinary interval
integrals, in the source order alpha→first selected output→next selected output. -/
def transferAOrdinaryFormula (L : ℝ) (ζ : ℂ) (s k : ℕ)
    (φ : (Fin ((s + 1) + k) → ℝ) → ℂ) (x : Fin ((s + 1) + k) → ℝ) : ℂ :=
  Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
    ∑ t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1),
      successiveOrdinaryIntervalIntegral (s + 1)
        (transferAInputLower L (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
        (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
        (transferASelectedPhaseIntegrand L ζ φ (t.val.orderEmbOfFin t.property).toEmbedding x)

/-- For the SAME physical input, actual restricted-product convergence,
all-stage successive convergence and the exact product→ordinary characterization
hold a.e. on the source ordered chamber. No separated-product assumption. -/
theorem transferA_ordinary_integrability_characterization (L : ℝ) [Fact (0 < L)]
    (ζ : ℂ) (s k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) ((s + 1) + k)) :
    ∀ᵐ x ∂transferCoordinateMeasure L ((s + 1) + k), StrictMono x →
      (∀ t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1),
        Integrable (transferASelectedPhaseIntegrand L ζ
          (physicalTransferWavefunction L ((s + 1) + k) f)
          (t.val.orderEmbOfFin t.property).toEmbedding x)
          (Measure.pi fun i : Fin (s + 1) => (volume : Measure ℝ).restrict
            (Set.Ioo (transferAInputLower L (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i)
              (x ((t.val.orderEmbOfFin t.property) i)))) ∧
        SuccessiveIntervalIntegrable (s + 1)
          (transferAInputLower L (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
          (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
          (transferASelectedPhaseIntegrand L ζ (physicalTransferWavefunction L ((s + 1) + k) f)
            (t.val.orderEmbOfFin t.property).toEmbedding x)) ∧
      transferAIntervalFormula L ζ s k (physicalTransferWavefunction L ((s + 1) + k) f) x =
        transferAOrdinaryFormula L ζ s k (physicalTransferWavefunction L ((s + 1) + k) f) x := by
  let u := circleIntervalSymmetricSectorEquiv L ((s + 1) + k) f
  filter_upwards [transferA_selected_integrable_ae (Fact.out : 0 < L).le ζ (s + 1) k u,
    ae_transferCoordinates_mem_Ioo L ((s + 1) + k)] with x hxI hxb
  intro hmono
  have ht (t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1)) :=
    transferA_phase_integrableOn ζ s (physicalTransferWavefunction L ((s + 1) + k) f)
      (t.val.orderEmbOfFin t.property).toEmbedding x
      (hmono.comp (t.val.orderEmbOfFin t.property).strictMono)
      (fun i => hxb ((t.val.orderEmbOfFin t.property) i)) (hxI t)
  have hF (t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1)) :=
    successiveOrdinaryIntervalIntegral_fubini (s + 1)
      (transferAInputLower L (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
      (transferASelectedPhaseIntegrand L ζ (physicalTransferWavefunction L ((s + 1) + k) f)
        (t.val.orderEmbOfFin t.property).toEmbedding x)
      (transferAInputLower_le L _ (hmono.comp (t.val.orderEmbOfFin t.property).strictMono)
        (fun i => hxb ((t.val.orderEmbOfFin t.property) i))) (ht t)
  refine ⟨fun t => ⟨ht t, (hF t).1⟩, ?_⟩
  unfold transferAIntervalFormula transferAOrdinaryFormula
  congr 1
  apply Finset.sum_congr rfl
  intro t htm
  change (∫ y, transferASelectedPhaseIntegrand L ζ
      (physicalTransferWavefunction L ((s + 1) + k) f)
      (t.val.orderEmbOfFin t.property).toEmbedding x y
      ∂((Measure.pi fun _ : Fin (s + 1) => (volume : Measure ℝ)).restrict
        (Set.pi Set.univ (transferAInputInterval L
          (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))))) = _
  rw [transferAInputInterval_eq_lower, Measure.restrict_pi_pi]
  exact (hF t).2.symm

/-- Final source ordinary-interval A action on the SAME physical coefficient.
All convergence/section/Fubini facts are concluded separately above and consumed
here; no external quantum transfer identification is assumed. -/
theorem wickA_coordinate_formula_successive (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (ζ : ℂ) (s k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) ((s + 1) + k)) :
    ∀ᵐ x ∂transferCoordinateMeasure L ((s + 1) + k), StrictMono x →
      physicalTransferWavefunction L ((s + 1) + k)
        (wickNumberMap (volume : Measure (AddCircle L)) ε
          (transferCoefficientAOperator L ζ (s + 1)) ((s + 1) + k) f) x =
        (ε : ℂ) ^ (s + 1) * transferAOrdinaryFormula L ζ s k
          (physicalTransferWavefunction L ((s + 1) + k) f) x := by
  filter_upwards [wickA_coordinate_formula L ε ζ s k f,
    transferA_ordinary_integrability_characterization L ζ s k f] with x hx hF
  intro hmono
  exact (hx hmono).trans (congrArg (fun z : ℂ => (ε : ℂ) ^ (s + 1) * z) (hF hmono).2)
end OrdinarySuccessiveIntegrals
end LiebLiniger.FixedPeriod.Quantum
end
end Q1014Source8
