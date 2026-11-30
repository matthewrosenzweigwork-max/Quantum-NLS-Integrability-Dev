import NlsGge.Signed.PhysicalPeriodSymbols
import NlsGge.Signed.PhysicalPeriodIdentities
import NlsGge.Signed.PhysicalPeriodPartitionsUnit
import NlsGge.Measure.FiniteGaussian

/-! Fourier synthesis, full energy and ordinary planar Gaussian transport. -/
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff ENNReal
noncomputable section
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe
open NlsGge.Hierarchy.Positive NlsGge.HierarchyRiccati.Core

/-- The literal unit Fourier synthesis agrees with the retained real representative. -/
theorem planeField_one_eq (N : ℕ) (z : Plane N) :
    planeField 1 N z = NlsGge.Pilot.planeReal N z := by
  funext x
  rw [CP7PhysicalPeriodProbe.planeField, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul,
    planeReal_apply_exp38]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  simp only [physicalFrequency, div_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mode, NlsGge.Pilot.modeIndex]
  push_cast
  ring

/-- The exact physical-to-unit Fourier change, including its amplitude. -/
theorem planeField_unit_scaling (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Plane N) (y : ℝ) :
    planeField 1 N ((Real.sqrt L) • z) y = (L : ℂ) * planeField L N z (L * y) := by
  have hs : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
  have hs2 : (Real.sqrt L : ℂ) ^ 2 = (L : ℂ) := by
    exact_mod_cast Real.sq_sqrt hL.le
  have hphase (i : Fin (2 * N + 1)) : physicalFrequency L (mode N i) * (L * y) =
      physicalFrequency 1 (mode N i) * y := by
    unfold physicalFrequency
    field_simp
  simp only [CP7PhysicalPeriodProbe.planeField, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul,
    Pi.smul_apply, Complex.real_smul, hphase]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  have hc : (L : ℂ) * (Real.sqrt L : ℂ)⁻¹ = (Real.sqrt L : ℂ) := by
    rw [← hs2, sq, mul_assoc, mul_inv_cancel₀ hs, mul_one]
  rw [← mul_assoc, hc]

/-- Smoothness and physical periodicity follow from the explicit inverse rescaling. -/
def planeSmooth (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Plane N) : SmoothPeriodic L :=
  periodPhysicalize L hL
    ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff
      (NlsGge.Pilot.planeReal N ((Real.sqrt L) • z)) (planeReal_smooth38 N _),
      NlsGge.Pilot.planeReal_periodic N _⟩

theorem planeSmooth_toFun (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Plane N) :
    (planeSmooth L hL N z).val.toFun = planeField L N z := by
  funext x
  change (L : ℂ)⁻¹ * NlsGge.Pilot.planeReal N ((Real.sqrt L) • z) (x / L) = _
  rw [← planeField_one_eq, planeField_unit_scaling L hL,
    mul_div_cancel₀ x hL.ne', inv_mul_cancel_left₀ (show (L : ℂ) ≠ 0 by exact_mod_cast hL.ne')]

theorem plane_charge_unit_scaling (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Plane N) (j : ℕ) :
    periodCharge j 1 (planeField 1 N ((Real.sqrt L) • z)) =
      L ^ (2 * j + 1) * periodCharge j L (planeField L N z) := by
  have h := (periodCharge_unit_scaling L hL (planeSmooth L hL N z).val.toFun
    (smoothPeriodic_contDiff L _) j).2.2
  rw [planeSmooth_toFun] at h
  have he : (fun y => (L : ℂ) * planeField L N z (L * y)) =
      planeField 1 N ((Real.sqrt L) • z) := funext (fun y => (planeField_unit_scaling L hL N z y).symm)
  rwa [he] at h

theorem plane_energy_term_scaling (L : ℝ) (hL : 0 < L) (β : ℕ → ℝ)
    (N : ℕ) (z : Plane N) (j : ℕ) :
    scaledCoefficients L β j * periodCharge j 1 (planeField 1 N ((Real.sqrt L) • z)) =
      β j * periodCharge j L (planeField L N z) := by
  rw [plane_charge_unit_scaling L hL, scaledCoefficients]
  field_simp

/-- A finite polynomial stays finite after the exact coefficient rescaling. -/
def scaledPolynomial (L : ℝ) (P : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  Finsupp.onFinset P.support (fun j => P j / L ^ (2 * j + 1)) (fun j hj => by
    by_contra h
    simp [Finsupp.notMem_support_iff.mp h] at hj)

@[simp] theorem scaledPolynomial_apply (L : ℝ) (P : ℕ →₀ ℝ) (j : ℕ) :
    scaledPolynomial L P j = P j / L ^ (2 * j + 1) := rfl

theorem scaledCoefficients_add_poly (L : ℝ) (σ : ℕ → ℝ) (P : ℕ →₀ ℝ) :
    scaledCoefficients L (fun j => σ j + P j) =
      fun j => scaledCoefficients L σ j + scaledPolynomial L P j := by
  funext j
  simp only [scaledCoefficients, scaledPolynomial_apply, add_div]

/-- Unit-plane summability and measurability with the reviewed positive charges. -/
theorem unit_raw_canonical {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ) (N : ℕ) :
    ∃ hE : EnergySummable (fun j => σ j + P j) 1 N,
      Measurable (fun z : Plane N => ∑' j, (σ j + P j) * periodCharge j 1 (planeField 1 N z)) ∧
      0 < rawCanonical (fun j => σ j + P j) 1 N hE ∧
      rawCanonical (fun j => σ j + P j) 1 N hE < ⊤ := by
  have he : ∀ (z : Plane N) (j : ℕ), periodCharge j 1 (planeField 1 N z) =
      localCharge38 (NlsGge.Pilot.planeReal N z) j := fun z j => by
    rw [planeField_one_eq, plane_localCharge_eq_periodCharge]
  obtain ⟨hs, hm, hpos, hfin⟩ := unit_plane_partition_pos_finite hp hb σ hσ P N
  simp_rw [← he] at hs hm hpos hfin
  exact ⟨hs, hm, hpos, hfin⟩

/-- Change of variables for an arbitrary nonnegative measurable plane density. -/
theorem plane_lintegral_scaling (L : ℝ) (hL : 0 < L) (N : ℕ)
    (f : Plane N → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z) = ENNReal.ofReal (L ^ (2 * N + 1)) * ∫⁻ z, f ((Real.sqrt L) • z) := by
  have hJ : ENNReal.ofReal (L ^ (2 * N + 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hL _)).ne'
  have h := lintegral_map (μ := (volume : Measure (Plane N))) hf (show Measurable (fun z : Plane N => (Real.sqrt L) • z) by fun_prop)
  rw [physical_plane_volume L hL N, lintegral_smul_measure] at h
  rw [← h, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hJ ENNReal.ofReal_ne_top, one_mul]

/-- Exact finite product of ordinary planar Gaussian integrals. -/
theorem rawFree_pos_finite_product (S : ℝ → ℝ) (L : ℝ) (N : ℕ)
    (hS : ∀ i : Fin (2 * N + 1), 0 < S (physicalFrequency L (mode N i))) :
    0 < rawFree S L N ∧ rawFree S L N < ⊤ ∧
      rawFree S L N = ENNReal.ofReal (∏ i : Fin (2 * N + 1),
        Real.pi / S (physicalFrequency L (mode N i))) := by
  let a := fun i : Fin (2 * N + 1) => S (physicalFrequency L (mode N i))
  have he (z : Plane N) : Real.exp (-∑ i, a i * ‖z i‖ ^ 2) =
      ∏ i, Real.exp (-a i * ‖z i‖ ^ 2) := by
    rw [← Real.exp_sum]
    simp only [Finset.sum_neg_distrib, neg_mul]
  have hi := NlsGge.Measure.integrable_finiteComplexGaussianKernel a hS
  have hv := NlsGge.Measure.integral_finiteComplexGaussianKernel a hS
  have hl := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun z => Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le)))
  change ENNReal.ofReal (∫ z : Plane N, ∏ i, Real.exp (-a i * ‖z i‖ ^ 2)) =
    ∫⁻ z : Plane N, ENNReal.ofReal (∏ i, Real.exp (-a i * ‖z i‖ ^ 2)) at hl
  change (∫ z : Plane N, ∏ i, Real.exp (-a i * ‖z i‖ ^ 2)) = _ at hv
  have hr : rawFree S L N = ENNReal.ofReal (∏ i, Real.pi / a i) := by
    change (∫⁻ z : Plane N, ENNReal.ofReal (Real.exp (-∑ i, a i * ‖z i‖ ^ 2))) = _
    simp_rw [he]
    rw [← hl, hv]
  rw [hr]
  exact ⟨ENNReal.ofReal_pos.mpr (Finset.prod_pos (fun i _ => div_pos Real.pi_pos (hS i))),
    ENNReal.ofReal_lt_top, rfl⟩

end NlsGge.Signed.Periodic
