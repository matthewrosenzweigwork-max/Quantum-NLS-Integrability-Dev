import LiebLiniger.FixedPeriod.Quantum.UnitDiscriminantRealDerivative
import LiebLiniger.FixedPeriod.Quantum.PhysicalUnitCoverInner
import LiebLiniger.FixedPeriod.Quantum.Q4001FirstContractionReal
import NlsGge.GK38.GradFundamentalL2

/-! The two actual physical real Riesz gradients of the full unit
Zakharov-Shabat trace are determined by the independent GK pair gradients.
No real-Hamiltonian assumption is used for a complex spectral parameter. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ClosedSubmodule ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.Pilot NlsGge.GK38 NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum

/-- Actual physical real derivative written as the two complex L² pairings
of the SAME independent GK gradient components. -/
theorem fderiv_unitFullDiscriminant_inner (q h : PhysicalL2) (z : ℂ) :
    (fderiv ℝ (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v z) q) h =
      inner ℂ (star (gradDiscrimL2 (realSlice q) z).1) h +
        inner ℂ h (gradDiscrimL2 (realSlice q) z).2 := by
  let a : PhysicalL2 := (gradDiscrimL2 (realSlice q) z).1
  let b : PhysicalL2 := (gradDiscrimL2 (realSlice q) z).2
  have ha := physicalUnit_cover_inner_integrable_and_eq (star a) h
  have hb := physicalUnit_cover_inner_integrable_and_eq h b
  have hgrad : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1),
      coverRep38 a s = gradDiscrim38 (realSlice q) z s 0 ∧
      coverRep38 b s = gradDiscrim38 (realSlice q) z s 1 := by
    simpa only [a, b, potRepFst38, potRepSnd38, restrict_Ioc_eq_restrict_Icc] using
      gradDiscrimL2_rep (realSlice q) z
  have hleft : (fun s : ℝ => gradDiscrim38 (realSlice q) z s 0 *
      potRepFst38 (realSlice h) s) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun s => star (coverRep38 (star a) s) * coverRep38 h s) := by
    filter_upwards [hgrad, ae_restrict_of_ae (coverRep38_star_ae a)] with s hg hs
    change gradDiscrim38 (realSlice q) z s 0 * coverRep38 h s = _
    rw [hs, star_star, hg.1]
  have hright : (fun s : ℝ => gradDiscrim38 (realSlice q) z s 1 *
      potRepSnd38 (realSlice h) s) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun s => star (coverRep38 h s) * coverRep38 b s) := by
    filter_upwards [hgrad, ae_restrict_of_ae (coverRep38_star_ae h)] with s hg hs
    change gradDiscrim38 (realSlice q) z s 1 * coverRep38 (star h) s = _
    rw [hs, hg.2, mul_comm]
  have hi1 : IntervalIntegrable (fun s : ℝ => gradDiscrim38 (realSlice q) z s 0 *
      potRepFst38 (realSlice h) s) volume 0 1 := by
    apply ha.1.congr_ae
    rw [uIoc_of_le zero_le_one]
    exact hleft.symm
  have hi2 : IntervalIntegrable (fun s : ℝ => gradDiscrim38 (realSlice q) z s 1 *
      potRepSnd38 (realSlice h) s) volume 0 1 := by
    apply hb.1.congr_ae
    rw [uIoc_of_le zero_le_one]
    exact hright.symm
  rw [fderiv_unitFullDiscriminant_integral, intervalIntegral.integral_add hi1 hi2]
  have hv1 : (∫ s in (0 : ℝ)..1, gradDiscrim38 (realSlice q) z s 0 *
      potRepFst38 (realSlice h) s) = inner ℂ (star a) h := by
    rw [← ha.2]
    apply intervalIntegral.integral_congr_ae_restrict
    simpa only [uIoc_of_le zero_le_one] using hleft
  have hv2 : (∫ s in (0 : ℝ)..1, gradDiscrim38 (realSlice q) z s 1 *
      potRepSnd38 (realSlice h) s) = inner ℂ h b := by
    rw [← hb.2]
    apply intervalIntegral.integral_congr_ae_restrict
    simpa only [uIoc_of_le zero_le_one] using hright
  exact congrArg₂ (· + ·) hv1 hv2

/-- Real and imaginary Riesz representatives, with physical inner-product
convention fixed and no extra spectral reality condition. -/
theorem unitFullDiscriminant_riesz_gradients (q : PhysicalL2) (z : ℂ) :
    let f : PhysicalL2 → ℂ := fun v => 2 * actualPhysicalUnitHalfTrace32 v z
    let a : PhysicalL2 := (gradDiscrimL2 (realSlice q) z).1
    let b : PhysicalL2 := (gradDiscrimL2 (realSlice q) z).2
    q4001RealGradientRe spatialMeasure f q = star a + b ∧
    q4001RealGradientIm spatialMeasure f q = Complex.I • (star a - b) := by
  dsimp only
  constructor
  · apply ext_inner_right ℝ
    intro h
    simp only [q4001RealGradientRe, q4001_rieszRe_literal,
      InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
    change (fderiv ℝ (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v z) q h).re = _
    rw [fderiv_unitFullDiscriminant_inner]
    rw [ClosedSubmodule.inner_real_eq_re_inner, inner_add_left]
    have hc := inner_conj_symm (𝕜 := ℂ) h ((gradDiscrimL2 (realSlice q) z).2)
    rw [← hc]
    simp only [Complex.add_re, Complex.conj_re]
  · apply ext_inner_right ℝ
    intro h
    simp only [q4001RealGradientIm, q4001_rieszIm_literal,
      InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
    change (fderiv ℝ (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v z) q h).im = _
    rw [fderiv_unitFullDiscriminant_inner]
    rw [ClosedSubmodule.inner_real_eq_re_inner, inner_smul_left, inner_sub_left]
    have hc := inner_conj_symm (𝕜 := ℂ) h ((gradDiscrimL2 (realSlice q) z).2)
    rw [← hc]
    simp [Complex.mul_re, Complex.add_im, Complex.sub_im]
    have him : (inner ℂ h ((gradDiscrimL2 (realSlice q) z).2)).im =
        -(inner ℂ ((gradDiscrimL2 (realSlice q) z).2) h).im :=
      inner_im_symm (𝕜 := ℂ) h _
    simp only [realSlice_apply] at him
    rw [him]
    ring
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
