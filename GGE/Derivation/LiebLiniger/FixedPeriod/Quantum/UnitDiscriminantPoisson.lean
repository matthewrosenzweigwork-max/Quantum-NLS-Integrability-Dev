import LiebLiniger.FixedPeriod.Quantum.UnitDiscriminantRiesz
import NlsGge.GK38.PoissonSpectralCommute

/-! The literal physical real-Fréchet canonical bracket of the SAME unit
full discriminant equals the independent GK complex pair-gradient bracket.
Complexification of the two real Riesz directions handles all complex z,w. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.Pilot NlsGge.GK38 NlsGge.SpectralFoundations
open NlsGge.GK38.PoissonSpectral38
open LiebLiniger.FixedPeriod.Quantum

/-- The complexification of the two literal physical real Riesz directions
is minus twice the independent GK Hamilton pair, without a reality premise. -/
private theorem unitPhysical_riesz_complexified_pair (a b : PhysicalL2) :
    realSlice (Complex.I • (star a + b)) +
      Complex.I • realSlice (Complex.I • (Complex.I • (star a - b))) =
        (-2 : ℂ) • (-Complex.I • b, Complex.I • a) := by
  apply Prod.ext
  · change Complex.I • (star a + b) +
      Complex.I • (Complex.I • (Complex.I • (star a - b))) =
        (-2 : ℂ) • (-Complex.I • b)
    simp only [smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  · change star (Complex.I • (star a + b)) +
      Complex.I • star (Complex.I • (Complex.I • (star a - b))) =
        (-2 : ℂ) • (Complex.I • a)
    have hstarI (u : PhysicalL2) : star (Complex.I • u) = -(Complex.I • star u) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (Complex.I • u), Lp.coeFn_smul Complex.I u,
        Lp.coeFn_neg (Complex.I • star u), Lp.coeFn_smul Complex.I (star u),
        Lp.coeFn_star u] with x h1 h2 h3 h4 h5
      rw [h3, h1, Pi.star_apply, h2, Pi.smul_apply, Pi.neg_apply, h4, Pi.smul_apply, h5,
        Pi.star_apply]
      simp
    have hstaradd (u v : PhysicalL2) : star (u + v) = star u + star v := by
      simpa only [starLp_apply] using starLp.map_add u v
    have hstarsub (u v : PhysicalL2) : star (u - v) = star u - star v := by
      simpa only [starLp_apply] using starLp.map_sub u v
    have hstarneg (u : PhysicalL2) : star (-u) = -star u := by
      simpa only [starLp_apply] using starLp.map_neg u
    have hstarI2 (u : PhysicalL2) :
        star (Complex.I • (Complex.I • u)) = -star u := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, hstarneg]
    rw [hstarI, hstarI2, hstaradd, hstarsub, star_star]
    simp only [smul_neg, smul_add, smul_sub]
    module

/-- The genuine physical real-Fréchet bracket equals the independent GK
complex pair-gradient bracket, for every physical L² field and complex z,w. -/
theorem unitFullDiscriminant_physicalPoisson_eq_GK (q : PhysicalL2) (z w : ℂ) :
    q4001CanonicalRealPoisson spatialMeasure
      (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v z)
      (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v w) q =
      spectralDiscrimPoisson38 (realSlice q) z w := by
  let a : PhysicalL2 := (gradDiscrimL2 (realSlice q) w).1
  let b : PhysicalL2 := (gradDiscrimL2 (realSlice q) w).2
  have hg := unitFullDiscriminant_riesz_gradients q w
  change q4001RealGradientRe spatialMeasure
      (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v w) q = star a + b ∧
    q4001RealGradientIm spatialMeasure
      (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v w) q =
        Complex.I • (star a - b) at hg
  have hp : realSlice (Complex.I • (star a + b)) +
      Complex.I • realSlice (Complex.I • (Complex.I • (star a - b))) =
        (-2 : ℂ) • spectralDiscrimHamField38 (realSlice q) w := by
    change _ = (-2 : ℂ) • (-Complex.I • b, Complex.I • a)
    exact unitPhysical_riesz_complexified_pair a b
  unfold q4001CanonicalRealPoisson
  rw [hg.1, hg.2, fderiv_unitFullDiscriminant_realSlice,
    fderiv_unitFullDiscriminant_realSlice]
  have hlin : gradDiscrimCLM (realSlice q) z (realSlice (Complex.I • (star a+b))) +
      Complex.I * gradDiscrimCLM (realSlice q) z
        (realSlice (Complex.I • (Complex.I • (star a-b)))) =
      gradDiscrimCLM (realSlice q) z
        (realSlice (Complex.I • (star a+b)) +
          Complex.I • realSlice (Complex.I • (Complex.I • (star a-b)))) := by
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hlin, hp, map_smul, smul_eq_mul,
    gradDiscrimCLM_spectralDiscrimHamField38]
  ring

/-- The actual physical canonical bracket of full discriminants vanishes for
all complex spectral parameters, including equal parameters. -/
theorem unitFullDiscriminant_physicalPoisson_eq_zero (q : PhysicalL2) (z w : ℂ) :
    q4001CanonicalRealPoisson spatialMeasure
      (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v z)
      (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v w) q = 0 := by
  rw [unitFullDiscriminant_physicalPoisson_eq_GK,
    spectralDiscrimPoisson38_eq_zero]
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
