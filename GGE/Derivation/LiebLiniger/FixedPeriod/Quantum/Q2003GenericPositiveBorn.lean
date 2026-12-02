import NlsGge.Analysis.ComplexHilbertSchmidtFiniteBasis
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Positive operator Born integrals in a clean Hilbert context. The resolution
hypothesis is the precise weak coherent resolution already earned by the
physical Q2-002 provider; no state or probability conclusion is assumed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

/-- Actual positive square root norm squared is the original quadratic form. -/
theorem positiveOperator_sqrt_norm_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rho : H →L[ℂ] H) (hrho : rho.IsPositive) (x : H) :
    (inner ℂ x (rho x)).re = ‖CFC.sqrt rho x‖ ^ 2 := by
  have hrho0 : 0 ≤ rho := ContinuousLinearMap.nonneg_iff_isPositive.mpr hrho
  let S : H →L[ℂ] H := CFC.sqrt rho
  have hS : S.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg rho)
  have hSself : IsSelfAdjoint S := hS.isSelfAdjoint
  have hSsquare : S * S = rho := CFC.sqrt_mul_sqrt_self rho hrho0
  have hSx : S (S x) = rho x := congrArg (fun T : H →L[ℂ] H => T x) hSsquare
  calc
    _ = (inner ℂ (S x) (S x)).re := by
      rw [hS.inner_left_eq_inner_right, hSx]
    _ = ‖S x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (S x)).symm

/-- A genuine positive diagonal equals the basis-independent HS energy of the
actual positive square root, including the infinite-trace case. -/
theorem positiveOperator_diagonal_eq_HS_sqrt {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (rho : H →L[ℂ] H) (hrho : rho.IsPositive) :
    (∑' a : ι, ENNReal.ofReal (inner ℂ (b a) (rho (b a))).re) =
      NlsGge.Pilot.complexHilbertSchmidtEnergy (CFC.sqrt rho) := by
  rw [NlsGge.Pilot.complexHilbertSchmidtEnergy_eq_basis (CFC.sqrt rho) b]
  apply tsum_congr
  intro a
  rw [positiveOperator_sqrt_norm_sq rho hrho]

variable {H ι Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Countable ι] [MeasurableSpace Z] (ν : Measure Z)

/-- Pointwise positive Born diagonal is its actual square-root column sum. -/
theorem q2003GenericPositiveBorn_tsum (b : HilbertBasis ι ℂ H)
    (c : Z → H) (rho : H →L[ℂ] H) (hrho : rho.IsPositive) (z : Z) :
    ENNReal.ofReal (inner ℂ (c z) (rho (c z))).re =
      ∑' a : ι, ENNReal.ofReal (‖inner ℂ (c z) (CFC.sqrt rho (b a))‖ ^ 2) := by
  let S : H →L[ℂ] H := CFC.sqrt rho
  have hS : S.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg rho)
  rw [positiveOperator_sqrt_norm_sq rho hrho]
  rw [← NlsGge.Pilot.ennreal_tsum_complex_norm_sq_inner_of_hilbertBasis b (S (c z))]
  apply tsum_congr
  intro a
  rw [← hS.inner_left_eq_inner_right, norm_inner_symm]

/-- The actual Born integral equals the genuine positive operator diagonal.
Each column is integrable before its real integral is used; the outer sum is
nonnegative ENNReal and no finite-trace assumption is required. -/
theorem q2003GenericPositiveBorn_lintegral (b : HilbertBasis ι ℂ H)
    (c : Z → H) (rho : H →L[ℂ] H) (hrho : rho.IsPositive)
    (hres : ∀ v : H, Integrable (fun z => ‖inner ℂ (c z) v‖ ^ 2) ν ∧
      (∫ z, ‖inner ℂ (c z) v‖ ^ 2 ∂ν) = ‖v‖ ^ 2) :
    (∫⁻ z, ENNReal.ofReal (inner ℂ (c z) (rho (c z))).re ∂ν) =
      ∑' a : ι, ENNReal.ofReal (inner ℂ (b a) (rho (b a))).re := by
  have hcol (a : ι) := hres (CFC.sqrt rho (b a))
  simp_rw [q2003GenericPositiveBorn_tsum b c rho hrho]
  rw [lintegral_tsum (fun a => (hcol a).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  apply tsum_congr
  intro a
  rw [← ofReal_integral_eq_lintegral_ofReal (hcol a).1
      (Eventually.of_forall fun z => sq_nonneg _), (hcol a).2,
    positiveOperator_sqrt_norm_sq rho hrho]

/-- Exact measurability of the original Born diagonal, earned from the same
resolution and countable Parseval columns. -/
theorem q2003GenericPositiveBorn_aestronglyMeasurable (b : HilbertBasis ι ℂ H)
    (c : Z → H) (rho : H →L[ℂ] H) (hrho : rho.IsPositive)
    (hres : ∀ v : H, Integrable (fun z => ‖inner ℂ (c z) v‖ ^ 2) ν ∧
      (∫ z, ‖inner ℂ (c z) v‖ ^ 2 ∂ν) = ‖v‖ ^ 2) :
    AEStronglyMeasurable (fun z => (inner ℂ (c z) (rho (c z))).re) ν := by
  have hcol (a : ι) : AEMeasurable
      (fun z => ENNReal.ofReal (‖inner ℂ (c z) (CFC.sqrt rho (b a))‖ ^ 2)) ν :=
    ((hres (CFC.sqrt rho (b a))).1.aestronglyMeasurable.aemeasurable).ennreal_ofReal
  have hsum : AEMeasurable
      (fun z => ∑' a : ι, ENNReal.ofReal (‖inner ℂ (c z) (CFC.sqrt rho (b a))‖ ^ 2)) ν :=
    AEMeasurable.ennreal_tsum hcol
  have hBorn : AEMeasurable (fun z => ENNReal.ofReal (inner ℂ (c z) (rho (c z))).re) ν := by
    simpa only [q2003GenericPositiveBorn_tsum b c rho hrho] using hsum
  have hreal := hBorn.ennreal_toReal.aestronglyMeasurable
  convert hreal using 1
  funext z
  exact (ENNReal.toReal_ofReal (hrho.re_inner_nonneg_right (c z))).symm

/-- Positive trace one makes the actual Born with-density law a probability.
The only resolution premise is instantiated below by the qualified Q2-002
physical coherent theorem, rather than assumed by the physical endpoint. -/
theorem q2003GenericPositiveBorn_probability (b : HilbertBasis ι ℂ H)
    (c : Z → H) (rho : H →L[ℂ] H) (hrho : rho.IsPositive)
    (hres : ∀ v : H, Integrable (fun z => ‖inner ℂ (c z) v‖ ^ 2) ν ∧
      (∫ z, ‖inner ℂ (c z) v‖ ^ 2 ∂ν) = ‖v‖ ^ 2)
    (htrace : (∑' a : ι, ENNReal.ofReal (inner ℂ (b a) (rho (b a))).re) = 1) :
    Integrable (fun z => (inner ℂ (c z) (rho (c z))).re) ν ∧
    (∫ z, (inner ℂ (c z) (rho (c z))).re ∂ν) = 1 ∧
    IsProbabilityMeasure (ν.withDensity (fun z => ENNReal.ofReal (inner ℂ (c z) (rho (c z))).re)) := by
  have hnonneg : 0 ≤ᵐ[ν] (fun z => (inner ℂ (c z) (rho (c z))).re) :=
    Eventually.of_forall (fun z => hrho.re_inner_nonneg_right (c z))
  have hmeas := q2003GenericPositiveBorn_aestronglyMeasurable ν b c rho hrho hres
  have hext := q2003GenericPositiveBorn_lintegral ν b c rho hrho hres
  have hfinite : (∫⁻ z, ENNReal.ofReal (inner ℂ (c z) (rho (c z))).re ∂ν) ≠ ⊤ := by
    rw [hext, htrace]
    exact ENNReal.one_ne_top
  have hi : Integrable (fun z => (inner ℂ (c z) (rho (c z))).re) ν :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).mp hfinite
  have hi1 : (∫ z, (inner ℂ (c z) (rho (c z))).re ∂ν) = 1 := by
    have hr := ofReal_integral_eq_lintegral_ofReal hi hnonneg
    rw [hext, htrace] at hr
    have hreal := congrArg ENNReal.toReal hr
    have hIntegralNonneg : 0 ≤ ∫ z, (inner ℂ (c z) (rho (c z))).re ∂ν :=
      integral_nonneg_of_ae hnonneg
    rw [ENNReal.toReal_ofReal hIntegralNonneg, ENNReal.toReal_one] at hreal
    exact hreal
  refine ⟨hi, hi1, ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hext, htrace]

end LiebLiniger.FixedPeriod.Quantum
end
