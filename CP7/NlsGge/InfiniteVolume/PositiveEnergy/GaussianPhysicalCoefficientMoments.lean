import NlsGge.Signed.PeriodicGaussian

/-! Actual complex second moments of the admitted physical Fourier law.
These are derived from the certified real component covariance, with variance
1/(2 S) in each component. -/
open MeasureTheory ProbabilityTheory NlsGge.Probability
open scoped ENNReal
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

set_option backward.isDefEq.respectTransparency false in
theorem physicalCoefficient_complex_second_moments
    (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    (Γ : Measure (CMPhysicalAmbient S L s)) [IsGaussian Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)))
    (hc : ∀ Λ : CMPhysicalAmbient S L s →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0) :
    (∀ n m : ℤ, (∫ x, cmPhysicalCoefficients S L s x n *
      cmPhysicalCoefficients S L s x m ∂Γ) = 0) ∧
    (∀ n m : ℤ, (∫ x, cmPhysicalCoefficients S L s x n *
      star (cmPhysicalCoefficients S L s x m) ∂Γ) =
      if n = m then ((S (cmPhysicalFrequency L n))⁻¹ : ℂ) else 0) := by
  let Z (n : ℤ) (x : CMPhysicalAmbient S L s) := cmPhysicalCoefficients S L s x n
  have hZ (n : ℤ) : MemLp (Z n) 2 Γ :=
    (physicalFourierGaussian_hasGaussianLaw_coordinate S L s Γ hΓ n).memLp_two
  have hr (n : ℤ) (x : CMPhysicalAmbient S L s) :
      cmPhysicalComponent S L s (n, 0) x = (Z n x).re := by
    simp [cmPhysicalComponent_apply, Complex.coe_orthonormalBasisOneI, Complex.inner, Z]
  have hi (n : ℤ) (x : CMPhysicalAmbient S L s) :
      cmPhysicalComponent S L s (n, 1) x = (Z n x).im := by
    simp [cmPhysicalComponent_apply, Complex.coe_orthonormalBasisOneI, Complex.inner, Z]
  have hrr (n m : ℤ) : (∫ x, (Z n x).re * (Z m x).re ∂Γ) =
      if n = m then 1 / (2 * S (cmPhysicalFrequency L n)) else 0 := by
    simpa only [hr, Prod.mk.injEq, and_true] using
      physicalFourierGaussian_integral_component_mul S L s Γ hΓ hc (n, 0) (m, 0)
  have hii (n m : ℤ) : (∫ x, (Z n x).im * (Z m x).im ∂Γ) =
      if n = m then 1 / (2 * S (cmPhysicalFrequency L n)) else 0 := by
    simpa only [hi, Prod.mk.injEq, and_true] using
      physicalFourierGaussian_integral_component_mul S L s Γ hΓ hc (n, 1) (m, 1)
  have hri (n m : ℤ) : (∫ x, (Z n x).re * (Z m x).im ∂Γ) = 0 := by
    simpa [hr, hi] using
      physicalFourierGaussian_integral_component_mul S L s Γ hΓ hc (n, 0) (m, 1)
  have hir (n m : ℤ) : (∫ x, (Z n x).im * (Z m x).re ∂Γ) = 0 := by
    simpa [hr, hi] using
      physicalFourierGaussian_integral_component_mul S L s Γ hΓ hc (n, 1) (m, 0)
  have irr (n m : ℤ) : Integrable (fun x => (Z n x).re * (Z m x).re) Γ :=
    (hZ n).re.integrable_mul (hZ m).re
  have iri (n m : ℤ) : Integrable (fun x => (Z n x).re * (Z m x).im) Γ :=
    (hZ n).re.integrable_mul (hZ m).im
  have iir (n m : ℤ) : Integrable (fun x => (Z n x).im * (Z m x).re) Γ :=
    (hZ n).im.integrable_mul (hZ m).re
  have iii (n m : ℤ) : Integrable (fun x => (Z n x).im * (Z m x).im) Γ :=
    (hZ n).im.integrable_mul (hZ m).im
  constructor
  · intro n m
    apply Complex.ext
    · change RCLike.re (∫ x, Z n x * Z m x ∂Γ) = 0
      rw [← integral_re (f := fun x => Z n x * Z m x) ((hZ n).integrable_mul (hZ m))]
      change (∫ x, (Z n x).re * (Z m x).re - (Z n x).im * (Z m x).im ∂Γ) = 0
      rw [integral_sub (irr n m) (iii n m), hrr, hii, sub_self]
    · change RCLike.im (∫ x, Z n x * Z m x ∂Γ) = 0
      rw [← integral_im (f := fun x => Z n x * Z m x) ((hZ n).integrable_mul (hZ m))]
      change (∫ x, (Z n x).re * (Z m x).im + (Z n x).im * (Z m x).re ∂Γ) = 0
      rw [integral_add (iri n m) (iir n m), hri, hir, zero_add]
  · intro n m
    apply Complex.ext
    · change RCLike.re (∫ x, Z n x * star (Z m x) ∂Γ) = _
      rw [← integral_re (f := fun x => Z n x * star (Z m x)) ((hZ n).integrable_mul (hZ m).star)]
      change (∫ x, (Z n x).re * (Z m x).re - (Z n x).im * (-(Z m x).im) ∂Γ) = _
      simp only [mul_neg, sub_neg_eq_add]
      rw [integral_add (irr n m) (iii n m), hrr, hii]
      split_ifs <;> simp only [← Complex.ofReal_inv, Complex.ofReal_re, Complex.zero_re]
      · simp only [one_div, mul_inv_rev]
        ring
      · exact zero_add 0
    · change RCLike.im (∫ x, Z n x * star (Z m x) ∂Γ) = _
      rw [← integral_im (f := fun x => Z n x * star (Z m x)) ((hZ n).integrable_mul (hZ m).star)]
      change (∫ x, (Z n x).re * (-(Z m x).im) + (Z n x).im * (Z m x).re ∂Γ) = _
      simp only [mul_neg]
      have ineg : Integrable (fun x => -((Z n x).re * (Z m x).im)) Γ := (iri n m).neg
      rw [integral_add ineg (iir n m), integral_neg, hri, hir]
      split_ifs <;> simp

end NlsGge.InfiniteVolume.PositiveEnergy
