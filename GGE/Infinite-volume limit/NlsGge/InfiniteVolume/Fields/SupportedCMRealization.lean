import NlsGge.InfiniteVolume.Fields.SupportedCameronMartin

/-! Actual Cameron--Martin realization of finite intrinsic cell energy.
The factor two is retained before the finite-energy real conversion. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic NlsGge.Probability

/-- Finite intrinsic energy gives an actual vector in the Cameron--Martin space
of the prescribed physical Fourier Gaussian, with its exact real norm. -/
theorem exists_supported_cameronMartin (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
    {T : ℝ} (hT : 0 < T) (f : ℝ → ℂ)
    (hfin : 2 * cellWeightedNormSq (sobolevWeight S hS 0) T f < ⊤) :
    letI : Fact (∀ r, 0 < S r) := ⟨hS⟩
    ∃ Γ : Measure (GaussianHilbert S T 1), IsProbabilityMeasure Γ ∧
      Γ.map (cmPhysicalCoefficients S T 1) = fourierCoordinateLaw S T ∧
      ∃ hG : IsGaussian Γ,
        letI : IsGaussian Γ := hG
        ∃ v : @CameronMartinSpace (GaussianHilbert S T 1) _ _ _ _ Γ hG,
          cmPhysicalCoefficients S T 1
            (@cameronMartinInclusion (GaussianHilbert S T 1) _ _ _ _ _ _ Γ hG v) =
            cellFourierCoeff T f ∧
          @cameronMartinNormSq (GaussianHilbert S T 1) _ _ _ _ Γ hG v =
            (2 * cellWeightedNormSq (sobolevWeight S hS 0) T f).toReal := by
  let : Fact (∀ r, 0 < S r) := ⟨hS⟩
  have hE : physicalCMEnergy S T (cellFourierCoeff T f) < ⊤ := by
    rw [physicalCMEnergy_cell_eq S hS]
    exact hfin
  have hcell : cellWeightedNormSq (sobolevWeight S hS 0) T f < ⊤ := by
    exact lt_of_le_of_lt (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hfin
  have hs := summable_of_coeffNormSq_lt_top (sobolevWeight S hS 0) T
    (cellFourierCoeff T f) hcell
  have hs0 : Summable (fun n : ℤ => S (freq T n) * ‖cellFourierCoeff T f n‖ ^ 2) := by
    simpa only [sobolevWeight, neg_zero, Real.rpow_zero, mul_one] using hs
  have hsa : Summable (fun n : ℤ => cmPhysicalAmbientWeight S T 1 n *
      ‖cellFourierCoeff T f n‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun n => by
      exact mul_nonneg ((cmPhysicalAmbientWeight_pos S T 1).out n).le (sq_nonneg _))
      (fun n => ?_) hs0
    change S (freq T n) * (1 + freq T n ^ 2) ^ (-(1 : ℝ)) * _ ≤ _
    have hr : (1 + freq T n ^ 2) ^ (-(1 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (freq T n)]) (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hS _).le hr) (sq_nonneg _)
  have hrange : cellFourierCoeff T f ∈ Set.range (cmPhysicalCoefficients S T 1) := by
    rw [cmPhysicalCoefficients_range]
    exact hsa
  obtain ⟨x, hx⟩ := hrange
  obtain ⟨Γ, ⟨hprob, hmap, hG, hcenter, hcoord, hnorm, hCMrange⟩, _⟩ :=
    physicalFourierGaussian_existsUnique_cameronMartin S T hT 1 (by norm_num)
  have hxCM := (hCMrange x).mpr (show
      cmPhysicalEnergy S T (cmPhysicalCoefficients S T 1 x) < ⊤ from by
    change physicalCMEnergy S T (cmPhysicalCoefficients S T 1 x) < ⊤
    rw [hx]
    exact hE)
  obtain ⟨v, hv⟩ := hxCM
  refine ⟨Γ, hprob, hmap, hG, v, ?_, ?_⟩
  · exact (congrArg (cmPhysicalCoefficients S T 1) hv).trans hx
  · have hn := (hnorm v).2.2
    rw [hv, hx] at hn
    change ENNReal.ofReal _ = physicalCMEnergy S T (cellFourierCoeff T f) at hn
    rw [physicalCMEnergy_cell_eq S hS] at hn
    have hnreal := congrArg ENNReal.toReal hn
    change (ENNReal.ofReal (‖v‖ ^ 2)).toReal = _ at hnreal
    exact (ENNReal.toReal_ofReal (sq_nonneg ‖v‖)).symm.trans hnreal

end NlsGge.Thermodynamic.GaussianLocalization
