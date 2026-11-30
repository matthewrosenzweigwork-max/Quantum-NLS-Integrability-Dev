import NlsGge.InfiniteVolume.PositiveEnergy.GaussianWeightedSeries
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalCoefficientMoments
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianFiniteMoments

/-! Passage from finite physical Fourier moments to the bounded series
functionals on the same Gaussian Hilbert law, by dominated convergence. -/
open MeasureTheory ProbabilityTheory Filter NlsGge.Probability
open scoped ENNReal Topology
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

section
variable (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    (Γ : Measure (CMPhysicalAmbient S L s)) [IsGaussian Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)))
    (hc : ∀ Λ : CMPhysicalAmbient S L s →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)

include hΓ hc

set_option backward.isDefEq.respectTransparency false in
theorem weightedSeriesFunctional_pseudo_zero
    (a b : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖ ^ 2 / cmPhysicalAmbientWeight S L s n))
    (hb : Summable (fun n => ‖b n‖ ^ 2 / cmPhysicalAmbientWeight S L s n)) :
    (∫ c : CMPhysicalAmbient S L s,
      weightedSeriesFunctional (cmPhysicalAmbientWeight S L s) a ha c *
      weightedSeriesFunctional (cmPhysicalAmbientWeight S L s) b hb c ∂Γ) = 0 := by
  let w := cmPhysicalAmbientWeight S L s
  let F := weightedSeriesFunctional w a ha
  let G := weightedSeriesFunctional w b hb
  let P (N : ℕ) := NlsGge.Pilot.weightedRealProjectionContinuous w (NlsGge.Pilot.symmetricModes N)
  have hP (c : CMPhysicalAmbient S L s) : Tendsto (fun N => P N c) atTop (𝓝 c) :=
    NlsGge.Pilot.weightedProjection_tendsto w c
  have hPn (N : ℕ) (c : CMPhysicalAmbient S L s) : ‖P N c‖ ≤ ‖c‖ :=
    NlsGge.Pilot.weightedRealProjection_norm_le w _ c
  have hnorm (N : ℕ) (c : CMPhysicalAmbient S L s) :
      ‖F (P N c) * G (P N c)‖ ≤ (‖F‖ * ‖G‖) * ‖c‖ ^ 2 := by
    rw [norm_mul]
    calc
      _ ≤ (‖F‖ * ‖c‖) * (‖G‖ * ‖c‖) :=
        mul_le_mul ((F.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hPn N c) (norm_nonneg _)))
          ((G.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hPn N c) (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hi : Integrable (fun c : CMPhysicalAmbient S L s => ‖c‖ ^ 2) Γ :=
    IsGaussian.memLp_two_id.integrable_norm_pow (by norm_num)
  have hlim := tendsto_integral_of_dominated_convergence
    (fun c : CMPhysicalAmbient S L s => (‖F‖ * ‖G‖) * ‖c‖ ^ 2)
    (fun N => (by fun_prop : Measurable (fun c => F (P N c) * G (P N c))).aestronglyMeasurable)
    (hi.const_mul _) (fun N => Eventually.of_forall (hnorm N))
    (Eventually.of_forall fun c => (F.continuous.continuousAt.tendsto.comp (hP c)).mul
      (G.continuous.continuousAt.tendsto.comp (hP c)))
  have hzero (N : ℕ) : (∫ c : CMPhysicalAmbient S L s, F (P N c) * G (P N c) ∂Γ) = 0 := by
    have heF (c : CMPhysicalAmbient S L s) : F (P N c) =
        ∑ n ∈ NlsGge.Pilot.symmetricModes N, a n * cmPhysicalCoefficients S L s c n :=
      weightedSeriesFunctional_projection w a ha _ c
    have heG (c : CMPhysicalAmbient S L s) : G (P N c) =
        ∑ n ∈ NlsGge.Pilot.symmetricModes N, b n * cmPhysicalCoefficients S L s c n :=
      weightedSeriesFunctional_projection w b hb _ c
    simp_rw [heF, heG]
    exact integral_finite_linear_form_pseudo_zero Γ _ _ (fun n c => cmPhysicalCoefficients S L s c n)
      (fun n => (physicalFourierGaussian_hasGaussianLaw_coordinate S L s Γ hΓ n).memLp_two)
      (physicalCoefficient_complex_second_moments S L s Γ hΓ hc).1 a b
  simp_rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

set_option backward.isDefEq.respectTransparency false in
theorem weightedSeriesFunctional_expected_norm_sq
    (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖ ^ 2 / cmPhysicalAmbientWeight S L s n))
    (htrace : Summable (fun n => ‖a n‖ ^ 2 / S (cmPhysicalFrequency L n))) :
    (∫ c : CMPhysicalAmbient S L s,
      ‖weightedSeriesFunctional (cmPhysicalAmbientWeight S L s) a ha c‖ ^ 2 ∂Γ) =
      ∑' n : ℤ, ‖a n‖ ^ 2 / S (cmPhysicalFrequency L n) := by
  let w := cmPhysicalAmbientWeight S L s
  let F := weightedSeriesFunctional w a ha
  let P (N : ℕ) := NlsGge.Pilot.weightedRealProjectionContinuous w (NlsGge.Pilot.symmetricModes N)
  have hP (c : CMPhysicalAmbient S L s) : Tendsto (fun N => P N c) atTop (𝓝 c) :=
    NlsGge.Pilot.weightedProjection_tendsto w c
  have hPn (N : ℕ) (c : CMPhysicalAmbient S L s) : ‖P N c‖ ≤ ‖c‖ :=
    NlsGge.Pilot.weightedRealProjection_norm_le w _ c
  have hi : Integrable (fun c : CMPhysicalAmbient S L s => ‖c‖ ^ 2) Γ :=
    IsGaussian.memLp_two_id.integrable_norm_pow (by norm_num)
  have hlim := tendsto_integral_of_dominated_convergence
    (fun c : CMPhysicalAmbient S L s => ‖F‖ ^ 2 * ‖c‖ ^ 2)
    (fun N => (by fun_prop : Measurable (fun c => ‖F (P N c)‖ ^ 2)).aestronglyMeasurable)
    (hi.const_mul _) (fun N => Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((F.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hPn N c) (norm_nonneg _))) 2)
    (Eventually.of_forall fun c => ((F.continuous.continuousAt.tendsto.comp (hP c)).norm).pow 2)
  have he (N : ℕ) : (∫ c : CMPhysicalAmbient S L s, ‖F (P N c)‖ ^ 2 ∂Γ) =
      ∑ n ∈ NlsGge.Pilot.symmetricModes N, ‖a n‖ ^ 2 / S (cmPhysicalFrequency L n) := by
    have heF (c : CMPhysicalAmbient S L s) : F (P N c) =
        ∑ n ∈ NlsGge.Pilot.symmetricModes N, a n * cmPhysicalCoefficients S L s c n :=
      weightedSeriesFunctional_projection w a ha _ c
    simp_rw [heF]
    simpa only [div_eq_mul_inv] using integral_finite_linear_form_norm_sq Γ _
      (fun n c => cmPhysicalCoefficients S L s c n)
      (fun n => (physicalFourierGaussian_hasGaussianLaw_coordinate S L s Γ hΓ n).memLp_two)
      (fun n => (S (cmPhysicalFrequency L n))⁻¹)
      (by simpa only [Complex.ofReal_inv] using
        (physicalCoefficient_complex_second_moments S L s Γ hΓ hc).2) a
  simp_rw [he] at hlim
  exact tendsto_nhds_unique hlim (htrace.hasSum.comp NlsGge.Pilot.symmetricModes_tendsto)

end
end NlsGge.InfiniteVolume.PositiveEnergy
