import NlsGge.InfiniteVolume.PositiveEnergy.GaussianWeightedMoments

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


set_option backward.isDefEq.respectTransparency false in
theorem cmPhysicalMode_complex_smul (n : ℤ) (z : ℂ) :
    (show NlsGge.Pilot.WeightedHilbert (cmPhysicalAmbientWeight S L s) from cmPhysicalMode S L s n z) =
      z • (show NlsGge.Pilot.WeightedHilbert (cmPhysicalAmbientWeight S L s) from cmPhysicalMode S L s n 1) := by
  apply Subtype.ext
  funext m
  change cmPhysicalCoefficients S L s (cmPhysicalMode S L s n z) m =
    z * cmPhysicalCoefficients S L s (cmPhysicalMode S L s n 1) m
  rw [cmPhysicalMode_coefficient, cmPhysicalMode_coefficient]
  split_ifs <;> simp

set_option backward.isDefEq.respectTransparency false in
theorem physicalProjection_complex_dual (A : Finset ℤ) (c : CMPhysicalAmbient S L s)
    (F : NlsGge.Pilot.WeightedHilbert (cmPhysicalAmbientWeight S L s) →L[ℂ] ℂ) :
    F (NlsGge.Pilot.weightedRealProjectionContinuous (cmPhysicalAmbientWeight S L s) A c) =
      ∑ n ∈ A, F (cmPhysicalMode S L s n 1) * cmPhysicalCoefficients S L s c n := by
  rw [cmPhysicalProjection_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    _ = F (cmPhysicalCoefficients S L s c n •
        (show NlsGge.Pilot.WeightedHilbert (cmPhysicalAmbientWeight S L s) from cmPhysicalMode S L s n 1)) :=
      congrArg F (cmPhysicalMode_complex_smul S L s n _)
    _ = _ := by rw [map_smul]; exact mul_comm _ _

include hΓ hc

set_option backward.isDefEq.respectTransparency false in
theorem physicalWeightedGaussian_complex_proper
    (F G : NlsGge.Pilot.WeightedHilbert (cmPhysicalAmbientWeight S L s) →L[ℂ] ℂ) :
    (∫ c : CMPhysicalAmbient S L s, F c * G c ∂Γ) = 0 := by
  let w := cmPhysicalAmbientWeight S L s
  let a (n : ℤ) := F (cmPhysicalMode S L s n 1)
  let b (n : ℤ) := G (cmPhysicalMode S L s n 1)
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
      physicalProjection_complex_dual S L s _ c F
    have heG (c : CMPhysicalAmbient S L s) : G (P N c) =
        ∑ n ∈ NlsGge.Pilot.symmetricModes N, b n * cmPhysicalCoefficients S L s c n :=
      physicalProjection_complex_dual S L s _ c G
    simp_rw [heF, heG]
    exact integral_finite_linear_form_pseudo_zero Γ _ _ (fun n c => cmPhysicalCoefficients S L s c n)
      (fun n => (physicalFourierGaussian_hasGaussianLaw_coordinate S L s Γ hΓ n).memLp_two)
      (physicalCoefficient_complex_second_moments S L s Γ hΓ hc).1 a b
  simp_rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds


end
end NlsGge.InfiniteVolume.PositiveEnergy
