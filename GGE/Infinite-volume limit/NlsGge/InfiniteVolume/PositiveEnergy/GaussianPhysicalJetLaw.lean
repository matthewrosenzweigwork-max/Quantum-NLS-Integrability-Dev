import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalFourierKernel
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalJet

/-! The actual physical jet is a Gaussian image on the SAME physicalGaussianLaw.
This module does not yet assert its pseudo-covariance or covariance trace. -/
open MeasureTheory ProbabilityTheory
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume
open scoped ENNReal Topology
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

set_option backward.isDefEq.respectTransparency false in
/-- Same-law weighted transport realizes the literal finite jet as a Gaussian
vector, with zero mean and an integrable squared norm. -/
theorem physicalGaussian_weighted_jet_gaussian_centered
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (a : ℕ → ℝ) (x : ℝ) (J : ℕ) :
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    let X : SmoothPeriodic L → EuclideanSpace ℂ (Fin (J + 1)) := fun u =>
      WithLp.toLp 2 (fun j : Fin (J + 1) =>
        (Real.sqrt (a j) : ℂ) * iteratedDeriv j u.val.toFun x)
    Measurable X ∧ StronglyMeasurable X ∧ HasGaussianLaw X γ ∧
      (∀ ℓ : EuclideanSpace ℂ (Fin (J + 1)) →L[ℂ] ℂ, (∫ u, ℓ (X u) ∂γ) = 0) ∧
      Integrable (fun u => ‖X u‖ ^ 2) γ := by
  dsimp only
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  let X : SmoothPeriodic L → EuclideanSpace ℂ (Fin (J + 1)) := fun u =>
    WithLp.toLp 2 (fun j : Fin (J + 1) =>
      (Real.sqrt (a j) : ℂ) * iteratedDeriv j u.val.toFun x)
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  obtain ⟨hS, hdata⟩ := physicalGaussianLaw_cameronMartin p b hp hb sc hsc L hL 1 (by norm_num)
  let : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := hS
  obtain ⟨Γ, K, hprob, hK, hmap, hcoeff, hΓ, hG, hrest⟩ := hdata
  let : IsGaussian Γ := hG
  let D (j : Fin (J + 1)) : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℂ :=
    (physicalDerivativeFunctional hp0 hb hsc 1 hL j x).restrictScalars ℝ
  let A : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] EuclideanSpace ℂ (Fin (J + 1)) :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (J + 1) => ℂ)).symm.toContinuousLinearMap.restrictScalars ℝ).comp
      (ContinuousLinearMap.pi (fun j => (Real.sqrt (a j) : ℂ) • D j))
  have hKlaw : HasGaussianLaw K γ := by
    refine ⟨hK.aemeasurable, ?_⟩
    rw [hmap]
    exact hG
  have heq : (fun u => A (K u)) =ᵐ[γ] X := by
    filter_upwards [hcoeff] with u hu
    have hr : smoothFromCoefficients hp0 hb hsc 1 hL (K u) = u :=
      smoothFromCoefficients_eq_of_fourier hp0 hb hsc 1 hL (K u) u hu
    apply PiLp.ext
    intro j
    change (Real.sqrt (a j) : ℂ) * physicalDerivativeFunctional hp0 hb hsc 1 hL j x (K u) = _
    rw [physicalDerivativeFunctional_reconstruction, hr]
  have hXlaw : HasGaussianLaw X γ := (hKlaw.map_fun A).congr heq
  have hc : Continuous X := smoothPeriodic_continuous_weighted_jet L a x J
  refine ⟨hc.measurable, hc.stronglyMeasurable, hXlaw, ?_,
    hXlaw.memLp_two.integrable_norm_pow (by norm_num)⟩
  intro ℓ
  have hint : Integrable (fun c => ℓ (A c)) Γ :=
    ((ℓ.restrictScalars ℝ).comp A).integrable_comp IsGaussian.integrable_id
  have hmean : (∫ c, ℓ (A c) ∂Γ) = 0 := by
    apply Complex.ext
    · change RCLike.re (∫ c, ℓ (A c) ∂Γ) = 0
      rw [← integral_re hint]
      exact hrest.1 (Complex.reCLM.comp ((ℓ.restrictScalars ℝ).comp A))
    · change RCLike.im (∫ c, ℓ (A c) ∂Γ) = 0
      rw [← integral_im hint]
      exact hrest.1 (Complex.imCLM.comp ((ℓ.restrictScalars ℝ).comp A))
  rw [← hmean, ← hmap, integral_map hK.aemeasurable
    (by fun_prop : Continuous (fun c => ℓ (A c))).aestronglyMeasurable]
  exact integral_congr_ae (heq.fun_comp ℓ).symm

end NlsGge.InfiniteVolume.PositiveEnergy
