import NlsGge.InfiniteVolume.PositiveEnergy.GaussianSpatialLp
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianWeightedProper

/-! Genuine finite spatial L² Gaussian images of the same physical law. -/
open MeasureTheory ProbabilityTheory
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Probability
open scoped ENNReal Topology
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

set_option backward.isDefEq.respectTransparency false in
theorem physicalGaussian_finite_spatial_gaussian
    {I : Type*} [Fintype I]
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (k : I → ℕ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) :
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
    let H := PiLp 2 (fun _ : I => Lp ℂ 2 μ)
    letI : MeasurableSpace H := borel H
    letI : BorelSpace H := ⟨rfl⟩
    ∃ X : SmoothPeriodic L → H,
      Measurable X ∧ StronglyMeasurable X ∧ HasGaussianLaw X γ ∧
      (∀ (u : SmoothPeriodic L) (i : I), (fun x : ℝ => (X u i) x) =ᵐ[μ]
        (fun x => (Real.sqrt (r i) : ℂ) * (χ x : ℂ) * iteratedDeriv (k i) u.val.toFun x)) ∧
      (∀ ℓ : H →L[ℂ] ℂ, (∫ u, ℓ (X u) ∂γ) = 0) ∧
      (∀ ℓ q : H →L[ℂ] ℂ, (∫ u, ℓ (X u) * q (X u) ∂γ) = 0) ∧
      (∀ u : SmoothPeriodic L, ‖X u‖ ^ 2 =
        ∑ i, r i * ∫ x in (0 : ℝ)..L, χ x ^ 2 * ‖iteratedDeriv (k i) u.val.toFun x‖ ^ 2) ∧
      Integrable (fun u => ‖X u‖ ^ 2) γ := by
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  let H := PiLp 2 (fun _ : I => Lp ℂ 2 μ)
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology H := by dsimp only [H, μ]; infer_instance
  let X : SmoothPeriodic L → H := fun u => WithLp.toLp 2
    (fun i : I => (Real.sqrt (r i) : ℂ) • smoothPeriodicLocalizedLp L hL χ hχ (k i) u)
  have hcont : Continuous X := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi (fun i =>
      (smoothPeriodic_continuous_localized_Lp L hL χ hχ (k i)).const_smul (Real.sqrt (r i) : ℂ)))
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  obtain ⟨hS, hdata⟩ := physicalGaussianLaw_cameronMartin p b hp hb sc hsc L hL 1 (by norm_num)
  let : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := hS
  obtain ⟨Γ, K, hprob, hK, hmap, hcoeff, hΓ, hG, hrest⟩ := hdata
  let : IsGaussian Γ := hG
  let χc : C(Set.Icc (0 : ℝ) L, ℂ) :=
    ⟨fun x => (χ x : ℂ), Complex.continuous_ofReal.comp (hχ.comp continuous_subtype_val)⟩
  let W (i : I) : WeightedCircle (convexSobolevWeight hp0 hsc 1) L →L[ℂ] Lp ℂ 2 μ :=
    (compactIntervalToSpatialLp L hL).comp
      ((ContinuousLinearMap.mul ℂ _ χc).comp (weightedDerivativeCompact hp0 hb hsc 1 hL (k i)))
  let A : WeightedCircle (convexSobolevWeight hp0 hsc 1) L →L[ℂ] H :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => Lp ℂ 2 μ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun i => (Real.sqrt (r i) : ℂ) • W i))
  have hKlaw : HasGaussianLaw K γ := by
    refine ⟨hK.aemeasurable, ?_⟩
    rw [hmap]
    exact hG
  have heq : (fun u => A (K u)) =ᵐ[γ] X := by
    filter_upwards [hcoeff] with u hu
    have he : smoothFromCoefficients hp0 hb hsc 1 hL (K u) = u :=
      smoothFromCoefficients_eq_of_fourier hp0 hb hsc 1 hL (K u) u hu
    apply PiLp.ext
    intro i
    change (Real.sqrt (r i) : ℂ) •
      (compactIntervalToSpatialLp L hL (χc * weightedDerivativeCompact hp0 hb hsc 1 hL (k i) (K u))) = _
    congr 2
    ext x
    change (χ x : ℂ) * weightedDerivativeCompact hp0 hb hsc 1 hL (k i) (K u) x = _
    rw [weightedDerivativeCompact_apply, he]
    rfl
  have hXlaw : HasGaussianLaw X γ := (hKlaw.map_fun (A.restrictScalars ℝ)).congr heq
  refine ⟨X, hcont.measurable, hcont.stronglyMeasurable, hXlaw, ?_, ?_, ?_, ?_,
    hXlaw.memLp_two.integrable_norm_pow (by norm_num)⟩
  · intro u i
    have he : (fun x : ℝ => (X u i) x) =ᵐ[μ]
        (fun x => (Real.sqrt (r i) : ℂ) • (smoothPeriodicLocalizedLp L hL χ hχ (k i) u) x) :=
      Lp.coeFn_smul _ _
    filter_upwards [he, smoothPeriodicLocalizedLp_rep L hL χ hχ (k i) u] with x hx hx'
    rw [hx, hx', smul_eq_mul, mul_assoc]
  · intro ℓ
    let B : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℂ := (ℓ.comp A).restrictScalars ℝ
    have hint : Integrable (fun c : GaussianHilbert (evenSeries sc) L 1 => ℓ (A c)) Γ :=
      B.integrable_comp IsGaussian.integrable_id
    have hmean : (∫ c : GaussianHilbert (evenSeries sc) L 1, ℓ (A c) ∂Γ) = 0 := by
      apply Complex.ext
      · change RCLike.re (∫ c, ℓ (A c) ∂Γ) = 0
        rw [← integral_re hint]
        exact hrest.1 (Complex.reCLM.comp ((ℓ.comp A).restrictScalars ℝ))
      · change RCLike.im (∫ c, ℓ (A c) ∂Γ) = 0
        rw [← integral_im hint]
        exact hrest.1 (Complex.imCLM.comp ((ℓ.comp A).restrictScalars ℝ))
    rw [← hmean, ← hmap, integral_map hK.aemeasurable
      (by fun_prop : Continuous (fun c : GaussianHilbert (evenSeries sc) L 1 => ℓ (A c))).aestronglyMeasurable]
    exact integral_congr_ae (heq.fun_comp ℓ).symm
  · intro ℓ q
    calc
      _ = ∫ u, ℓ (A (K u)) * q (A (K u)) ∂γ :=
        integral_congr_ae ((heq.fun_comp ℓ).mul (heq.fun_comp q)).symm
      _ = ∫ c : GaussianHilbert (evenSeries sc) L 1, ℓ (A c) * q (A c) ∂Γ := by
        rw [← hmap, integral_map hK.aemeasurable (by fun_prop : Continuous
          (fun c : GaussianHilbert (evenSeries sc) L 1 => ℓ (A c) * q (A c))).aestronglyMeasurable]
      _ = 0 := physicalWeightedGaussian_complex_proper (evenSeries sc) L 1 Γ hΓ hrest.1
        (ℓ.comp A) (q.comp A)
  · intro u
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i hi
    change ‖(Real.sqrt (r i) : ℂ) • smoothPeriodicLocalizedLp L hL χ hχ (k i) u‖ ^ 2 = _
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hr i), smoothPeriodicLocalizedLp_norm_sq]

end NlsGge.InfiniteVolume.PositiveEnergy
