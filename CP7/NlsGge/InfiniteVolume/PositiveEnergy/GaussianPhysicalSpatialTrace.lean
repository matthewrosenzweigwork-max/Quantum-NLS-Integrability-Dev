import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalSpatialLaw
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalDerivativeMoments

/-! Fubini computation of the spatial Gaussian covariance trace. Integrability
of the product-space observable is proved before the order of integration changes. -/
open MeasureTheory ProbabilityTheory Filter
open NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal Topology
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

theorem physicalGaussian_spatial_expected_norm_sq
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
    ∀ (X : SmoothPeriodic L → H) (hX : HasGaussianLaw X γ)
      (hrep : ∀ (u : SmoothPeriodic L) (i : I), (fun x : ℝ => (X u i) x) =ᵐ[μ]
        (fun x => (Real.sqrt (r i) : ℂ) * (χ x : ℂ) * iteratedDeriv (k i) u.val.toFun x)),
      (∫ u, ‖X u‖ ^ 2 ∂γ) = ∑ i, r i * ((∫ x in (0 : ℝ)..L, χ x ^ 2) / L) *
        ∑' n : ℤ, physicalFrequency L n ^ (2 * k i) / evenSeries sc (physicalFrequency L n) := by
  intro γ μ H X hX hrep
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : IsProbabilityMeasure γ := (physicalGaussianLaw_characterization p b hp hb sc hsc L hL).1
  let : MeasurableSpace (Lp ℂ 2 μ) := borel _
  let : BorelSpace (Lp ℂ 2 μ) := ⟨rfl⟩
  have hcoord (i : I) : HasGaussianLaw (fun u => X u i) γ :=
    hX.map_fun ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => Lp ℂ 2 μ) i).restrictScalars ℝ)
  have hi (i : I) : Integrable (fun u => ‖X u i‖ ^ 2) γ :=
    (hcoord i).memLp_two.integrable_norm_pow (by norm_num)
  have he (i : I) : (∫ u, ‖X u i‖ ^ 2 ∂γ) =
      r i * ((∫ x in (0 : ℝ)..L, χ x ^ 2) / L) *
        ∑' n : ℤ, physicalFrequency L n ^ (2 * k i) / evenSeries sc (physicalFrequency L n) := by
    let f : SmoothPeriodic L × ℝ → ℝ := fun q =>
      (r i * χ q.2 ^ 2) * ‖iteratedDeriv (k i) q.1.val.toFun q.2‖ ^ 2
    have hf0 (q) : 0 ≤ f q := mul_nonneg (mul_nonneg (hr i) (sq_nonneg _)) (sq_nonneg _)
    have hnorm (u : SmoothPeriodic L) : ‖X u i‖ ^ 2 = ∫ x : ℝ, f (u, x) ∂μ := by
      rw [spatialLp_norm_sq_integral]
      apply integral_congr_ae
      filter_upwards [hrep u i] with x hx
      rw [hx, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
        Real.sq_sqrt (hr i), sq_abs]
    have hf : Integrable f (γ.prod μ) := by
      apply (integrable_prod_iff (show AEStronglyMeasurable f (γ.prod μ) from
        (show Continuous f from
          (continuous_const.mul ((hχ.comp continuous_snd).pow 2)).mul
            ((smoothPeriodic_continuous_iterated_eval L (k i)).norm.pow 2)).aestronglyMeasurable)).mpr
      constructor
      · exact Eventually.of_forall fun u => by
          have hh := (smoothPeriodic_localized_intervalIntegrable L χ hχ u (k i)).const_mul (r i)
          have hh' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hh
          change Integrable (fun x => r i * (χ x ^ 2 * ‖iteratedDeriv (k i) u.val.toFun x‖ ^ 2)) μ at hh'
          simpa only [f, mul_assoc] using hh'
      · have hh : (fun u => ∫ x, ‖f (u, x)‖ ∂μ) = (fun u => ‖X u i‖ ^ 2) := by
          funext u
          simp only [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
          exact (hnorm u).symm
        rw [hh]
        exact hi i
    calc
      _ = ∫ u, ∫ x, f (u, x) ∂μ ∂γ := by simp_rw [hnorm]
      _ = ∫ x, ∫ u, f (u, x) ∂γ ∂μ := integral_integral_swap hf
      _ = ∫ x, (r i * χ x ^ 2) * (L⁻¹ *
          ∑' n : ℤ, physicalFrequency L n ^ (2 * k i) / evenSeries sc (physicalFrequency L n)) ∂μ := by
        congr 1
        funext x
        dsimp only [f]
        rw [integral_const_mul]
        exact congrArg ((r i * χ x ^ 2) * ·)
          ((physicalGaussian_derivative_second_moments p b hp hb sc hsc L hL x).2 (k i)).2
      _ = _ := by
        rw [integral_mul_const, integral_const_mul]
        have hc : (∫ x, χ x ^ 2 ∂μ) = ∫ x in (0 : ℝ)..L, χ x ^ 2 :=
          (intervalIntegral.integral_of_le hL.le).symm
        rw [hc]
        ring
  have hnormX (u : SmoothPeriodic L) : ‖X u‖ ^ 2 = ∑ i, ‖X u i‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 (fun _ : I => Lp ℂ 2 μ) (X u)
  simp_rw [hnormX]
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  exact Finset.sum_congr rfl (fun i _ => he i)

end NlsGge.InfiniteVolume.PositiveEnergy
