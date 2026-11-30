import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalSpatialTrace

open MeasureTheory ProbabilityTheory Filter
open NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal Topology ContDiff
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- The genuine spatial L² Hilbert vector, with its SAME physical Gaussian law,
a.e. representatives and the exact physical squared norm and covariance trace. -/
theorem physicalGaussian_absolute_localized_gaussian_proof
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχper : Function.Periodic χ L)
    (hχne : χ ≠ 0) (J₀ J : ℕ) :
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    let spatialMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 L)
    let I := {j : ℕ // j ∈ Finset.Icc J₀ J}
    let H := PiLp 2 (fun _ : I => Lp ℂ 2 spatialMeasure)
    letI : MeasurableSpace H := borel H
    letI : BorelSpace H := ⟨rfl⟩
    (∀ (u : SmoothPeriodic L) (j : ℕ), IntervalIntegrable
      (fun x => χ x ^ 2 * ‖iteratedDeriv j u.val.toFun x‖ ^ 2) volume 0 L) ∧
    ∃ X : SmoothPeriodic L → H,
      Measurable X ∧ StronglyMeasurable X ∧ HasGaussianLaw X γ ∧
      (∀ (u : SmoothPeriodic L) (j : I),
        (fun x : ℝ => (X u j) x) =ᵐ[spatialMeasure]
          (fun x => (Real.sqrt |β j.val| : ℂ) * (χ x : ℂ) * iteratedDeriv j.val u.val.toFun x)) ∧
      (∀ ℓ : H →L[ℂ] ℂ, (∫ u, ℓ (X u) ∂γ) = 0) ∧
      (∀ ℓ k : H →L[ℂ] ℂ, (∫ u, ℓ (X u) * k (X u) ∂γ) = 0) ∧
      (∀ u : SmoothPeriodic L, ‖X u‖ ^ 2 =
        ∑ j ∈ Finset.Icc J₀ J, |β j| *
          ∫ x in (0 : ℝ)..L, χ x ^ 2 * ‖iteratedDeriv j u.val.toFun x‖ ^ 2) ∧
      Summable (fun n : ℤ =>
        (∑ j ∈ Finset.Icc J₀ J, |β j| * physicalFrequency L n ^ (2 * j)) /
          evenSeries sc (physicalFrequency L n)) ∧
      Integrable (fun u => ‖X u‖ ^ 2) γ ∧
      (∫ u, ‖X u‖ ^ 2 ∂γ) = ((∫ x in (0 : ℝ)..L, χ x ^ 2) / L) * ∑' n : ℤ,
        (∑ j ∈ Finset.Icc J₀ J, |β j| * physicalFrequency L n ^ (2 * j)) /
          evenSeries sc (physicalFrequency L n) := by
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  let I := {j : ℕ // j ∈ Finset.Icc J₀ J}
  let H := PiLp 2 (fun _ : I => Lp ℂ 2 μ)
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  obtain ⟨X, hm, hs, hG, hrep, hc, hpseudo, hnorm, hi⟩ :=
    physicalGaussian_finite_spatial_gaussian p b hp hb sc hsc L hL χ hχ.continuous
      (fun j : I => j.val) (fun j : I => |β j.val|) (fun j => abs_nonneg _)
  refine ⟨fun u j => smoothPeriodic_localized_intervalIntegrable L χ hχ.continuous u j,
    X, hm, hs, hG, hrep, hc, hpseudo, ?_,
    physical_covariance_row_summable p b hp hb sc hsc L hL (fun j => |β j|) _, hi, ?_⟩
  · intro u
    rw [hnorm u]
    exact Finset.sum_coe_sort (Finset.Icc J₀ J) (fun j => |β j| *
      ∫ x in (0 : ℝ)..L, χ x ^ 2 * ‖iteratedDeriv j u.val.toFun x‖ ^ 2)
  · have ht := physicalGaussian_spatial_expected_norm_sq p b hp hb sc hsc L hL χ hχ.continuous
      (fun j : I => j.val) (fun j : I => |β j.val|) (fun j => abs_nonneg _) X hG hrep
    rw [ht]
    rw [Finset.sum_coe_sort (Finset.Icc J₀ J) (fun j => |β j| *
      ((∫ x in (0 : ℝ)..L, χ x ^ 2) / L) *
      ∑' n : ℤ, physicalFrequency L n ^ (2 * j) / evenSeries sc (physicalFrequency L n))]
    rw [physical_covariance_finite_sum_tsum p b hp hb sc hsc L hL, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp_rw [mul_div_assoc, tsum_mul_left]
    ring


end NlsGge.InfiniteVolume.PositiveEnergy
