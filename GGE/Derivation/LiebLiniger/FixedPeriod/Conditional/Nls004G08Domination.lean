import LiebLiniger.FixedPeriod.Conditional.Nls004G05Spectral
import NlsGge.Hierarchy.FullEnergySpectralIdentification38
import NlsGge.Schur.ActualSchurBallBridges38V1

/-!
# NLS-004 G08 P4: geometric energy dominates the gap actions

Support-only port of `fullEnergy38_ge_gapSum_window_uniform` and the reflected-label
bridge in `actualSchurBallIntegral_fullEnergy38`. The window constant is chosen before
all weight parameters. Integrability comes from `geomEnergy_eq_spectral`.

P3's `planeGapActionV` declaration is absent from the pinned base. The local notation
below expands its exact literal definition; it introduces no declaration or assumption.
Thus the second exported type uses that integral directly and is definitionally the
P4 design type when P3's definition is available. No new coefficient bound is used.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Analysis NlsGge.Pilot NlsGge.SpectralFoundations
  NlsGge.HierarchyRiccati.Core NlsGge.Schur MeasureTheory

/-- One absolute window constant works for every positive geometric scale, bounded
positive base sequence, cutoff, field, radius, and finite set of high labels. -/
theorem geomEnergy_ge_gapSum_window_uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ (b lo up : ℝ), 0 < b → 0 < lo → lo ≤ up →
      ∀ (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) (R : ℝ), 1 ≤ R →
      ∀ hu : SobolevSquareSummable 1 (physicalFourier (planeL2 N z)),
      ‖physicalSobolevL2 1 (planeL2 N z) hu‖ ≤ R →
      ∀ S : Finset ℤ, (∀ n ∈ S, K * R ^ 2 ≤ |(n : ℝ)|) →
      ∑ n ∈ S, (2 / Real.pi) * ∫ x in actualGapLowerE02_38 (planeL2 N z) n..
          actualGapUpperE02_38 (planeL2 N z) n,
        V b d.val (2 * x) * actualGapHeightE02_38 (planeL2 N z) x ≤
        geomEnergy b d.val N z := by
  obtain ⟨K, C, hK, hC, hwindow⟩ := actualBoxWindow_uniform_E02_38
  refine ⟨K, hK, fun b lo up hb hlo hlu d N z R hR hu hnorm S hS => ?_⟩
  have hall :
      ∑ n ∈ S, (2 / Real.pi) * ∫ x in actualGapLowerAllE02_38 (planeL2 N z) n..
          actualGapUpperAllE02_38 (planeL2 N z) n,
        V b d.val (2 * x) * actualGapHeightE02_38 (planeL2 N z) x ≤
        geomEnergy b d.val N z := by
    obtain ⟨hint, heq⟩ := geomEnergy_eq_spectral lo up b hb hlo hlu d N z
    rw [heq, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine gapSum_le_integral38 (planeL2 N z) _ hint (fun x => ?_) S
    exact mul_nonneg (V_pos lo up b hlo hlu d (2 * x)).le
      (actualGapHeightE02_38_nonneg _ _)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_)) hall
  obtain ⟨hbox, hdelta, hwin⟩ := hwindow R hR (planeL2 N z) hu hnorm n (hS n hn)
  have hnpos : 0 < |(n : ℝ)| := lt_of_lt_of_le (by positivity) (hS n hn)
  obtain ⟨hl, hu, -⟩ := actualGapLabels_agree_E02_38 (planeL2 N z) n
    (C * R ^ 2 / |(n : ℝ)|) (by positivity) hdelta hbox hwin
  rw [hl, hu]

-- Exact expansion of the P3 definition, with no exported duplicate name.
local notation "planeGapActionV" =>
  (fun (b : ℝ) (c : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) (n : ℤ) =>
    (2 / Real.pi) * ∫ x in actualGapLowerE02_38 (planeField38 N z) (-n)..
      actualGapUpperE02_38 (planeField38 N z) (-n),
      V b c (2 * x) * actualGapHeightE02_38 (planeField38 N z) x)

/-- The uniform window bound at `K2` gives the Schur-side gap domination at any
larger positive `K`, on every open plane H¹ ball. The labels are reflected. -/
theorem geomEnergy_dominates_planeGapActionV
    (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (K K2 : ℝ) (hK2 : 0 < K2) (hKK2 : K2 ≤ K) (hK : 0 < K)
    (hwin : ∀ (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) (R : ℝ),
      1 ≤ R → ∀ hu : SobolevSquareSummable 1 (physicalFourier (planeL2 N z)),
      ‖physicalSobolevL2 1 (planeL2 N z) hu‖ ≤ R →
      ∀ S : Finset ℤ, (∀ n ∈ S, K2 * R ^ 2 ≤ |(n : ℝ)|) →
      ∑ n ∈ S, (2 / Real.pi) * ∫ x in actualGapLowerE02_38 (planeL2 N z) n..
          actualGapUpperE02_38 (planeL2 N z) n,
        V b d.val (2 * x) * actualGapHeightE02_38 (planeL2 N z) x ≤
        geomEnergy b d.val N z) :
    ∀ (d : BoundedCoefficients lo up) (R : ℝ), 1 ≤ R → ∀ (N : ℕ) (z : FourierPlane N),
      planeH1Norm38 N z < R → ∀ S : Finset ℤ,
      (∀ n ∈ S, K * R ^ 3 ≤ |(n : ℝ)| ∧ |n| ≤ (N : ℤ)) →
      ∑ n ∈ S, planeGapActionV b d.val N z n ≤ geomEnergy b d.val N z := by
  intro d R hR N z hz S hS
  have hsum : SobolevSquareSummable 1 (physicalFourier (planeL2 N z)) := by
    rw [← planeField38_eq_planeL2]
    exact physicalH1ComplexCarrierToL2Actual22_sobolevSquareSummable _
  have hnorm : ‖physicalSobolevL2 1 (planeL2 N z) hsum‖ ≤ R := by
    rw [← planeH1Norm38_eq_physicalSobolev N z hsum]
    exact hz.le
  have hR2 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have hS' : ∀ m ∈ S.image (fun n => -n), K2 * R ^ 2 ≤ |(m : ℝ)| := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    rw [Int.cast_neg, abs_neg]
    exact (mul_le_mul hKK2 hR2 (by positivity) hK.le).trans (hS n hn).1
  have hW := hwin d N z R hR hsum hnorm (S.image (fun n => -n)) hS'
  rw [Finset.sum_image (fun a _ b _ h => neg_injective h)] at hW
  refine le_trans (le_of_eq ?_) hW
  exact Finset.sum_congr rfl fun n _ => by simp only [planeField38_eq_planeL2]

end LiebLiniger.FixedPeriod.Conditional.Nls004
