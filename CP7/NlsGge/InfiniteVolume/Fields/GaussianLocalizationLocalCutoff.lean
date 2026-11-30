import NlsGge.InfiniteVolume.Fields.GaussianLocalizationDefinitions
import NlsGge.InfiniteVolume.Fields.FourierLocalization
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishClosed

/-! Arbitrary compact Gevrey localizers are finite on the actual local weighted
carrier, derived from its defining padded cutoffs and cross-circle multiplication. -/
set_option autoImplicit false
open Set
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed

theorem localWeighted_cutoff_finite {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) (sys : GevreyCutoffSystem σ)
    (s : ℝ) {χ : ℝ → ℝ} (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ)
    {T : ℝ} (hT : 0 < T)
    (u : LocalSpace sys (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s)) :
    cellWeightedNormSq (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T
      (fun x => (χ x : ℂ) * u.val.toFun x) < ⊤ := by
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let w := convexSobolevWeight hp₀ hsc s
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
  let m : ℕ := ⌈R⌉₊
  have hbound : ∀ x ∈ tsupport χ, |x| ≤ (m : ℝ) := by
    intro x hx
    have hxR := hR hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxR
    exact hxR.trans (Nat.le_ceil R)
  let z := localCoords sys w u m
  let f := convexFieldOfCoeffs hp₀ hb hsc s (sys.T_pos m) z
  obtain ⟨a, ha⟩ := sys.cell m
  have hf : ∀ x ∈ Ioo a (a + sys.T m), f x = cutoffLocalization sys m u.val.toFun x := by
    apply periodic_eq_cell_of_coeff (sys.T_pos m)
      f (cutoffLocalization sys m u.val.toFun)
      (convexFieldOfCoeffs_contDiff hp₀ hb hsc s (sys.T_pos m) z).continuous
      (convexFieldOfCoeffs_periodic hp₀ hb hsc s (sys.T_pos m) z)
      (cutoffLocalization_continuous sys m u.val)
      ((cutoffLocalization_tsupport_subset sys m _).trans ha)
    intro n
    rw [periodicFourierCoeff_convexFieldOfCoeffs]
    rfl
  have heq : (fun x => (χ x : ℂ) * f (x + 0)) = fun x => (χ x : ℂ) * u.val.toFun x := by
    funext x
    rw [add_zero]
    by_cases hx : χ x = 0
    · rw [hx, Complex.ofReal_zero, zero_mul, zero_mul]
    have hxχ : x ∈ tsupport χ := subset_tsupport _ hx
    have hone := sys.eq_one m x (hbound x hxχ)
    have hxs : x ∈ tsupport (sys.ζ m) := subset_tsupport _ (by change sys.ζ m x ≠ 0; rw [hone]; exact one_ne_zero)
    rw [hf x (ha hxs)]
    simp only [cutoffLocalization, hone, Complex.ofReal_one, one_mul]
  obtain ⟨A, hA⟩ := exists_convex_multiplication hp hb hsc hσ hσp hχ hc hT (sys.T_pos m) s 0
  have hcoeff : (A z : ℤ → ℂ) = cellFourierCoeff T (fun x => (χ x : ℂ) * u.val.toFun x) := by
    funext n
    rw [hA, heq]
  change coeffNormSq w T _ < ⊤
  rw [← hcoeff, coeffNormSq_eq]
  exact ENNReal.ofReal_lt_top

end NlsGge.Thermodynamic.GaussianLocalization
