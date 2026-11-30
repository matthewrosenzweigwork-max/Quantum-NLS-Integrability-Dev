import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Convex.Integral
import NlsGge.Herglotz38.TruncatedSymmetrizationE02_38

set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Convolution

namespace NlsGge.Signed.Periodic

/-- The tangent line to a differentiable convex function lies below the function. -/
theorem convex_tangent_le {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hconv : ConvexOn ℝ Set.univ H) (x y : ℝ) :
    H x + deriv H x * (y - x) ≤ H y := by
  have hD : Differentiable ℝ H := hH.differentiable (by norm_num)
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have h := hconv.deriv_le_slope (Set.mem_univ x) (Set.mem_univ y) hxy (hD x)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h
    linarith
  · rw [hxy]
    simp
  · have h := hconv.slope_le_deriv (Set.mem_univ y) (Set.mem_univ x) hxy (hD x)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h
    linarith

/-- A truncated Hilbert pairing is half the double integral of its antisymmetric part.
The sole analytic premise is integrability of the first-order product kernel; no spectral or gap
objects occur in the statement. -/
theorem truncatedHilbert_pairing_eq_half_symmetrized
    (v φ : ℝ → ℝ) (δ : ℝ)
    (hG : Integrable
      (fun p : ℝ × ℝ => φ p.1 * NlsGge.SpectralFoundations.truncKernelE02_38 v δ p)
      (volume.prod volume)) :
    (∫ l : ℝ, φ l * v l * ∫ t in {t | δ < |t - l|}, v t / (l - t)) =
      (1 / 2 : ℝ) * ∫ p : ℝ × ℝ,
        (φ p.1 - φ p.2) * NlsGge.SpectralFoundations.truncKernelE02_38 v δ p := by
  let K := NlsGge.SpectralFoundations.truncKernelE02_38 v δ
  let G : ℝ × ℝ → ℝ := fun p => φ p.1 * K p
  have hpair :
      (∫ l : ℝ, φ l * v l * ∫ t in {t | δ < |t - l|}, v t / (l - t)) = ∫ p, G p := by
    rw [Measure.volume_eq_prod, integral_prod G hG]
    apply integral_congr_ae
    filter_upwards with l
    have hS : MeasurableSet {t : ℝ | δ < |t - l|} :=
      measurableSet_lt measurable_const ((continuous_id.sub continuous_const).abs.measurable)
    rw [← integral_indicator hS, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [G, K, NlsGge.SpectralFoundations.truncKernelE02_38,
      Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> ring
  have hswap : ∫ p, G p = ∫ p, -(φ p.2 * K p) := by
    rw [Measure.volume_eq_prod, ← integral_prod_swap]
    apply integral_congr_ae
    filter_upwards with p
    simp only [G, Prod.fst_swap]
    rw [show K p.swap = NlsGge.SpectralFoundations.truncKernelE02_38 v δ p.swap from rfl,
      NlsGge.SpectralFoundations.truncKernelE02_38_swap]
    ring
  have hH : Integrable (fun p : ℝ × ℝ => φ p.2 * K p) (volume.prod volume) := by
    have hs := hG.swap
    have hEq : (fun p : ℝ × ℝ => φ p.2 * K p) = fun p => -((G ∘ Prod.swap) p) := by
      funext p
      simp only [Function.comp, G, Prod.fst_swap]
      rw [show K p.swap = NlsGge.SpectralFoundations.truncKernelE02_38 v δ p.swap from rfl,
        NlsGge.SpectralFoundations.truncKernelE02_38_swap]
      ring
    rw [hEq]
    exact hs.neg
  have htwo : 2 * ∫ p, G p = ∫ p, (φ p.1 - φ p.2) * K p := by
    have hneg : ∫ p, -(φ p.2 * K p) = -∫ p, φ p.2 * K p := integral_neg _
    calc
      2 * ∫ p, G p = (∫ p, G p) + ∫ p, -(φ p.2 * K p) := by rw [← hswap]; ring
      _ = ∫ p, (G p + -(φ p.2 * K p)) := (integral_add hG hH.neg).symm
      _ = ∫ p, (φ p.1 - φ p.2) * K p := by
        apply integral_congr_ae
        filter_upwards with p
        simp only [G]
        ring
  rw [hpair]
  nlinarith [htwo]

/-- A globally `C¹` convex real function has globally smooth convex approximants, uniformly close
on any prescribed compact interval. The approximants are convolutions with nonnegative normalized
compactly supported smooth bumps. -/
theorem exists_smooth_convex_approx_on_Icc
    (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H) (hconv : ConvexOn ℝ Set.univ H)
    (R ε : ℝ) (hε : 0 < ε) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ ConvexOn ℝ Set.univ G ∧
      ∀ x ∈ Set.Icc (-R) R, |G x - H x| < ε := by
  let K := Set.Icc (-(R + 1)) (R + 1)
  have hK : IsCompact K := isCompact_Icc
  have hUC : UniformContinuousOn H K := hK.uniformContinuousOn_of_continuous hH.continuous.continuousOn
  obtain ⟨δ, hδ, hδmod⟩ :=
    (Metric.uniformContinuousOn_iff.mp hUC) (ε / 2) (half_pos hε)
  let r := min (δ / 2) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hrone : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let ψ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by linarith, by linarith⟩
  let κ : ℝ → ℝ := ψ.normed (volume : Measure ℝ)
  let G : ℝ → ℝ := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H
  have hκc : Continuous κ := by
    dsimp [κ]
    exact ψ.continuous_normed
  have hκcs : HasCompactSupport κ := by
    dsimp [κ]
    exact ψ.hasCompactSupport_normed
  have hGsmooth : ContDiff ℝ ∞ G := by
    change ContDiff ℝ ∞
      (ψ.normed (volume : Measure ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H)
    exact ψ.hasCompactSupport_normed.contDiff_convolution_left _ ψ.contDiff_normed
      hH.continuous.locallyIntegrable
  have hI (x : ℝ) : Integrable (fun z : ℝ => κ z • H (x - z)) := by
    have hc : Continuous (fun z : ℝ => κ z • H (x - z)) :=
      hκc.smul (hH.continuous.comp (continuous_const.sub continuous_id))
    exact hc.integrable_of_hasCompactSupport hκcs.smul_right
  have hconvex (z : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ => H (x - z)) := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ p q hp hq hpq
    have harg : p • (a - z) + q • (b - z) = p • a + q • b - z := by
      simp only [smul_eq_mul]
      calc
        p * (a - z) + q * (b - z) = p * a + q * b - (p + q) * z := by ring
        _ = p * a + q * b - z := by rw [hpq, one_mul]
    change H ((p • a + q • b) - z) ≤ _
    rw [← harg]
    exact hconv.2 (Set.mem_univ (a - z)) (Set.mem_univ (b - z)) hp hq hpq
  have hGconvex : ConvexOn ℝ Set.univ G := by
    change ConvexOn ℝ Set.univ (fun x : ℝ => ∫ z, κ z • H (x - z) ∂(volume : Measure ℝ))
    apply integral_convexOn_of_integrand_ae convex_univ (Eventually.of_forall fun z => ?_)
      (fun x _ => hI x)
    exact (hconvex z).smul (ψ.nonneg_normed (μ := volume) z)
  have hball (x : ℝ) (hx : x ∈ Set.Icc (-R) R) (y : ℝ)
      (hy : y ∈ Metric.ball x ψ.rOut) : dist (H y) (H x) ≤ ε / 2 := by
    have hyDist : dist y x < ψ.rOut := Metric.mem_ball.mp hy
    have hyAbs : |y - x| < r := by simpa [Real.dist_eq, ψ] using hyDist
    have hylo : -r < y - x := (abs_lt.mp hyAbs).1
    have hyhi : y - x < r := (abs_lt.mp hyAbs).2
    have hxK : x ∈ K := by
      simp only [K, Set.mem_Icc]
      constructor <;> linarith [hx.1, hx.2]
    have hyK : y ∈ K := by
      simp only [K, Set.mem_Icc]
      constructor <;> linarith [hx.1, hx.2, hylo, hyhi, hrone]
    have hdist : dist x y < δ := by
      calc
        dist x y = dist y x := dist_comm _ _
        _ < ψ.rOut := hyDist
        _ < δ := by simpa [ψ] using hrδ
    calc
      dist (H y) (H x) = dist (H x) (H y) := dist_comm _ _
      _ ≤ ε / 2 := (hδmod x hxK y hyK hdist).le
  have happrox (x : ℝ) (hx : x ∈ Set.Icc (-R) R) : |G x - H x| < ε := by
    have hdist : dist (G x) (H x) ≤ ε / 2 := by
      change dist
        ((ψ.normed (volume : Measure ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) x)
        (H x) ≤ _
      exact ψ.dist_normed_convolution_le hH.continuous.aestronglyMeasurable (hball x hx)
    have habs : |G x - H x| ≤ ε / 2 := by simpa [Real.dist_eq] using hdist
    linarith
  exact ⟨G, hGsmooth, hGconvex, happrox⟩

end NlsGge.Signed.Periodic
