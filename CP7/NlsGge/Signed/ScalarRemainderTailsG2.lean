import NlsGge.InfiniteVolume.PositiveEnergy.Conjunct3Weighted

/-!
# FP-10: periodic (single mode `m = 0`) derivative bounds — MO-15 Conjunct3 pattern with multiplier `1` (hard-chain, round 37)

* `periodicTrig_deriv_le`: on a finite plane, the line derivative of the unlocalized remainder is bounded by
  `Σ_k L^{-k} Σ_{paths × slots} T_{j,k,L}(0, βpol)` (certified `finite_plane_deriv_le` with the single wave of frequency 0, then
  certified `polBound_sum_le` at `m' = 0`, weight 1; no truncation);
* `periodicWeighted_G2`: the same bound for the Fréchet derivative at every point of the weighted space, in every direction (certified
  continuity argument of `weighted_G2`, `finite_step` replaced by the exact periodic plane step).
-/

set_option autoImplicit false
open scoped ENNReal ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive NlsGge.Hierarchy.Positive.FourierWords NlsGge.InfiniteVolume
open NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic NlsGge.Hierarchy.Positive.WordSymbol
open NlsGge.Signed

noncomputable section

theorem periodicTrig_deriv_le {L : ℝ} (hL : 0 < L) (cc hh : ℤ → ℂ) {S : Finset ℤ} (βc βh : ℤ → ℝ)
    (hc : ∀ n, ‖cc n‖ ≤ βc n) (hhh : ∀ n, ‖hh n‖ ≤ βh n) (hc0 : ∀ n, 0 ≤ βc n)
    (hh0 : ∀ n, 0 ≤ βh n) (hce : ∀ n, βc (-n) = βc n) (hhe : ∀ n, βh (-n) = βh n) (j : ℕ) {g' : ℝ}
    (hg : HasDerivAt (fun t : ℝ => localizedRemainder j (fun _ => (1 : ℝ)) L
      (fourierSeries (aff (planeCoeff L cc (S := S)) (planeCoeff L hh (S := S)) t) (planeFreq L))) g' 0) :
    ENNReal.ofReal |g'| ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) *
        ∑ x : Paths k × Fin (2 * k + 2), sectorT j k L 0 (betaPol βc βh x.2) := by
  have hb := finite_plane_deriv_le hL (planeCoeff L cc (S := S)) (planeCoeff L hh (S := S)) (planeFreq L)
    (fun n => ⟨(n : ℤ), rfl⟩) (fun _ : Unit => (1 : ℂ)) (fun _ => (0 : ℝ)) (fun _ => ⟨0, by simp⟩)
    (φ := fun _ => (1 : ℝ)) contDiff_const (fun _ => rfl)
    (fun x => by simp [NlsGge.Hierarchy.Positive.DerivativePlacement.planeWave]) j hg
  simp only [Finset.univ_unique, Finset.sum_singleton, norm_one] at hb
  have e := polBound_sum_le hL cc hh (S := S) βc βh hc hhh hc0 hh0 hce hhe j 0 1 zero_le_one
  have hf : freq L 0 = 0 := by simp [freq]
  rw [hf] at e
  refine (ENNReal.ofReal_le_ofReal hb).trans (e.trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_one, inv_pow]

variable {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc) (s : ℝ)
  {T : ℝ} (hT : 0 < T)

include hb hT in
/-- Periodic finite-plane step (exact multiplier `1`). -/
theorem periodic_finite_step (j N : ℕ) (c h : WeightedCircle (convexSobolevWeight hp hS s) T) :
    ENNReal.ofReal |((integralCLM (fun _ => (1 : ℝ)) continuous_const hT).comp
        (fderiv ℝ (remainderPoly hp hb hS s hT j)
          (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c)))
        (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h)| ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((T ^ k)⁻¹) *
        ∑ x : Paths k × Fin (2 * k + 2), sectorT j k T 0
          (betaPol (fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖)
            (fun t => max ‖(h : ℤ → ℂ) t‖ ‖(h : ℤ → ℂ) (-t)‖) x.2) := by
  set x := NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c with hx
  set y := NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h with hy
  have hD := deriv_functional hp hb hS s hT (fun _ => (1 : ℝ)) continuous_const j x
  have hline : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    simpa using this
  have hD' : HasFDerivAt (𝕜 := ℝ) (fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
      weightedRemainder hp hb hS s hT j (fun _ => (1 : ℝ)) v)
      ((integralCLM (fun _ => (1 : ℝ)) continuous_const hT).comp
        (fderiv ℝ (remainderPoly hp hb hS s hT j) x)) ((fun t : ℝ => x + t • y) 0) := by
    simpa using hD
  have hcomp := hD'.comp_hasDerivAt (0 : ℝ) hline
  have hfun : ((fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
      weightedRemainder hp hb hS s hT j (fun _ => (1 : ℝ)) v) ∘ fun t : ℝ => x + t • y) = fun t : ℝ =>
      localizedRemainder j (fun _ => (1 : ℝ)) T (fourierSeries
        (aff (planeCoeff T (c : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N))
          (planeCoeff T (h : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N)) t) (planeFreq T)) :=
    funext fun t => remainder_proj_affine hp hb hS s hT (fun _ => (1 : ℝ)) j c h N t
  rw [hfun] at hcomp
  exact periodicTrig_deriv_le hT (c : ℤ → ℂ) (h : ℤ → ℂ)
    (S := NlsGge.Pilot.symmetricModes N)
    (fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖) (fun t => max ‖(h : ℤ → ℂ) t‖ ‖(h : ℤ → ℂ) (-t)‖)
    (fun t => le_max_left _ _) (fun t => le_max_left _ _)
    (fun t => (norm_nonneg _).trans (le_max_left _ _)) (fun t => (norm_nonneg _).trans (le_max_left _ _))
    (fun t => by simp [max_comm]) (fun t => by simp [max_comm]) j hcomp

include hb hT in
/-- **Periodic `weighted_G2`**: Fréchet-derivative bound at every point and direction of the weighted space. -/
theorem periodicWeighted_G2 (j : ℕ) (c h : WeightedCircle (convexSobolevWeight hp hS s) T)
    {Λ : WeightedCircle (convexSobolevWeight hp hS s) T →L[ℝ] ℝ}
    (hΛ : HasFDerivAt (𝕜 := ℝ) (fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
      weightedRemainder hp hb hS s hT j (fun _ => (1 : ℝ)) v) Λ c) :
    ENNReal.ofReal |Λ h| ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((T ^ k)⁻¹) *
        ∑ x : Paths k × Fin (2 * k + 2), sectorT j k T 0
          (betaPol (fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖)
            (fun t => max ‖(h : ℤ → ℂ) t‖ ‖(h : ℤ → ℂ) (-t)‖) x.2) := by
  set R := fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
      weightedRemainder hp hb hS s hT j (fun _ => (1 : ℝ)) v with hR
  have hC1 : ContDiff ℝ 1 R :=
    weightedRemainder_contDiff hp hb hS s hT _ continuous_const j
  have hfd : ∀ x, fderiv ℝ R x =
      (integralCLM (fun _ => (1 : ℝ)) continuous_const hT).comp
        (fderiv ℝ (remainderPoly hp hb hS s hT j) x) := fun x =>
    (deriv_functional hp hb hS s hT _ continuous_const j x).fderiv
  have hΛeq : Λ = fderiv ℝ R c := hΛ.fderiv.symm
  have hcont : Continuous (fun q : WeightedCircle (convexSobolevWeight hp hS s) T ×
      WeightedCircle (convexSobolevWeight hp hS s) T => fderiv ℝ R q.1 q.2) :=
    ((hC1.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  have hlim : Filter.Tendsto (fun N : ℕ =>
      (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c,
       NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h)) Filter.atTop
      (nhds (c, h)) :=
    (NlsGge.Pilot.weightedProjection_tendsto _ c).prodMk_nhds
      (NlsGge.Pilot.weightedProjection_tendsto _ h)
  have h1 := ENNReal.tendsto_ofReal ((continuous_abs.tendsto _).comp
    ((hcont.tendsto (c, h)).comp hlim))
  rw [hΛeq]
  refine le_of_tendsto' h1 fun N => ?_
  simp only [Function.comp_apply]
  rw [hfd]
  exact periodic_finite_step hp hb hS s hT j N c h

end

end NlsGge.InfiniteVolume.PositiveEnergy
