import NlsGge.InfiniteVolume.PositiveEnergy.WeightedLimit

/-!
# FP-10: periodic (single mode `m = 0`) variants of the certified MO-15 G1 bounds (hard-chain, round 35)

For the unlocalized remainder `R_{j,L}(u) = ∫₀ᴸ (density − |u^{(j)}|²)` (MO-15's `localizedRemainder j φ L` with `φ ≡ 1`):
* `periodicPlane_G1`: on a finite Fourier plane, `|R_{j,L}| ≤ Σ_{k=1}^{j} L^{-k} Σ_{paths} T_{j,k,L}(0, β)` — the constant multiplier `1` is the
  single plane wave of frequency `0`, so the certified exact word identity `localizedRemainder_fourier_le` applies directly (no truncation,
  no compact-support hypothesis), followed by the certified `offB_sum_le'` at `m' = 0`, weight `1`;
* `periodicWeighted_G1`: the same bound at every point of the weighted space (certified projection/continuity argument of `weighted_G1`).
-/

set_option autoImplicit false
open scoped ENNReal ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive NlsGge.Hierarchy.Positive.FourierWords NlsGge.InfiniteVolume
open NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic NlsGge.Hierarchy.Positive.WordSymbol
open NlsGge.Signed

noncomputable section

theorem periodicPlane_G1 {L : ℝ} (hL : 0 < L) (cc : ℤ → ℂ) {S : Finset ℤ} (β : ℤ → ℝ)
    (hβ : ∀ n, ‖cc n‖ ≤ β n) (hβe : ∀ n, β (-n) = β n) (j : ℕ) :
    ENNReal.ofReal |localizedRemainder j (fun _ => (1 : ℝ)) L
        (fourierSeries (planeCoeff L cc (S := S)) (planeFreq L))| ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) *
        ∑ p : Paths k, sectorT j k L 0 (fun _ => β) := by
  have h := localizedRemainder_fourier_le (planeCoeff L cc (S := S)) (planeFreq L)
    (fun _ : Unit => (1 : ℂ)) (fun _ => (0 : ℝ)) hL (fun n => ⟨(n : ℤ), rfl⟩)
    (fun _ => ⟨0, by simp⟩) (φ := fun _ => (1 : ℝ)) contDiff_const (fun _ => rfl)
    (fun x => by simp [NlsGge.Hierarchy.Positive.DerivativePlacement.planeWave]) j
  simp only [offBound_eq_offB, Finset.univ_unique, Finset.sum_singleton, norm_one] at h
  have e := offB_sum_le' hL cc (S := S) β hβ hβe j 0 1 zero_le_one
  have hf : freq L 0 = 0 := by simp [freq]
  rw [hf] at e
  refine (ENNReal.ofReal_le_ofReal h).trans (e.trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_one, inv_pow]

variable {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc) (s : ℝ)
  {T : ℝ} (hT : 0 < T)

include hb hT in
/-- Periodic `weighted_G1`: the single-mode bound at every point of the weighted space. -/
theorem periodicWeighted_G1 (j : ℕ) (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    ENNReal.ofReal |weightedRemainder hp hb hS s hT j (fun _ => (1 : ℝ)) c| ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((T ^ k)⁻¹) *
        ∑ _p : Paths k, sectorT j k T 0
          (fun _ t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖) := by
  set cN : ℕ → WeightedCircle (convexSobolevWeight hp hS s) T := fun N =>
    NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c with hcN
  have hlim : Filter.Tendsto cN Filter.atTop (nhds c) :=
    NlsGge.Pilot.weightedProjection_tendsto _ c
  have hcont : ContinuousAt (fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
      weightedRemainder hp hb hS s hT j (fun _ => (1 : ℝ)) v) c := by
    obtain ⟨Λ, hΛ⟩ := weightedRemainder_hasFDerivAt hp hb hS s hT (fun _ => (1 : ℝ))
      continuous_const j c
    exact hΛ.continuousAt
  have h1 := ENNReal.tendsto_ofReal ((continuous_abs.tendsto _).comp (hcont.tendsto.comp hlim))
  refine le_of_tendsto' h1 fun N => ?_
  simp only [Function.comp_apply]
  unfold weightedRemainder
  rw [hcN]
  simp only
  rw [field_projection hp hb hS s hT]
  exact periodicPlane_G1 hT (c : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N)
    (fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖) (fun t => le_max_left _ _)
    (fun t => by simp [max_comm]) j

end

end NlsGge.InfiniteVolume.PositiveEnergy
