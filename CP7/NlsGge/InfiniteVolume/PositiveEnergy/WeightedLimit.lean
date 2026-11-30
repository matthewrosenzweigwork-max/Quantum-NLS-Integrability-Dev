import NlsGge.InfiniteVolume.PositiveEnergy.FinitePlaneG1
import NlsGge.InfiniteVolume.PositiveEnergy.RemainderFDeriv

/-!
# MO-15 (W6a): from finite Fourier planes to points of the weighted Hilbert space

`R_j` is continuous on `X_{S,s,T}` (`weightedRemainder_eq`), the symmetric coordinate projections
converge to every point, and the finite-plane bound (`finitePlane_G1`) is monotone in the slot function.
-/

set_option autoImplicit false
open scoped ENNReal ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive NlsGge.Hierarchy.Positive.FourierWords NlsGge.InfiniteVolume
open NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic NlsGge.Hierarchy.Positive.WordSymbol
open NlsGge.Signed

noncomputable section

variable {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc) (s : ℝ)
  {T : ℝ} (hT : 0 < T)

include hb hT in
/-- a projected point of the weighted space realizes the finite plane -/
theorem field_projection (c : WeightedCircle (convexSobolevWeight hp hS s) T) (N : ℕ) :
    convexFieldOfCoeffs hp hb hS s hT
        (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c) =
      fourierSeries (planeCoeff T (c : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N)) (planeFreq T) := by
  funext x
  unfold convexFieldOfCoeffs fourierSeriesTsum
  rw [tsum_eq_sum (s := NlsGge.Pilot.symmetricModes N)]
  · unfold fourierSeries
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [NlsGge.Pilot.weightedProjection_apply, if_pos n.2]
    unfold planeCoeff planeFreq DerivativePlacement.planeWave
    push_cast
    ring_nf
  · intro n hn
    rw [NlsGge.Pilot.weightedProjection_apply, if_neg hn]
    simp

include hb hT in
/-- **W6a / (G1) on the weighted Hilbert space**: slot function `β n = max ‖c_n‖ ‖c_{-n}‖`. -/
theorem weighted_G1 {φ : ℝ → ℝ} (τ : ℝ) (hψ : ContDiff ℝ ∞ (fun x => φ (x - τ)))
    (hs : tsupport (fun x => φ (x - τ)) ⊆ Set.Icc 0 T)
    (hsum : Summable (fun n : ℤ => ‖latticeCoeff (fun x => φ (x - τ)) T n‖)) (j : ℕ)
    (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    ENNReal.ofReal |weightedRemainder hp hb hS s hT j (fun x => φ (x - τ)) c| ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((T ^ k)⁻¹) *
        ∑' m : ℤ, ENNReal.ofReal (multMode φ τ T m) *
          ∑ p : Paths k, sectorT j k T m
            (fun _ t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖) := by
  set cN : ℕ → WeightedCircle (convexSobolevWeight hp hS s) T := fun N =>
    NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c with hcN
  have hlim : Filter.Tendsto cN Filter.atTop (nhds c) :=
    NlsGge.Pilot.weightedProjection_tendsto _ c
  have hcont : ContinuousAt (fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
      weightedRemainder hp hb hS s hT j (fun x => φ (x - τ)) v) c := by
    obtain ⟨Λ, hΛ⟩ := weightedRemainder_hasFDerivAt hp hb hS s hT (fun x => φ (x - τ))
      hψ.continuous j c
    exact hΛ.continuousAt
  have h1 := ENNReal.tendsto_ofReal ((continuous_abs.tendsto _).comp (hcont.tendsto.comp hlim))
  refine le_of_tendsto' h1 fun N => ?_
  simp only [Function.comp_apply]
  unfold weightedRemainder
  rw [hcN]
  simp only
  rw [field_projection hp hb hS s hT]
  convert finitePlane_G1 hT (c : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N)
    (fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖) (fun t => le_max_left _ _)
    (fun t => by simp [max_comm]) τ hψ hs hsum j using 3

end

end NlsGge.InfiniteVolume.PositiveEnergy
