import NlsGge.Signed.ScalarRemainderTailsCarrier
import NlsGge.Signed.ScalarRemainderTailsG1

/-!
# FP-10: X_S bridge for the periodic G1 bound (hard-chain, round 36)

* `scalarRemainder_eq_localized`: for a smooth field, `Q_{2j,L}(u) − ∫₀ᴸ |u^{(j)}|² = localizedRemainder j 1 L u` (MO-15's remainder with
  multiplier `1`; both integrands continuous, so the integral of the difference is the difference of integrals);
* `periodicG1_XS`: on the physical weighted space `X_{S,s,L}` of any symbol `S ≥ cS F_{p,b}`, the periodic single-mode bound holds for the
  remainder of the field `fourierSeriesTsum L c` (through `inclF` into `X_{F,s,L}`, where `F` is a convex reference).
-/

set_option autoImplicit false
open scoped ENNReal ContDiff

namespace NlsGge.Signed.Periodic.ScalarTails

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
open NlsGge.Hierarchy.Positive.WordSymbol NlsGge.Signed

noncomputable section

theorem scalarRemainder_eq_localized {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) (L : ℝ) :
    NlsGge.Hierarchy.Positive.periodCharge j L u - ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2 =
      localizedRemainder j (fun _ => (1 : ℝ)) L u := by
  have h1 : IntervalIntegrable (fun x => NlsGge.Hierarchy.Positive.density j u x) MeasureTheory.volume 0 L :=
    (NlsGge.Hierarchy.Positive.FourierWords.continuous_density hu j).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => ‖iteratedDeriv j u x‖ ^ 2) MeasureTheory.volume 0 L :=
    ((hu.continuous_iteratedDeriv j (by exact_mod_cast le_top)).norm.pow 2).intervalIntegrable _ _
  unfold localizedRemainder NlsGge.Hierarchy.Positive.periodCharge
  rw [← intervalIntegral.integral_sub h1 h2]
  congr 1
  funext x
  ring

theorem periodicG1_XS {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) (s : ℝ) {L : ℝ} (hL : 0 < L)
    (j : ℕ) (c : WeightedCircle (sobolevWeight S hSpos s) L) :
    ENNReal.ofReal |NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
        ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2| ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) *
        ∑ _p : Paths k, sectorT j k L 0
          (fun _ t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖) := by
  rw [scalarRemainder_eq_localized (fieldOf_contDiff hp hb hcS hlow hSpos s hL c) j L,
    fieldOf_eq_convexField hp hb hcS hlow hSpos s hL c]
  have h := periodicWeighted_G1 hp hb (isConvexReference_factorialWeight p b) s hL j
    (inclF hp hcS hlow hSpos s L c)
  have hcoe : ((inclF hp hcS hlow hSpos s L c : WeightedCircle
      (convexSobolevWeight hp (isConvexReference_factorialWeight p b) s) L) : ℤ → ℂ) = (c : ℤ → ℂ) :=
    funext fun n => NlsGge.Pilot.weightedComparison_apply _ _ cS⁻¹ (inv_nonneg.mpr hcS.le)
      (weight_comparison hp hcS hlow hSpos s L) c n
  rw [hcoe] at h
  exact h

end

end NlsGge.Signed.Periodic.ScalarTails
