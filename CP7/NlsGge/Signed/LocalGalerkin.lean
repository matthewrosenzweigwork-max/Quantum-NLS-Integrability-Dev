import NlsGge.Birkhoff.W08Compact38b
import NlsGge.Birkhoff.W09Approx38b
import NlsGge.Signed.WeightedBirkhoff
import NlsGge.Signed.GeneralWeightGalerkin
import NlsGge.Signed.LocalGalerkinFiniteSection
import NlsGge.ThirdConsultation.PDE.OneSmoothing
import NlsGge.ThirdConsultation.PDE.BirkhoffRealization

/-!
hypothesis.  Clause (I) is independent of the convex reference and stands outside its binders.  `0 < b` is the
source's standing convention for a convex reference (needed: for `b = 0` the symbol is constant and the
statement is false).  `convexEWeight` is the production definition of `NlsGge.Signed.WeightedBirkhoff`. -/

set_option autoImplicit false

open Filter Topology
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.ThirdConsultation.PDE

namespace NlsGge.Signed.Periodic

/-- Core of clauses (II), (III), stated for an arbitrary weight sequence equal to `rateWeight R s`
(the carrier identification of `WeightedCircle (convexEWeight …) 1` is done at the call site). -/
theorem local_galerkin_core {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) (s : ℝ) (w1 : ℤ → ℝ) [Fact (∀ n : ℤ, 0 < w1 n)]
    (h1 : w1 = rateWeight (convexRateData hp hb hS) s) :
    ∀ z : WeightedHilbert w1,
    ∃ (N₀ : ℕ) (xN : ℕ → WeightedHilbert w1) (w : WeightedHilbert w1),
      (∀ n, (w : ℤ → ℂ) n = actualBirkhoffInput38.Tinv (z : ℤ → ℂ) n) ∧
      actualBirkhoffInput38.T (w : ℤ → ℂ) = (z : ℤ → ℂ) ∧
      (∀ N ≥ N₀, actualBirkhoffInput38.GalerkinSol38 N (z : ℤ → ℂ) (xN N : ℤ → ℂ)) ∧
      Tendsto xN atTop (𝓝 w) ∧
      (∀ R : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ y w : SobolevCarrier38 ((2 : ℕ) : ℝ), ‖y‖ ≤ R → ‖w‖ ≤ R →
        actualBirkhoffInput38.GalerkinSol38 N (z : ℤ → ℂ) (carrierCoe38 ((2 : ℕ) : ℝ) y) →
        carrierCoe38 ((2 : ℕ) : ℝ) w = (xN N : ℤ → ℂ) →
        carrierCoe38 ((2 : ℕ) : ℝ) y = (xN N : ℤ → ℂ)) := by
  subst h1
  intro z
  obtain ⟨xN, hlim, hsol, huniq⟩ := actualBirkhoffInput38.W09_localGalerkinInverseG
    actualOneSmoothingInput38 (convexRateData hp hb hS) s z
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hsol
  refine ⟨N₀, xN, (actualBirkhoffInput38.weightedHomeoEG38 actualOneSmoothingInput38
      (convexRateData hp hb hS) s).symm z, fun n => ?_, ?_, hN₀, hlim, fun Rad => ?_⟩
  · exact congrFun (actualBirkhoffInput38.weightedHomeoEG38_symm_apply actualOneSmoothingInput38
      (convexRateData hp hb hS) s z) n
  · have h := actualBirkhoffInput38.weightedHomeoEG38_apply actualOneSmoothingInput38
      (convexRateData hp hb hS) s
      ((actualBirkhoffInput38.weightedHomeoEG38 actualOneSmoothingInput38
        (convexRateData hp hb hS) s).symm z)
    have e : (actualBirkhoffInput38.weightedHomeoEG38 actualOneSmoothingInput38
        (convexRateData hp hb hS) s)
        ((actualBirkhoffInput38.weightedHomeoEG38 actualOneSmoothingInput38
          (convexRateData hp hb hS) s).symm z) = z := Homeomorph.apply_symm_apply _ _
    rw [e] at h
    exact h.symm
  · obtain ⟨N₁, hN₁⟩ := huniq Rad
    refine ⟨max N₀ N₁, fun N hN y w hy hw hsy hwe => ?_⟩
    exact hN₁ N (le_trans (le_max_right _ _) hN) y w hy hw hsy hwe
      (hN₀ N (le_trans (le_max_left _ _) hN))

theorem local_galerkin_inverse :
    -- (I) every fixed h² ball: injectivity of T_N, |Jacobian| ≥ 1/2, uniform convergence to 1
    (∀ R : ℝ,
      (∃ N₀ : ℕ, ∀ N ≥ N₀, Set.InjOn (actualBirkhoffInput38.TN N) (ballV38 N R)) ∧
      (∀ᶠ N : ℕ in atTop, ∀ x ∈ ballV38 N R, (1 / 2 : ℝ) ≤ |actualBirkhoffInput38.detTN N x|) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x ∈ ballV38 N R,
        |(|actualBirkhoffInput38.detTN N x| - 1)| < ε)) ∧
    -- (II) inverse branch in E_s, and (III) identification with preimages in fixed h² balls,
    -- for every convex reference at p > 2, b > 0 and 1/2 < s < 1 - 1/p
    (∀ {p b : ℝ} (hp : 2 < p) (_hb : 0 < b) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
      (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
      ∀ z : WeightedCircle (convexEWeight (by linarith) hS s) 1,
      ∃ (N₀ : ℕ) (xN : ℕ → WeightedCircle (convexEWeight (by linarith) hS s) 1)
        (w : WeightedCircle (convexEWeight (by linarith) hS s) 1),
        -- the inverse witness w = T⁻¹ z lies in E_s, solves T w = z, and x_N → w in E_s
        (∀ n, (w : ℤ → ℂ) n = actualBirkhoffInput38.Tinv (z : ℤ → ℂ) n) ∧
        actualBirkhoffInput38.T (w : ℤ → ℂ) = (z : ℤ → ℂ) ∧
        (∀ N ≥ N₀, actualBirkhoffInput38.GalerkinSol38 N (z : ℤ → ℂ) (xN N : ℤ → ℂ)) ∧
        Tendsto xN atTop (𝓝 w) ∧
        (∀ R : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ y w : SobolevCarrier38 ((2 : ℕ) : ℝ), ‖y‖ ≤ R → ‖w‖ ≤ R →
          actualBirkhoffInput38.GalerkinSol38 N (z : ℤ → ℂ) (carrierCoe38 ((2 : ℕ) : ℝ) y) →
          carrierCoe38 ((2 : ℕ) : ℝ) w = (xN N : ℤ → ℂ) →
          carrierCoe38 ((2 : ℕ) : ℝ) y = (xN N : ℤ → ℂ))) := by
  refine ⟨fun R => local_galerkin_finite_section R, ?_⟩
  intro p b hp hb sc hS s hs1 hs2 z
  have hp0 : 0 < p := by linarith
  have : Fact (∀ n : ℤ, 0 < (convexEWeight hp0 hS s).toFun (freq 1 n)) :=
    ⟨fun n => (convexEWeight hp0 hS s).pos _⟩
  exact local_galerkin_core hp hb hS s
    (fun n : ℤ => (convexEWeight hp0 hS s).toFun (freq 1 n))
    (convexEWeight_eq hp0 hS (convexRateData hp hb hS) (fun n => rfl) s) z

end NlsGge.Signed.Periodic
