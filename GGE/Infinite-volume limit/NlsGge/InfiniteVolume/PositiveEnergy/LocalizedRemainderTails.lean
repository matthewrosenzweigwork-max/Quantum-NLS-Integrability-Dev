import NlsGge.InfiniteVolume.PositiveEnergy.Conjunct3

/-!
# MO-15 (`thm:MO-15`): localized scalar remainder tails


`LocalizedRemainders` (sibling file; the admitted file is frozen).  Assembled from `conjunct_one`
(Conjunct1.lean), `weightedRemainder_hasFDerivAt` (RemainderFDeriv.lean), `conjunct_three` (Conjunct3.lean).
-/

set_option autoImplicit false
open scoped ENNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.InfiniteVolume.Analysis
  NlsGge.Signed

theorem NlsGge.InfiniteVolume.PositiveEnergy.localized_scalar_remainder_tails
    -- symbol data: exponent, radius, convex reference S = ∑ s_j r^{2j}
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ) (hS : IsConvexReference p b sc)
    -- Sobolev index
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    -- fixed real compactly supported Gevrey multiplier of order 1 < σ < p/2
    (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ < p / 2)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφG : ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C φ)
    -- coefficients 0 ≤ a_j ≤ B ω_j
    (B : ℝ) (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j) :
    -- (1) scalar tails: uniformly over periods L ≥ 1, translations τ of the multiplier whose support lies in
    -- the cell [0, L], and weighted fields in the ball of radius M of the weighted Hilbert space X_{S,s,L}
    (∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∀ L : ℝ, ∀ hL : 1 ≤ L, ∀ τ : ℝ, tsupport (fun x => φ (x - τ)) ⊆ Set.Icc 0 L →
      ∀ c : WeightedCircle (convexSobolevWeight (by linarith) hS s) L, ‖c‖ ≤ M →
        ∑' j : ℕ, (if J < j then
            ENNReal.ofReal (a j * |weightedRemainder (by linarith) hb hS s (by linarith) j (fun x => φ (x - τ)) c|)
          else 0) ≤ ENNReal.ofReal ε) ∧
    -- (2) every R_{j,φ_τ,L} has a real Fréchet derivative (continuous real-linear) on X_{S,s,L}
    (∀ L : ℝ, ∀ hL : 1 ≤ L, ∀ τ : ℝ, tsupport (fun x => φ (x - τ)) ⊆ Set.Icc 0 L →
      ∀ (j : ℕ) (c : WeightedCircle (convexSobolevWeight (by linarith) hS s) L),
        ∃ Λ : WeightedCircle (convexSobolevWeight (by linarith) hS s) L →L[ℝ] ℝ,
          HasFDerivAt (𝕜 := ℝ)
            (fun v : WeightedCircle (convexSobolevWeight (by linarith) hS s) L =>
              weightedRemainder (by linarith) hb hS s (by linarith) j (fun x => φ (x - τ)) v) Λ c) ∧
    -- (3) common-direction derivative tails
    (∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∀ L : ℝ, ∀ hL : 1 ≤ L, ∀ τ : ℝ, tsupport (fun x => φ (x - τ)) ⊆ Set.Icc 0 L →
      ∀ c h : WeightedCircle (convexSobolevWeight (by linarith) hS s) L, ‖c‖ ≤ M → ‖h‖ ≤ 1 →
        ∀ Λ : ℕ → (WeightedCircle (convexSobolevWeight (by linarith) hS s) L →L[ℝ] ℝ),
          (∀ j, HasFDerivAt (𝕜 := ℝ)
            (fun v : WeightedCircle (convexSobolevWeight (by linarith) hS s) L =>
              weightedRemainder (by linarith) hb hS s (by linarith) j (fun x => φ (x - τ)) v) (Λ j) c) →
          ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j * |Λ j h|) else 0) ≤ ENNReal.ofReal ε) := by
  obtain ⟨C, hC, hG⟩ := hφG
  refine ⟨conjunct_one hp hb hS hs1 hs2 hσ1 hσ2 hφ hφc ⟨C, hC, hG⟩ ha0 haB, ?_,
    conjunct_three hp hb hS hs1 hs2 hσ1 hσ2 hφ hφc ⟨C, hC, hG⟩ ha0 haB⟩
  intro L hL τ hτ j c
  exact weightedRemainder_hasFDerivAt (by linarith) hb hS s (by linarith) _
    (hφ.comp (contDiff_id.sub contDiff_const)).continuous j c
