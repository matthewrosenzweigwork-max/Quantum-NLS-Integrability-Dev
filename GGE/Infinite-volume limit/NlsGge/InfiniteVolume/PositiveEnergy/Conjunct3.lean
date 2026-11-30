import NlsGge.InfiniteVolume.PositiveEnergy.Conjunct3Weighted
import NlsGge.InfiniteVolume.PositiveEnergy.Conjunct1

/-!
# MO-15: conjunct (3) (common-direction derivative tails), from `weighted_G2` and `uniform_tail`
-/

set_option autoImplicit false
open scoped ENNReal ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.InfiniteVolume.Analysis
open NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic NlsGge.Hierarchy.Positive.WordSymbol
open NlsGge.Hierarchy.Positive.FourierWords

noncomputable section

theorem card_slot_family_le (k : ℕ) :
    (Fintype.card (Paths k × Fin (2 * k + 2)) : ℝ) ≤ (8 : ℝ) ^ (k + 1) := by
  have h1 : 2 * k + 2 ≤ 2 ^ (k + 1) := by
    have := Nat.lt_two_pow_self (n := k)
    rw [pow_succ]; omega
  have h2 : Fintype.card (Paths k) * (2 * k + 2) ≤ 8 ^ (k + 1) := by
    calc Fintype.card (Paths k) * (2 * k + 2) ≤ 4 ^ k * 2 ^ (k + 1) :=
          Nat.mul_le_mul (card_paths_le k) h1
      _ ≤ 8 ^ (k + 1) := by
          rw [show (8 : ℕ) = 2 ^ 3 from rfl, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul,
            ← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Fintype.card_prod, Fintype.card_fin]
  exact_mod_cast h2

/-- **MO-15, conjunct (3).** -/
theorem conjunct_three {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ < p / 2) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφG : ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C φ)
    {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j) :
    ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∀ L : ℝ, ∀ hL : 1 ≤ L, ∀ τ : ℝ, tsupport (fun x => φ (x - τ)) ⊆ Set.Icc 0 L →
      ∀ c h : WeightedCircle (convexSobolevWeight (by linarith) hS s) L, ‖c‖ ≤ M → ‖h‖ ≤ 1 →
        ∀ Λ : ℕ → (WeightedCircle (convexSobolevWeight (by linarith) hS s) L →L[ℝ] ℝ),
          (∀ j, HasFDerivAt (𝕜 := ℝ)
            (fun v : WeightedCircle (convexSobolevWeight (by linarith) hS s) L =>
              weightedRemainder (by linarith) hb hS s (by linarith) j (fun x => φ (x - τ)) v) (Λ j) c) →
          ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j * |Λ j h|) else 0) ≤ ENNReal.ofReal ε := by
  intro M hM ε hε
  obtain ⟨C, hC, hG⟩ := hφG
  have hσ0 : 0 < σ := by linarith
  have hρ : 2 / p < 1 / σ := by
    rw [div_lt_div_iff₀ (by linarith) hσ0]; linarith
  obtain ⟨K, hK0, hsumall⟩ := summable_latticeCoeff_of_gevrey hσ0 hC hφ hφc hG
    (ρ := 2 / p) (by positivity) hρ
  obtain ⟨R₀, hR₀, hR⟩ := exists_tsupport_Icc hφc
  set M' : ℝ := Real.sqrt 2 * max M 1 with hM'
  obtain ⟨_, hut⟩ := uniform_tail hp hb hS (s := s) (by linarith) hs2 hσ0 hσ2 hC hR₀ hφ hR hG
    (fun j => ⟨ha0 j, haB j⟩) (8 : ℝ) M' (by norm_num)
  obtain ⟨J₀, hJ₀⟩ := hut ε hε
  refine ⟨J₀, fun J hJ L hL τ hτ c h hc hh Λ hΛ => ?_⟩
  have hT : 0 < L := by linarith
  have hψ : ContDiff ℝ ∞ (fun x => φ (x - τ)) := hφ.comp (contDiff_id.sub contDiff_const)
  set bc : ℤ → ℝ := fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖ with hbc
  set bh : ℤ → ℝ := fun t => max ‖(h : ℤ → ℂ) t‖ ‖(h : ℤ → ℂ) (-t)‖ with hbh
  have hmax : 1 ≤ max M 1 := le_max_right _ _
  have hM'sq : M' ^ 2 = 2 * (max M 1) ^ 2 := by
    rw [hM', mul_pow, Real.sq_sqrt (by norm_num)]
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_)
    (hJ₀ J hJ L hL τ (fun k => Paths k × Fin (2 * k + 2)) (fun k => card_slot_family_le k)
      (fun k x i t => betaPol bc bh x.2 i t)
      (fun k x i t => by
        unfold betaPol; split_ifs <;> exact (norm_nonneg _).trans (le_max_left _ _))
      (fun k x i => by
        unfold betaPol
        have hcc : ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight (by linarith) hS s).toFun (freq L t) *
            (bc t) ^ 2) ≤ ENNReal.ofReal (M' ^ 2) := by
          refine (slot_norm_le (by linarith) hS s c).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [hM'sq]
          have : ‖c‖ ^ 2 ≤ (max M 1) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hc.trans (le_max_left _ _)) 2
          linarith
        have hhh : ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight (by linarith) hS s).toFun (freq L t) *
            (bh t) ^ 2) ≤ ENNReal.ofReal (M' ^ 2) := by
          refine (slot_norm_le (by linarith) hS s h).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [hM'sq]
          have : ‖h‖ ^ 2 ≤ (max M 1) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hh.trans hmax) 2
          linarith
        by_cases hix : i = x.2
        · simp only [hix, if_true]; exact hhh
        · simp only [hix, if_false]; exact hcc))
  by_cases hj : J < j
  · simp only [if_pos hj]
    rw [ENNReal.ofReal_mul (ha0 j)]
    refine mul_le_mul' le_rfl ?_
    exact weighted_G2 (by linarith) hb hS s hT τ hψ hτ (hsumall L hL τ) j c h (hΛ j)
  · simp [hj]

end

end NlsGge.InfiniteVolume.PositiveEnergy
