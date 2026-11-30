import NlsGge.InfiniteVolume.PositiveEnergy.SlotBounds

/-!
# MO-15: conjunct (1) (scalar tails), assembled from `weighted_G1` and hard-chain's `uniform_tail`
-/

set_option autoImplicit false
open scoped ENNReal ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.InfiniteVolume.Analysis
open NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic NlsGge.Hierarchy.Positive.WordSymbol

noncomputable section

theorem summable_latticeCoeff_of_gevrey {σ C : ℝ} (hσ : 0 < σ) (hC : 1 ≤ C) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hG : GevreyBound σ C φ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρσ : ρ < 1 / σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∀ τ : ℝ,
      Summable (fun n : ℤ => ‖latticeCoeff (fun x => φ (x - τ)) L n‖) := by
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hR' : tsupport φ ⊆ Set.Icc (-(max R 0)) (max R 0) := by
    intro x hx
    have := hR hx
    rw [Real.closedBall_eq_Icc] at this
    simp only [zero_sub, zero_add] at this
    exact ⟨(neg_le_neg (le_max_left R 0)).trans this.1, this.2.trans (le_max_left _ _)⟩
  obtain ⟨K, hK0, hK⟩ := multiplier_lattice_bound hσ hC (le_max_right R 0) hφ hR' hG (C₀ := 0) hρ hρσ le_rfl
  refine ⟨K, hK0, fun L hL τ => ?_⟩
  have h := (hK L hL τ).1
  have hL0 : 0 < L := by linarith
  simp only [zero_mul, Real.exp_zero, mul_one] at h
  refine (h.mul_left L⁻¹).congr fun n => ?_
  unfold latticeCoeff
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]

theorem exists_tsupport_Icc {φ : ℝ → ℝ} (hφc : HasCompactSupport φ) :
    ∃ R : ℝ, 0 ≤ R ∧ tsupport φ ⊆ Set.Icc (-R) R := by
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  have := hR hx
  rw [Real.closedBall_eq_Icc] at this
  simp only [zero_sub, zero_add] at this
  exact ⟨(neg_le_neg (le_max_left R 0)).trans this.1, this.2.trans (le_max_left _ _)⟩

/-- **MO-15, conjunct (1).** -/
theorem conjunct_one {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ < p / 2) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφG : ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C φ)
    {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j) :
    ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∀ L : ℝ, ∀ hL : 1 ≤ L, ∀ τ : ℝ, tsupport (fun x => φ (x - τ)) ⊆ Set.Icc 0 L →
      ∀ c : WeightedCircle (convexSobolevWeight (by linarith) hS s) L, ‖c‖ ≤ M →
        ∑' j : ℕ, (if J < j then
            ENNReal.ofReal (a j * |weightedRemainder (by linarith) hb hS s (by linarith) j (fun x => φ (x - τ)) c|)
          else 0) ≤ ENNReal.ofReal ε := by
  intro M hM ε hε
  obtain ⟨C, hC, hG⟩ := hφG
  have hσ0 : 0 < σ := by linarith
  have hρ : 2 / p < 1 / σ := by
    rw [div_lt_div_iff₀ (by linarith) hσ0]; linarith
  obtain ⟨K, hK0, hsumall⟩ := summable_latticeCoeff_of_gevrey hσ0 hC hφ hφc hG
    (ρ := 2 / p) (by positivity) hρ
  obtain ⟨R₀, hR₀, hR⟩ := exists_tsupport_Icc hφc
  obtain ⟨_, hut⟩ := uniform_tail hp hb hS (s := s) (by linarith) hs2 hσ0 hσ2 hC hR₀ hφ hR hG
    (fun j => ⟨ha0 j, haB j⟩) (4 : ℝ) (Real.sqrt 2 * M) (by norm_num)
  obtain ⟨J₀, hJ₀⟩ := hut ε hε
  refine ⟨J₀, fun J hJ L hL τ hτ c hc => ?_⟩
  have hT : 0 < L := by linarith
  have hψ : ContDiff ℝ ∞ (fun x => φ (x - τ)) := hφ.comp (contDiff_id.sub contDiff_const)
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_)
    (hJ₀ J hJ L hL τ (fun k => Paths k) (fun k => by
        have := card_paths_le k
        calc (Fintype.card (Paths k) : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast this
          _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega))
      (fun k _ _ t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖)
      (fun k x i t => le_trans (norm_nonneg _) (le_max_left _ _))
      (fun k x i => by
        refine (slot_norm_le (by linarith) hS s c).trans (ENNReal.ofReal_le_ofReal ?_)
        have h2 : (Real.sqrt 2 * M) ^ 2 = 2 * M ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
        rw [h2]
        have : ‖c‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
        linarith))
  by_cases hj : J < j
  · simp only [if_pos hj]
    rw [ENNReal.ofReal_mul (ha0 j)]
    refine mul_le_mul' le_rfl ?_
    exact weighted_G1 (by linarith) hb hS s hT τ hψ hτ (hsumall L hL τ) j c
  · simp [hj]

end

end NlsGge.InfiniteVolume.PositiveEnergy
