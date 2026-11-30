import Mathlib

set_option autoImplicit false

/-!
# MO-15, block W3b (scalar part): the concavity increment bound

Source: `proof:MO-15`, "Normalization by the input norms": concavity in the form
`(x+y)^ρ − x^ρ ≤ (2^ρ − 1) y^ρ` for `x ≥ y ≥ 0`, `0 < ρ ≤ 1`.
Proof: with `s = x/y ≥ 1`, the increment `(s+1)^ρ − s^ρ` is antitone on `[1,∞)` (its derivative
`ρ((s+1)^{ρ−1} − s^{ρ−1}) ≤ 0`), so it is at most its value `2^ρ − 1` at `s = 1`.
-/

noncomputable section

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic

theorem increment_antitoneOn {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    AntitoneOn (fun s : ℝ => (s + 1) ^ ρ - s ^ ρ) (Set.Ici 1) := by
  have hcont : ContinuousOn (fun s : ℝ => (s + 1) ^ ρ - s ^ ρ) (Set.Ici 1) := by
    refine ContinuousOn.sub ?_ ?_
    · exact fun s _ => ((continuous_id.add continuous_const).rpow_const
        (fun _ => Or.inr hρ0.le)).continuousAt.continuousWithinAt
    · exact fun s _ => (continuous_id.rpow_const (fun _ => Or.inr hρ0.le)).continuousAt.continuousWithinAt
  have hder : ∀ s : ℝ, 0 < s → HasDerivAt (fun s : ℝ => (s + 1) ^ ρ - s ^ ρ)
      (ρ * (s + 1) ^ (ρ - 1) - ρ * s ^ (ρ - 1)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => (s + 1) ^ ρ) (ρ * (s + 1) ^ (ρ - 1) * 1) s :=
      (Real.hasDerivAt_rpow_const (Or.inl (by linarith))).comp s
        ((hasDerivAt_id s).add_const 1)
    have h2 := Real.hasDerivAt_rpow_const (p := ρ) (Or.inl hs.ne')
    convert h1.sub h2 using 1
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) hcont (fun s hs => ?_) (fun s hs => ?_)
  · rw [interior_Ici] at hs
    exact (hder s (lt_trans one_pos hs)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hs
    have hs0 : 0 < s := lt_trans one_pos hs
    rw [(hder s hs0).deriv]
    have : (s + 1) ^ (ρ - 1) ≤ s ^ (ρ - 1) :=
      Real.rpow_le_rpow_of_nonpos hs0 (by linarith) (by linarith)
    nlinarith

/-- `(x+y)^ρ − x^ρ ≤ (2^ρ − 1) y^ρ` for `0 ≤ y ≤ x`, `0 < ρ ≤ 1`. -/
theorem rpow_add_sub_le {ρ x y : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hy : 0 ≤ y) (hyx : y ≤ x) :
    (x + y) ^ ρ - x ^ ρ ≤ (2 ^ ρ - 1) * y ^ ρ := by
  rcases hy.eq_or_lt with h0 | hy0
  · subst h0
    simp [Real.zero_rpow hρ0.ne']
  have hs : 1 ≤ x / y := (one_le_div hy0).mpr hyx
  have hanti := increment_antitoneOn hρ0 hρ1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  simp only at hanti
  have hx0 : 0 ≤ x / y := le_trans zero_le_one hs
  have hyρ : 0 < y ^ ρ := Real.rpow_pos_of_pos hy0 ρ
  have e1 : (x + y) ^ ρ = (x / y + 1) ^ ρ * y ^ ρ := by
    rw [← Real.mul_rpow (by positivity) hy]
    congr 1; field_simp
  have e2 : x ^ ρ = (x / y) ^ ρ * y ^ ρ := by
    rw [← Real.mul_rpow hx0 hy]
    congr 1; field_simp
  rw [e1, e2, one_add_one_eq_two, Real.one_rpow] at *
  have := mul_le_mul_of_nonneg_right hanti hyρ.le
  nlinarith

end NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
