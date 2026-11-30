import NlsGge.Signed.FourierPartitionBoundShell

/-!
# FP-13 generic part: abstract assembly of the reserve/shell argument

CONDITIONAL on the relative `H¹`-ball bound (the output of the Schur-coordinate change of variables, not proved here):
if `E = E' + δ q` with `q ≥ c · n^s` on `{n ≥ 1}` (`n` the `H¹` gauge, `s = k+1`), and
`∫⁻_{n<R} e^{-E'} ≤ e^{C(1+R)^d} · P'` for every `R ≥ 1`, `0 < d < s`, then
`∫⁻ e^{-E} ≤ K · P'` with `K = e^{C 2^d} + ∑_j e^{C(j+3)^d - δ c (j+1)^s} < ∞`.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.FourierPartitionAssembly

open MeasureTheory NlsGge.Signed.FourierPartitionShell
open scoped ENNReal

theorem partition_bound_of_ball {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (E E' q n : X → ℝ) (hE' : Measurable E') (hn : Measurable n) (hn0 : ∀ x, 0 ≤ n x)
    (δ c s C d : ℝ) (hδ : 0 < δ) (hc : 0 < c) (hs : 1 ≤ s) (hC : 0 < C) (hd : 0 < d) (hds : d < s)
    (hsplit : ∀ x, E x = E' x + δ * q x) (hq0 : ∀ x, 0 ≤ q x)
    (hq : ∀ x, 1 ≤ n x → c * n x ^ s ≤ q x)
    (P' : ℝ≥0∞)
    (hball : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ x in {x | n x < R}, ENNReal.ofReal (Real.exp (-E' x)) ∂ν ≤
        ENNReal.ofReal (Real.exp (C * (1 + R) ^ d)) * P') :
    ∃ K : ℝ, 0 ≤ K ∧ ∫⁻ x, ENNReal.ofReal (Real.exp (-E x)) ∂ν ≤ ENNReal.ofReal K * P' := by
  set w : X → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-E' x)) with hw
  have hwm : Measurable w := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hE'.neg)
  have hpt : ∀ x, ENNReal.ofReal (Real.exp (-E x)) = w x * ENNReal.ofReal (Real.exp (-δ * q x)) := by
    intro x
    rw [hw, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hsplit x]
    congr 2; ring
  have hsh := shell_lintegral_bound ν w hwm n q hn hn0 δ c s hδ hc (by linarith) hq hq0
  have hsum := summable_exp_poly_sub hC (by positivity : 0 < δ * c) hd hds hs
  set g : ℕ → ℝ := fun j => Real.exp (C * ((j : ℝ) + 3) ^ d - δ * c * ((j : ℝ) + 1) ^ s) with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => (Real.exp_pos _).le
  refine ⟨Real.exp (C * (1 + 1) ^ d) + ∑' j, g j, by positivity, ?_⟩
  simp_rw [hpt]
  refine hsh.trans ?_
  have h1 : ∫⁻ x in {x | n x < 1}, w x ∂ν ≤ ENNReal.ofReal (Real.exp (C * (1 + 1) ^ d)) * P' :=
    hball 1 le_rfl
  have h2 : ∀ j : ℕ, ENNReal.ofReal (Real.exp (-δ * (c * ((j : ℝ) + 1) ^ s))) *
      ∫⁻ x in {x | n x < (j : ℝ) + 2}, w x ∂ν ≤ ENNReal.ofReal (g j) * P' := by
    intro j
    have hb := hball ((j : ℝ) + 2) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    calc ENNReal.ofReal (Real.exp (-δ * (c * ((j : ℝ) + 1) ^ s))) *
          ∫⁻ x in {x | n x < (j : ℝ) + 2}, w x ∂ν
        ≤ ENNReal.ofReal (Real.exp (-δ * (c * ((j : ℝ) + 1) ^ s))) *
            (ENNReal.ofReal (Real.exp (C * (1 + ((j : ℝ) + 2)) ^ d)) * P') := mul_le_mul' le_rfl hb
      _ = ENNReal.ofReal (g j) * P' := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 3
          have : (1 + ((j : ℝ) + 2)) = (j : ℝ) + 3 := by ring
          rw [this]; ring
  calc ∫⁻ x in {x | n x < 1}, w x ∂ν + ∑' j : ℕ, ENNReal.ofReal (Real.exp (-δ * (c * ((j : ℝ) + 1) ^ s))) *
        ∫⁻ x in {x | n x < (j : ℝ) + 2}, w x ∂ν
      ≤ ENNReal.ofReal (Real.exp (C * (1 + 1) ^ d)) * P' + ∑' j : ℕ, ENNReal.ofReal (g j) * P' :=
        add_le_add h1 (ENNReal.tsum_le_tsum h2)
    _ = ENNReal.ofReal (Real.exp (C * (1 + 1) ^ d) + ∑' j, g j) * P' := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hg0 hsum,
          ENNReal.ofReal_add (Real.exp_pos _).le (tsum_nonneg hg0), add_mul]

end NlsGge.Signed.FourierPartitionAssembly
