import NlsGge.Hierarchy.FullEnergyPlaneConvergence38
import NlsGge.Signed.SymbolDefinitions
import NlsGge.Signed.ReferenceDefinitions

/-!
# FP-02 generic lemmas, part 1: absolute locally uniform convergence of the full charge series on a
Fourier plane for signed coefficients `|β_j| ≤ B ω_j`, `ω_j = b^{2j}/(j!)^p`, `p > 2` (unit period)

Generalizes `fullEnergy38_summable` (p = 4, positive bounded coefficients) via the unit-period
Jacobi-word bound `localCharge38_plane_bound_all` and `(2j)! ≤ 4^j (j!)²`.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.EnsembleAux

open NlsGge.HierarchyRiccati.Core NlsGge.Pilot Filter Topology

theorem summable_pow_div_factorial_rpow (C q : ℝ) (hq : 0 < q) :
    Summable fun j : ℕ => C ^ j / ((j.factorial : ℝ)) ^ q := by
  have hfac : ∀ j : ℕ, 0 < ((j.factorial : ℝ)) ^ q := fun j =>
    Real.rpow_pos_of_pos (by exact_mod_cast j.factorial_pos) q
  refine Summable.of_norm_bounded (g := fun j : ℕ => |C| ^ j / ((j.factorial : ℝ)) ^ q) ?_ ?_
  · -- ratio test for `|C|^j / (j!)^q`
    have hev : ∀ᶠ n : ℕ in atTop, 2 * |C| ≤ ((n + 1 : ℕ) : ℝ) ^ q := by
      have h1 := (tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop
      have h2 := (h1.eventually_ge_atTop (2 * |C|))
      filter_upwards [h2.and (eventually_ge_atTop 0), (eventually_gt_atTop 0)] with n hn _
      calc 2 * |C| ≤ (n : ℝ) ^ q := hn.1
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ q :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) (by push_cast; linarith) hq.le
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    filter_upwards [hev] with n hn
    have hf0 := hfac n
    have hf1 : (((n + 1).factorial : ℕ) : ℝ) ^ q = ((n + 1 : ℕ) : ℝ) ^ q * ((n.factorial : ℝ)) ^ q := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hn1 : 0 < ((n + 1 : ℕ) : ℝ) ^ q := Real.rpow_pos_of_pos (by positivity) q
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hf1, pow_succ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hn1 hf0)]
    calc |C| ^ n * |C| ≤ |C| ^ n * (((n + 1 : ℕ) : ℝ) ^ q / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = _ := by
          field_simp
  · intro j
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (hfac j)]

theorem plane_energy_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (B : ℝ)
    (hβ : ∀ j : ℕ, |β j| ≤ B * factorialWeight p b j) (N : ℕ) (R : ℝ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ z : FourierPlane N, ∑ i, ‖z i‖ ≤ R → ∀ j : ℕ,
      |β j * localCharge38 (planeReal N z) j| ≤ M j := by
  set K0 : ℝ := max 1 (max (2 * Real.pi * N) R) with hK0
  have hq : 0 < p - 2 := by linarith
  have hB : 0 ≤ B := by
    have := hβ 0
    have h0 : factorialWeight p b 0 = 1 := factorialWeight_zero p b
    rw [h0] at this
    linarith [abs_nonneg (β 0)]
  refine ⟨fun j => B * R ^ 2 * ((64 * b ^ 2 * K0 ^ 2) ^ j / ((j.factorial : ℝ)) ^ (p - 2)),
    (summable_pow_div_factorial_rpow (64 * b ^ 2 * K0 ^ 2) (p - 2) hq).mul_left _, ?_⟩
  intro z hz j
  set A : ℝ := ∑ i, ‖z i‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hQ := localCharge38_plane_bound_all N j z
  have hK : max 1 (max (2 * Real.pi * N) A) ≤ K0 := by
    apply max_le_max le_rfl (max_le_max le_rfl hz)
  have hKpos : 1 ≤ K0 := le_max_left _ _
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  have hf2 : ((2 * j).factorial : ℝ) ≤ 4 ^ j * ((j.factorial : ℝ)) ^ 2 :=
    factorial_two_mul_le38 j
  have hQ' : |localCharge38 (planeReal N z) j| ≤
      R ^ 2 * 4 ^ (2 * j) * ((2 * j).factorial : ℝ) * K0 ^ (2 * j) := by
    have h1 : A ^ 2 ≤ R ^ 2 := by nlinarith
    have h2 : (max 1 (max (2 * Real.pi * N) A)) ^ (2 * j) ≤ K0 ^ (2 * j) :=
      pow_le_pow_left₀ (by positivity) hK _
    have h3 : (0 : ℝ) ≤ 4 ^ (2 * j) * ((2 * j).factorial : ℝ) := by positivity
    have h4 : A ^ 2 * (4 ^ (2 * j) * ((2 * j).factorial : ℝ)) ≤
        R ^ 2 * (4 ^ (2 * j) * ((2 * j).factorial : ℝ)) := mul_le_mul_of_nonneg_right h1 h3
    have h5 : A ^ 2 * 4 ^ (2 * j) * ((2 * j).factorial : ℝ) * (max 1 (max (2 * Real.pi * N) A)) ^ (2 * j)
        ≤ R ^ 2 * 4 ^ (2 * j) * ((2 * j).factorial : ℝ) * K0 ^ (2 * j) := by
      have hm : 0 ≤ A ^ 2 * 4 ^ (2 * j) * ((2 * j).factorial : ℝ) := by positivity
      calc _ ≤ A ^ 2 * 4 ^ (2 * j) * ((2 * j).factorial : ℝ) * K0 ^ (2 * j) :=
            mul_le_mul_of_nonneg_left h2 hm
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [h4]
    exact hQ.trans h5
  have hω : factorialWeight p b j = b ^ (2 * j) / ((j.factorial : ℝ)) ^ p := rfl
  have hp2 : ((j.factorial : ℝ)) ^ 2 / ((j.factorial : ℝ)) ^ p = 1 / ((j.factorial : ℝ)) ^ (p - 2) := by
    have : ((j.factorial : ℝ)) ^ p = ((j.factorial : ℝ)) ^ (p - 2) * ((j.factorial : ℝ)) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hfac]; ring_nf
    rw [this, Real.rpow_two]
    have hne : ((j.factorial : ℝ)) ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hfac _).ne'
    field_simp
  have hω0 : 0 ≤ factorialWeight p b j := by
    rw [hω]; positivity
  have s1 : abs (β j * localCharge38 (planeReal N z) j) ≤
      (B * factorialWeight p b j) * (R ^ 2 * 4 ^ (2 * j) * ((2 * j).factorial : ℝ) * K0 ^ (2 * j)) := by
    rw [abs_mul]
    exact mul_le_mul (hβ j) hQ' (abs_nonneg _) (by positivity)
  have s2 : (B * factorialWeight p b j) * (R ^ 2 * 4 ^ (2 * j) * ((2 * j).factorial : ℝ) * K0 ^ (2 * j)) ≤
      (B * factorialWeight p b j) * (R ^ 2 * 4 ^ (2 * j) * (4 ^ j * ((j.factorial : ℝ)) ^ 2) *
          K0 ^ (2 * j)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hf2 (by positivity)
  have s3 : (B * factorialWeight p b j) * (R ^ 2 * 4 ^ (2 * j) * (4 ^ j * ((j.factorial : ℝ)) ^ 2) *
          K0 ^ (2 * j)) = B * R ^ 2 * ((64 * b ^ 2 * K0 ^ 2) ^ j / ((j.factorial : ℝ)) ^ (p - 2)) := by
    rw [hω]
    have e1 : (4 : ℝ) ^ (2 * j) * 4 ^ j = 64 ^ j := by
      rw [pow_mul]; norm_num; rw [← mul_pow]; norm_num
    have e2 : b ^ (2 * j) = (b ^ 2) ^ j := pow_mul b 2 j
    have e3 : K0 ^ (2 * j) = (K0 ^ 2) ^ j := pow_mul K0 2 j
    have e5 : B * (b ^ (2 * j) / ((j.factorial : ℝ)) ^ p) * (R ^ 2 * 4 ^ (2 * j) *
          (4 ^ j * ((j.factorial : ℝ)) ^ 2) * K0 ^ (2 * j))
        = B * R ^ 2 * (4 ^ (2 * j) * 4 ^ j) * b ^ (2 * j) * K0 ^ (2 * j) *
            (((j.factorial : ℝ)) ^ 2 / ((j.factorial : ℝ)) ^ p) := by ring
    rw [e5, hp2, e1, e2, e3, mul_pow, mul_pow]
    ring
  exact (s1.trans s2).trans s3.le

end NlsGge.Signed.EnsembleAux
