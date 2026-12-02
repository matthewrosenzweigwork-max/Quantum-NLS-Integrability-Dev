import LiebLiniger.FixedPeriod.Conditional.Nls004G05Defs
import LiebLiniger.FixedPeriod.Conditional.Nls004G01

/-!
# NLS-004 G05 P1: majorant, finiteness, nonnegativity and the exponential bound
(SUPPORT-ONLY, author Nls004G05Impl)

Real-valued clauses of G05 for `geomEnergy` (`nls004-gap/G05_DESIGN.md`, packet P1). The only new
idea relative to the bounded-class twins `fullEnergy_term_le_majorant38`, `fullEnergy38_le`,
`fullEnergy38_ge_lower_mass` is that `alpha_j * Q_j = (d_j/(j!)^4) * (b^(2j) * Q_j)` and the
charge bound is rescaled by `K ↦ b * K` before `term_abs_le38` is applied. No hypothesis is
added; `N = 0` and `j = 0` are covered.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Weights NlsGge.Pilot NlsGge.HierarchyRiccati.Core

/-- Every geometric coefficient `alpha_j` is nonnegative (the power `b^(2j)` is even). -/
theorem alpha_nonneg (lo up b : ℝ) (_hb : 0 < b) (hlo : 0 < lo) (_hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (j : ℕ) : 0 ≤ alpha b d.val j := by
  have hd0 : 0 ≤ d.val j := hlo.le.trans (d.property.2.2 j).1
  have hp : 0 ≤ b ^ (2 * j) := by rw [pow_mul]; positivity
  unfold alpha
  exact div_nonneg (mul_nonneg hd0 hp) (by positivity)

/-- Termwise majorant for the geometric energy series: `term_abs_le38` with `K := b * K`. -/
theorem geomTerm_le_majorant (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (_hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) (j : ℕ) (A' K' : ℝ)
    (hA : planeAmp38 z ≤ A') (hK : planeK38 N z ≤ K') :
    |geomEnergyTerm b d.val N z j| ≤
      up * A' ^ 2 * Real.exp (8 * (b * K')) * ((8 * (b * K')) ^ j / (j.factorial : ℝ)) := by
  have hK0 : 0 ≤ planeK38 N z := (zero_le_one).trans (one_le_planeK38 N z)
  have hbK0 : 0 ≤ b * planeK38 N z := mul_nonneg hb.le hK0
  have hbK'0 : 0 ≤ b * K' := mul_nonneg hb.le (hK0.trans hK)
  have hc := d.property.2.2 j
  have hd0 : 0 ≤ d.val j := hlo.le.trans hc.1
  have hup : 0 ≤ up := hd0.trans hc.2
  have hp : 0 ≤ b ^ (2 * j) := by rw [pow_mul]; positivity
  have hQ : |localCharge38 (planeReal N z) j| ≤
      planeAmp38 z ^ 2 * 4 ^ (2 * j) * ((2 * j).factorial : ℝ) * planeK38 N z ^ (2 * j) :=
    localCharge38_plane_bound_all N j z
  have hQ' : |b ^ (2 * j) * localCharge38 (planeReal N z) j| ≤
      planeAmp38 z ^ 2 * 4 ^ (2 * j) * ((2 * j).factorial : ℝ) * (b * planeK38 N z) ^ (2 * j) := by
    rw [abs_mul, abs_of_nonneg hp]
    calc b ^ (2 * j) * |localCharge38 (planeReal N z) j|
        ≤ b ^ (2 * j) * (planeAmp38 z ^ 2 * 4 ^ (2 * j) * ((2 * j).factorial : ℝ) *
            planeK38 N z ^ (2 * j)) := mul_le_mul_of_nonneg_left hQ hp
      _ = _ := by rw [mul_pow]; ring
  have h1 := term_abs_le38 (d.val j) up (planeAmp38 z) (b * planeK38 N z)
    (b ^ (2 * j) * localCharge38 (planeReal N z) j) j hd0 hc.2 hbK0 hQ'
  have hterm : geomEnergyTerm b d.val N z j =
      d.val j / ((j.factorial : ℝ)) ^ 4 * (b ^ (2 * j) * localCharge38 (planeReal N z) j) := by
    unfold geomEnergyTerm alpha; ring
  rw [hterm]
  have hA0 := planeAmp38_nonneg z
  have hbK : b * planeK38 N z ≤ b * K' := mul_le_mul_of_nonneg_left hK hb.le
  have ha : (8 * (b * planeK38 N z)) ^ j / (j.factorial : ℝ) ≤
      (8 * (b * K')) ^ j / (j.factorial : ℝ) := by
    gcongr
  have ha0 : 0 ≤ (8 * (b * planeK38 N z)) ^ j / (j.factorial : ℝ) := by positivity
  calc _ ≤ up * planeAmp38 z ^ 2 * ((8 * (b * planeK38 N z)) ^ j / (j.factorial : ℝ)) ^ 2 := h1
    _ ≤ up * A' ^ 2 * ((8 * (b * K')) ^ j / (j.factorial : ℝ)) ^ 2 := by gcongr
    _ ≤ up * A' ^ 2 * (Real.exp (8 * (b * K')) *
          ((8 * (b * K')) ^ j / (j.factorial : ℝ))) := by
        gcongr; exact sq_le_exp_mul38 _ (by positivity) j
    _ = _ := by ring

/-- Summability of the geometric energy series on every finite plane (no divergent `tsum`). -/
theorem geomEnergy_summable (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    Summable (geomEnergyTerm b d.val N z) :=
  Summable.of_norm_bounded (summable_majorant38 up (planeAmp38 z) (b * planeK38 N z)) fun j => by
    rw [Real.norm_eq_abs]
    exact geomTerm_le_majorant lo up b hb hlo hlu d N z j _ _ le_rfl le_rfl

/-- The geometric energy series sums to `geomEnergy`. -/
theorem geomEnergy_hasSum (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    HasSum (geomEnergyTerm b d.val N z) (geomEnergy b d.val N z) :=
  (geomEnergy_summable lo up b hb hlo hlu d N z).hasSum

/-- The geometric energy is nonnegative. -/
theorem geomEnergy_nonneg (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    0 ≤ geomEnergy b d.val N z :=
  tsum_nonneg fun j =>
    mul_nonneg (alpha_nonneg lo up b hb hlo hlu d j) (localCharge38_plane_nonneg N z j)

/-- The exponential bound `E_V ≤ c₊ A² e^{16 b K_N}`. -/
theorem geomEnergy_le (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    geomEnergy b d.val N z ≤ up * planeAmp38 z ^ 2 * Real.exp (16 * b * planeK38 N z) := by
  have h := tsum_majorant38 up (planeAmp38 z) (b * planeK38 N z)
  rw [show 16 * b * planeK38 N z = 16 * (b * planeK38 N z) by ring, ← h]
  unfold geomEnergy
  refine Summable.tsum_le_tsum (f := geomEnergyTerm b d.val N z) (fun j => ?_)
    (geomEnergy_summable lo up b hb hlo hlu d N z) (summable_majorant38 _ _ _)
  exact (le_abs_self _).trans (geomTerm_le_majorant lo up b hb hlo hlu d N z j _ _ le_rfl le_rfl)

/-- Mass lower bound `E_V ≥ c₋ ∑ |z_i|²`, from the `j = 0` term alone. -/
theorem geomEnergy_ge_lower_mass (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    lo * ∑ i : Fin (2 * N + 1), ‖z i‖ ^ 2 ≤ geomEnergy b d.val N z := by
  have h := (geomEnergy_summable lo up b hb hlo hlu d N z).le_tsum 0 (fun j _ =>
    mul_nonneg (alpha_nonneg lo up b hb hlo hlu d j) (localCharge38_plane_nonneg N z j))
  have h0 : geomEnergyTerm b d.val N z 0 =
      d.val 0 * ∑ i : Fin (2 * N + 1), ‖z i‖ ^ 2 := by
    unfold geomEnergyTerm alpha
    rw [localCharge38_zero_plane]
    simp
  have hc := (d.property.2.2 0).1
  have hs : 0 ≤ ∑ i : Fin (2 * N + 1), ‖z i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have h' : d.val 0 * ∑ i : Fin (2 * N + 1), ‖z i‖ ^ 2 ≤ geomEnergy b d.val N z := by
    rw [← h0]; exact h
  nlinarith

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
