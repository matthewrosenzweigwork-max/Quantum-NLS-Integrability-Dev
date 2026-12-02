import LiebLiniger.FixedPeriod.Conditional.Nls004R7Split
import LiebLiniger.FixedPeriod.Conditional.Nls004G05Spectral

/-!
# NLS-004 G07: real-valued energy split `E_V = E_Vstar + eta * E_B` (SUPPORT-ONLY)

Finite-plane energy split for `d : BoundedCoefficients lo up`, `0 < b`, with the literal series

* `E_B b d N z = ∑' j, alpha b d (j+1) * Q_j(z)` with `Q_j(z) = localCharge38 (planeReal N z) j`;
* `E_Vstar b lo up d N z = ∑' j, dstar b d j * b^(2j) * Q_j(z) / (j!)^4`;
* `E_V` is the existing `geomEnergy b d.val N z` (G05).

(G07a) `E_B` is a summable series with `0 ≤ eta * E_B ≤ E_V`; (G07b) the series of `E_Vstar` is summable and
`E_V = E_Vstar + eta * E_B`. Nonnegativity of the charges is the existing `localCharge38_plane_nonneg`;
summability of `E_V` is `geomEnergy_summable` (G05). No hypothesis beyond `BoundedCoefficients` is used.
No ENNReal/G25 object is involved.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot NlsGge.HierarchyRiccati.Core

/-- The reserved energy `E_B(z) = ∑' j, alpha_(j+1) * Q_j(z)` (literal series). -/
def E_B (b : ℝ) (d : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) : ℝ :=
  ∑' j : ℕ, alpha b d (j + 1) * localCharge38 (planeReal N z) j

/-- The reduced energy `E_Vstar(z) = ∑' j, dstar_j * b^(2j) * Q_j(z) / (j!)^4` (literal series). -/
def E_Vstar (b : ℝ) (lo up : ℝ) (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) : ℝ :=
  ∑' j : ℕ, dstar b d j * b ^ (2 * j) * localCharge38 (planeReal N z) j /
    ((Nat.factorial j : ℝ)) ^ 4

/-- G07a (summability): the shifted energy series is summable on every finite plane. -/
theorem E_B_summable (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    Summable (fun j : ℕ => alpha b d.val (j + 1) * localCharge38 (planeReal N z) j) := by
  have hη : 0 < 4 * eta b lo up :=
    mul_pos (by norm_num) (eta_pos b hb hlo (lt_of_lt_of_le hlo hlu))
  have hQ : ∀ j, 0 ≤ localCharge38 (planeReal N z) j := fun j => localCharge38_plane_nonneg N z j
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (alpha_nonneg lo up b hb hlo hlu d (j + 1)) (hQ j)) (fun j => ?_)
    ((geomEnergy_summable lo up b hb hlo hlu d N z).mul_left (4 * eta b lo up)⁻¹)
  have h := mul_le_mul_of_nonneg_right (four_eta_alpha_succ_le d hb j) (hQ j)
  show _ ≤ (4 * eta b lo up)⁻¹ * (alpha b d.val j * localCharge38 (planeReal N z) j)
  rw [inv_mul_eq_div, le_div_iff₀ hη]
  linarith [h]

/-- G07a (bounds): `0 ≤ eta * E_B ≤ E_V`. -/
theorem eta_E_B_bounds (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    0 ≤ eta b lo up * E_B b d.val N z ∧ eta b lo up * E_B b d.val N z ≤ geomEnergy b d.val N z := by
  have hη := eta_pos b hb hlo (lt_of_lt_of_le hlo hlu)
  have hQ : ∀ j, 0 ≤ localCharge38 (planeReal N z) j := fun j => localCharge38_plane_nonneg N z j
  have hS := E_B_summable lo up b hb hlo hlu d N z
  refine ⟨mul_nonneg hη.le (tsum_nonneg fun j =>
    mul_nonneg (alpha_nonneg lo up b hb hlo hlu d (j + 1)) (hQ j)), ?_⟩
  unfold E_B geomEnergy
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun j => ?_) (hS.mul_left _)
    (geomEnergy_summable lo up b hb hlo hlu d N z)
  have h1 := mul_le_mul_of_nonneg_right (four_eta_alpha_succ_le d hb j) (hQ j)
  have h2 : 0 ≤ eta b lo up * (alpha b d.val (j + 1) * localCharge38 (planeReal N z) j) :=
    mul_nonneg hη.le (mul_nonneg (alpha_nonneg lo up b hb hlo hlu d (j + 1)) (hQ j))
  show _ ≤ alpha b d.val j * localCharge38 (planeReal N z) j
  nlinarith [h1, h2]

/-- G07b (finiteness): the series defining `E_Vstar` is summable. -/
theorem E_Vstar_summable (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    Summable (fun j : ℕ => dstar b d j * b ^ (2 * j) * localCharge38 (planeReal N z) j /
      ((Nat.factorial j : ℝ)) ^ 4) :=
  (energy_split_series hb hlo hlu d (fun j => localCharge38 (planeReal N z) j)
    (geomEnergy_summable lo up b hb hlo hlu d N z)
    (E_B_summable lo up b hb hlo hlu d N z)).1

/-- G07b (split): `E_V = E_Vstar + eta * E_B` on every finite plane. -/
theorem energy_split (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    geomEnergy b d.val N z = E_Vstar b lo up d N z + eta b lo up * E_B b d.val N z :=
  ((energy_split_series hb hlo hlu d (fun j => localCharge38 (planeReal N z) j)
    (geomEnergy_summable lo up b hb hlo hlu d N z)
    (E_B_summable lo up b hb hlo hlu d N z)).2).symm

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
