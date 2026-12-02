import LiebLiniger.FixedPeriod.Conditional.Nls004G07Split
import NlsGge.Spectral.ReservedEnergyCoercivity38V1

/-!
# NLS-004 G09: reserved-energy coercivity for the geometric weights (SUPPORT-ONLY)

For fixed `b lo up` with `0 < b`, `0 < lo`, `lo ≤ up`, there are constants `c, R0 > 0`, chosen before
`d : BoundedCoefficients lo up`, `N` and `z : FourierPlane N`, such that
`R0 ≤ planeH1Norm38 N z → c * exp (c * (planeH1Norm38 N z)^(1/4)) ≤ E_B b d.val N z`, where `E_B` is the
literal series `∑' j, alpha b d (j+1) * Q_j(z)` of `Nls004G07Split`.

Correspondence with the task text: `FourierField 1 N z` is the smooth representative `planeReal N z`
(so `Q_j = localCharge38 (planeReal N z) j`, the charge of order `2j`) and `planeH1Norm38 N z` is the
`H^1` norm `‖planeH1Embedding38 N z‖ = (∑ (1+n²)|z_n|²)^(1/2)` of the same plane point.

Proof: the moment inequalities `sqrt(Q_1)^(j+1) ≤ Q_j` (`j ≥ 1`) and `R²/4 ≤ Q_1` are the existing NLS
`planeMoment_sqrt38` and `planeQ2_ge_H1_sq38` (Jensen on the nonnegative height measure from the trace formula).
The geometric factor `b^(2j+2)` is absorbed by applying the existing scalar coercivity
`reservedCoercivityAbstract38` to `Q'_j = b^(2j+2) Q_j` and `H' = b^4 Q_1`; no `ENNReal`/G25 object is used
and the comparison is between summable nonnegative real series.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot NlsGge.Schur NlsGge.HierarchyRiccati.Core

/-- G09: reserved-energy coercivity `c * exp (c * ‖z‖_{H¹}^(1/4)) ≤ E_B` for `‖z‖_{H¹} ≥ R0`, with `c, R0`
depending only on `b, lo, up`. -/
theorem reservedEnergy_coercive_geom (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up) :
    ∃ c R0 : ℝ, 0 < c ∧ 0 < R0 ∧
      ∀ (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N),
        R0 ≤ planeH1Norm38 N z →
        c * Real.exp (c * (planeH1Norm38 N z) ^ (1 / 4 : ℝ)) ≤ E_B b d.val N z := by
  obtain ⟨g, R₀, hg, hR₀, h⟩ :=
    NlsGge.Weights.reservedCoercivityAbstract38 lo up hlo hlu (b ^ 4 / 4) (by positivity)
  refine ⟨g, R₀, hg, by linarith, fun d N z hR => ?_⟩
  set R := planeH1Norm38 N z with hRdef
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hH : R ^ 2 / 4 ≤ localCharge38 (planeReal N z) 1 := planeQ2_ge_H1_sq38 N z R hR1 le_rfl
  have hb2 : 0 ≤ b ^ 2 := by positivity
  have hsq : Real.sqrt (b ^ 4 * localCharge38 (planeReal N z) 1) =
      b ^ 2 * Real.sqrt (localCharge38 (planeReal N z) 1) := by
    rw [Real.sqrt_mul (by positivity), show b ^ 4 = (b ^ 2) ^ 2 by ring, Real.sqrt_sq hb2]
  have hshape : ∀ j : ℕ, NlsGge.coefficient d.val (j + 1) * (b ^ (2 * j + 2) * localCharge38 (planeReal N z) j) =
      alpha b d.val (j + 1) * localCharge38 (planeReal N z) j := by
    intro j
    unfold NlsGge.coefficient alpha
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    ring
  have hsum : Summable (fun j : ℕ => NlsGge.coefficient d.val (j + 1) *
      (b ^ (2 * j + 2) * localCharge38 (planeReal N z) j)) := by
    simp_rw [hshape]
    exact E_B_summable lo up b hb hlo hlu d N z
  have key := h d.val (fun j => (d.property.2.2 j).1) (fun j => (d.property.2.2 j).2) R
    (b ^ 4 * localCharge38 (planeReal N z) 1) hR (by
      have := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ b ^ 4)
      linarith)
    (fun j => b ^ (2 * j + 2) * localCharge38 (planeReal N z) j)
    (fun j => mul_nonneg (by positivity) (localCharge38_plane_nonneg N z j))
    (fun j hj => by
      show Real.sqrt (b ^ 4 * localCharge38 (planeReal N z) 1) ^ (j + 1) ≤ _
      rw [hsq, mul_pow, show b ^ (2 * j + 2) = (b ^ 2) ^ (j + 1) by rw [← pow_mul]; ring_nf]
      exact mul_le_mul_of_nonneg_left (planeMoment_sqrt38 N z j hj) (by positivity))
    hsum
  have hE : E_B b d.val N z = ∑' j : ℕ, NlsGge.coefficient d.val (j + 1) *
      (b ^ (2 * j + 2) * localCharge38 (planeReal N z) j) := by
    unfold E_B
    exact (tsum_congr hshape).symm
  rw [hE]
  exact key

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
