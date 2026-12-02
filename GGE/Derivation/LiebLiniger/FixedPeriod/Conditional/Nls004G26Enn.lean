import LiebLiniger.FixedPeriod.Conditional.Nls004G26Bridge
import LiebLiniger.FixedPeriod.Conditional.Nls004G26Scale
import LiebLiniger.FixedPeriod.Conditional.Nls004G05ENN

/-!
# NLS-004 G26g (iii): the extended-nonnegative (`ENN`) form at period `L` (SUPPORT-ONLY, author Nls004G26gIII)

* `EENN L c N z = ∑' j, ofReal (coefficient c j) * QENN L j (periodFourierFieldL2 L N z)`: the period-`L`
  extended energy (a nonnegative extended-real sum; `FourierField L N z` of the plan is
  `periodFourierFieldL2 L N z`).
* `EENN_eq_EENN1_scaled` (the target): for every `L > 0`, every coefficient sequence `c` (no boundedness,
  no finiteness): `EENN L c N z = EENN1 (1/L) (c/L) N (√L z)`. Termwise, from `G25_QENN_dilation`,
  `G25_SL_periodFourierFieldL2` and the identity `alpha_j(1/L, c/L) * L^(2j+1) = coefficient c j`.
* Consequences for `c : BoundedCoefficients lo up`, transported from G05 P4 (`G05_EENN1_clause_b`) at
  `b = 1/L`, `d = c/L`: `EENN L c N z ≠ ⊤`, and the real charge series at period `L` has `HasSum` to
  `(EENN L c N z).toReal`.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory NlsGge NlsGge.Pilot NlsGge.Weights NlsGge.HierarchyRiccati.Core
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ENNReal ContDiff

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The period-`L` extended energy `∑' j, β_j * QENN L j (FourierField L N z)` with
`β_j = coefficient c j = c j / (j!)^4`, a nonnegative extended-real sum. -/
def EENN (L : ℝ) [Fact (0 < L)] (c : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (coefficient c j) * QENN L j (periodFourierFieldL2 L N z)

theorem EENN_def (L : ℝ) [Fact (0 < L)] (c : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) :
    EENN L c N z =
      ∑' j : ℕ, ENNReal.ofReal (coefficient c j) * QENN L j (periodFourierFieldL2 L N z) := rfl

/-- The unit-period plane class is the unit-period Fourier field. -/
theorem planeClass1_eq_periodFourierFieldL2 (N : ℕ) (w : FourierPlane N) :
    planeClass1 N w = periodFourierFieldL2 1 N w := by
  have hfun : planeRealL 1 N w = planeReal N w := by
    funext x
    unfold planeRealL planeReal planeField
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fourier_coe_apply]
    simp only [Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul, div_one]
  rw [periodFourierFieldL2_eq_smooth 1 N w]
  unfold planeClass1
  have key : ∀ (U V : ℝ → ℂ) (hUV : U = V) (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U) (hper : Function.Periodic U 1)
      (hV : ContDiff ℝ (∞ : WithTop ℕ∞) V) (hper' : Function.Periodic V 1),
      smoothPeriodL2 1 U hU hper = smoothPeriodL2 1 V hV hper' := by
    intro U V hUV hU hper hV hper'
    subst hUV
    rfl
  exact key _ _ hfun.symm _ _ _ _

/-- `G25_SL L (FourierField L N z) = FourierField 1 N (√L z)` in the unit-period physical-volume carrier. -/
theorem G25_SL_periodFourierFieldL2_eq_planeClass1 (L : ℝ) [Fact (0 < L)] (N : ℕ)
    (z : FourierPlane N) :
    G25_SL L (periodFourierFieldL2 L N z) =
      planeClass1 N (fun i => (Real.sqrt L : ℂ) * z i) := by
  apply (physicalHaarL2Equiv 1).injective
  rw [G25_SL_periodFourierFieldL2, planeClass1_eq_periodFourierFieldL2,
    physicalHaarL2Equiv_periodFourierFieldL2_one]

/-- The weight identity `alpha_j(1/L, c/L) * L^(2j+1) = coefficient c j`, with no hypothesis on `c`. -/
theorem alpha_inv_mul_pow (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (j : ℕ) :
    alpha (1 / L) (fun j => c j / L) j * L ^ (2 * j + 1) = coefficient c j := by
  have hL0 : L ≠ 0 := hL.ne'
  unfold alpha coefficient
  rw [one_div, inv_pow, pow_succ]
  field_simp
  ring

/-- **G26g (iii), the ENN form.** For every `L > 0` and every coefficient sequence, termwise with no
finiteness premise: `EENN L c N z = EENN1 (1/L) (c/L) N (√L z)`. -/
theorem EENN_eq_EENN1_scaled (L : ℝ) [Fact (0 < L)] (c : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) :
    EENN L c N z =
      EENN1 (1 / L) (fun j => c j / L) N (fun i => (Real.sqrt L : ℂ) * z i) := by
  have hL : 0 < L := Fact.out
  unfold EENN EENN1 QENN1
  refine tsum_congr fun j => ?_
  rw [← G25_SL_periodFourierFieldL2_eq_planeClass1, G25_QENN_dilation, ← mul_assoc,
    ← ENNReal.ofReal_mul' (pow_nonneg hL.le _), alpha_inv_mul_pow L hL]

/-- The scaled bounded coefficient sequence `c / L`. -/
def scaledBounded (L lo up : ℝ) (hL : 0 < L) (c : BoundedCoefficients lo up) :
    BoundedCoefficients (lo / L) (up / L) :=
  ⟨fun j => c.val j / L, div_pos c.property.1 hL,
    div_le_div_of_nonneg_right c.property.2.1 hL.le,
    fun j => ⟨div_le_div_of_nonneg_right (c.property.2.2 j).1 hL.le,
      div_le_div_of_nonneg_right (c.property.2.2 j).2 hL.le⟩⟩

theorem scaledBounded_val (L lo up : ℝ) (hL : 0 < L) (c : BoundedCoefficients lo up) :
    (scaledBounded L lo up hL c).val = fun j => c.val j / L := rfl

/-- The geometric energy term at `(1/L, c/L)` and `√L z` is the period-`L` term (no bounds on `c`). -/
theorem geomEnergyTerm_scale (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (N : ℕ) (z : FourierPlane N)
    (j : ℕ) :
    geomEnergyTerm (1 / L) (fun j => c j / L) N (fun i => (Real.sqrt L : ℂ) * z i) j =
      coefficient c j * periodLocalCharge L (planeRealL L N z) j := by
  have hfun : planeReal N (fun i => (Real.sqrt L : ℂ) * z i) =
      fun y => (L : ℂ) * planeRealL L N z (L * y) :=
    funext fun y => (planeRealL_scaled L hL N z y).symm
  rw [geomEnergyTerm_def, alpha_inv_eq L hL, hfun]
  exact NLS003.exponent_term_eq L hL c (planeRealL L N z) (contDiff_planeRealL L N z) j

/-- **G26g (iii), finiteness.** For bounded coefficients the period-`L` extended energy is finite. -/
theorem EENN_ne_top (lo up L : ℝ) [Fact (0 < L)] (hlo : 0 < lo) (hlu : lo ≤ up)
    (c : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    EENN L c.val N z ≠ ⊤ := by
  have hL : 0 < L := Fact.out
  rw [EENN_eq_EENN1_scaled]
  exact (G05_EENN1_clause_b (lo / L) (up / L) (1 / L) (one_div_pos.2 hL) (div_pos hlo hL)
    (div_le_div_of_nonneg_right hlu hL.le) (scaledBounded L lo up hL c) N _).1

/-- **G26g (iii), real series.** For bounded coefficients the real period-`L` charge series sums to the real
value of the (finite) extended energy. -/
theorem EENN_hasSum (lo up L : ℝ) [Fact (0 < L)] (hlo : 0 < lo) (hlu : lo ≤ up)
    (c : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    HasSum (fun j => coefficient c.val j * periodLocalCharge L (planeRealL L N z) j)
      (EENN L c.val N z).toReal := by
  have hL : 0 < L := Fact.out
  rw [EENN_eq_EENN1_scaled]
  have h := (G05_EENN1_clause_b (lo / L) (up / L) (1 / L) (one_div_pos.2 hL) (div_pos hlo hL)
    (div_le_div_of_nonneg_right hlu hL.le) (scaledBounded L lo up hL c) N
    (fun i => (Real.sqrt L : ℂ) * z i)).2
  have hfun : (fun j => coefficient c.val j * periodLocalCharge L (planeRealL L N z) j) =
      fun j => alpha (1 / L) (scaledBounded L lo up hL c).val j *
        localCharge38 (planeReal N (fun i => (Real.sqrt L : ℂ) * z i)) j := by
    funext j
    exact (geomEnergyTerm_scale L hL c.val N z j).symm
  rw [hfun]
  exact h

/-- **G26g (iii), real value.** For bounded coefficients `toReal` of the extended energy is `energyL`. -/
theorem EENN_toReal_eq_energyL (lo up L : ℝ) [Fact (0 < L)] (hlo : 0 < lo) (hlu : lo ≤ up)
    (c : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    (EENN L c.val N z).toReal = energyL L c.val N z :=
  ((EENN_hasSum lo up L hlo hlu c N z).tsum_eq).symm

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
