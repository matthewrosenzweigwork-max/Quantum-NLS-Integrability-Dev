import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! LLFP-A-006: exact positive two-particle contact root, SOURCE ONLY.
The local arctangent endpoint is a proof device, not a source cutoff. -/
set_option autoImplicit false
noncomputable section
open Set

namespace LiebLiniger.FixedPeriod

/-- The exact contact equation has one root in its full physical interval. -/
theorem contact_root_exists_unique (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    ∃! k : ℝ, k ∈ Set.Ioo 0 (Real.pi / L) ∧
      2 * k * Real.tan (k * L / 2) = ε := by
  let M : ℝ := 1 + ε * L / Real.pi
  let b : ℝ := Real.arctan M
  have hM : 1 < M := by
    dsimp [M]
    have hp : 0 < ε * L / Real.pi := div_pos (mul_pos hε hL) Real.pi_pos
    linarith
  have hb : Real.pi / 4 < b := by
    dsimp [b]
    simpa only [Real.arctan_one] using Real.arctan_strictMono hM
  have hbpos : 0 < b := by linarith [Real.pi_pos]
  have hbpi : b < Real.pi / 2 := Real.arctan_lt_pi_div_two M
  have htanb : Real.tan b = M := Real.tan_arctan M
  have hmul : (Real.pi / 4) * M = Real.pi / 4 + ε * L / 4 := by
    dsimp [M]
    field_simp [ne_of_gt Real.pi_pos]
    <;> ring
  have hlarge : ε * L / 4 < b * Real.tan b := by
    rw [htanb]
    have hh := mul_lt_mul_of_pos_right hb (show 0 < M by linarith)
    rw [hmul] at hh
    linarith [Real.pi_pos]
  have hcont : ContinuousOn (fun x : ℝ => x * Real.tan x) (Set.Icc 0 b) := by
    apply continuousOn_id.mul
    apply Real.continuousOn_tan_Ioo.mono
    intro x hx
    exact ⟨by linarith [Real.pi_pos, hx.1], lt_of_le_of_lt hx.2 hbpi⟩
  have htarget : ε * L / 4 ∈ Set.Icc ((fun x : ℝ => x * Real.tan x) 0)
      ((fun x : ℝ => x * Real.tan x) b) := by
    constructor
    · simpa only [zero_mul] using (le_of_lt (div_pos (mul_pos hε hL) (by norm_num : (0 : ℝ) < 4)))
    · exact hlarge.le
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc hbpos.le hcont htarget
  have hxpos : 0 < x := by
    have hprod : 0 < ε * L / 4 := div_pos (mul_pos hε hL) (by norm_num)
    by_contra hn
    have hz : x = 0 := le_antisymm (le_of_not_gt hn) hx.1
    subst x
    simp only [zero_mul] at heq
    linarith
  have hxpi : x < Real.pi / 2 := lt_of_le_of_lt hx.2 hbpi
  have hscaled : (2 * x / L) * L / 2 = x := by
    field_simp [ne_of_gt hL]
  have hk : 2 * x / L ∈ Set.Ioo 0 (Real.pi / L) := by
    constructor
    · exact div_pos (mul_pos (by norm_num) hxpos) hL
    · apply (div_lt_div_iff_of_pos_right hL).2
      linarith
  have hroot : 2 * (2 * x / L) * Real.tan ((2 * x / L) * L / 2) = ε := by
    rw [hscaled]
    field_simp [ne_of_gt hL]
    nlinarith [heq]
  have hmono : StrictMonoOn (fun k : ℝ => 2 * k * Real.tan (k * L / 2))
      (Set.Ioo 0 (Real.pi / L)) := by
    intro k hk' j hj' hkj
    have hkarg : 0 < k * L / 2 := div_pos (mul_pos hk'.1 hL) (by norm_num)
    have hjarg : j * L / 2 < Real.pi / 2 := by
      have hbound : j * L < Real.pi := by
        have h := (lt_div_iff₀ hL).mp hj'.2
        nlinarith
      linarith
    have harg : k * L / 2 < j * L / 2 := by nlinarith
    have htan : Real.tan (k * L / 2) < Real.tan (j * L / 2) :=
      Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hkarg.le hjarg harg
    have htanpos : 0 < Real.tan (k * L / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hkarg (lt_trans harg hjarg)
    calc
      2 * k * Real.tan (k * L / 2) < 2 * j * Real.tan (k * L / 2) :=
        mul_lt_mul_of_pos_right (by linarith) htanpos
      _ ≤ 2 * j * Real.tan (j * L / 2) :=
        mul_le_mul_of_nonneg_left htan.le (mul_nonneg (by norm_num) hj'.1.le)
  refine ⟨2 * x / L, ⟨hk, hroot⟩, ?_⟩
  intro y hy
  exact hmono.injOn hy.1 hk (hy.2.trans hroot.symm)

end LiebLiniger.FixedPeriod
