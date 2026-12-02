import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseBetheRootUniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds

/-!
The existence and uniqueness of the exact physical positive two-body
Lieb–Liniger Bethe root from the original fixed-period manuscript's
contact equation, with precisely the original epsilon/L normalization.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

open Filter
open scoped Topology

/-- For every positive coupling and period, the exact contact equation
has a positive phase in (0,pi/2); this is not a numerical approximation
or an assumed solution. -/
theorem bethe_phase_exists (L eps : ℝ) (hL : 0 < L) (heps : 0 < eps) :
    ∃ theta : ℝ, theta ∈ Set.Ioo 0 (Real.pi / 2) ∧
      4 * theta * Real.tan theta = eps * L := by
  have hA : 0 < eps * L := mul_pos heps hL
  have hquarter : (1 / 4 : ℝ) < Real.pi / 2 := by
    have hpi := Real.pi_gt_three
    norm_num at *
    linarith
  have htend : ∀ᶠ x in 𝓝[<] (Real.pi / 2),
      eps * L < Real.tan x :=
    Real.tendsto_tan_pi_div_two.eventually_gt_atTop (eps * L)
  have hnear : ∀ᶠ x in 𝓝[<] (Real.pi / 2),
      x ∈ Set.Ioo (1 / 4 : ℝ) (Real.pi / 2) :=
    Ioo_mem_nhdsLT hquarter
  obtain ⟨t, ⟨ht1, ht2⟩, htan⟩ := (hnear.and htend).exists
  have htpos : 0 < t := by linarith
  have htanpos : 0 < Real.tan t := lt_trans hA htan
  have hfactor : 1 < 4 * t := by linarith
  have hmul : Real.tan t < 4 * t * Real.tan t := by
    convert mul_lt_mul_of_pos_left hfactor htanpos using 1 <;> ring
  have hupper : eps * L < 4 * t * Real.tan t := lt_trans htan hmul
  have htancont : ContinuousOn Real.tan (Set.Icc (0 : ℝ) t) := by
    apply Real.continuousOn_tan_Ioo.mono
    intro x hx
    have hpi := Real.pi_pos
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn (fun x : ℝ => 4 * x * Real.tan x)
      (Set.Icc (0 : ℝ) t) :=
    (continuousOn_const.mul continuousOn_id).mul htancont
  have hmem :
      eps * L ∈ Set.Icc ((fun x : ℝ => 4 * x * Real.tan x) 0)
        ((fun x : ℝ => 4 * x * Real.tan x) t) := by
    simp only [Set.mem_Icc, mul_zero, Real.tan_zero]
    exact ⟨le_of_lt hA, le_of_lt hupper⟩
  obtain ⟨theta, htheta, hroot⟩ :=
    (intermediate_value_Icc (le_of_lt htpos) hcont hmem)
  have htheta_pos : 0 < theta := by
    by_contra hn
    have heq : theta = 0 := le_antisymm (le_of_not_gt hn) htheta.1
    rw [heq] at hroot
    simp only [mul_zero, zero_mul] at hroot
    exact (ne_of_gt hA) hroot.symm
  exact ⟨theta, ⟨htheta_pos, lt_of_le_of_lt htheta.2 ht2⟩, hroot⟩

/-- The exact physical positive two-body Bethe root exists in (0,pi/L)
for every positive coupling epsilon and positive fixed period L, with
the original unscaled contact equation 2*k*tan(kL/2)=epsilon. -/
theorem bethe_positive_root_exists (L eps : ℝ)
    (hL : 0 < L) (heps : 0 < eps) :
    ∃ k : ℝ, 0 < k ∧ k < Real.pi / L ∧
      2 * k * Real.tan (k * L / 2) = eps := by
  obtain ⟨theta, htheta, hroot⟩ := bethe_phase_exists L eps hL heps
  refine ⟨2 * theta / L, ?_, ?_, ?_⟩
  · exact div_pos (mul_pos (by norm_num : (0:ℝ) < 2) htheta.1) hL
  · apply (div_lt_div_iff_of_pos_right hL).2
    linarith [htheta.2]
  · have hphase : (2 * theta / L) * L / 2 = theta := by
      field_simp [ne_of_gt hL]
    rw [hphase]
    calc
      2 * (2 * theta / L) * Real.tan theta =
          (4 * theta * Real.tan theta) / L := by ring
      _ = eps := (div_eq_iff (ne_of_gt hL)).2 hroot


/-- The original physical interval 0 < k < pi/L is equivalent to the
required principal-phase condition for the contact equation. -/
theorem bethe_positive_root_phase
    (L k : ℝ) (hL : 0 < L) (hk : 0 < k)
    (hupper : k < Real.pi / L) :
    k * L / 2 ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hmul : k * L < Real.pi := by
    calc
      k * L < (Real.pi / L) * L :=
        mul_lt_mul_of_pos_right hupper hL
      _ = Real.pi := by field_simp [ne_of_gt hL]
  constructor
  · exact div_pos (mul_pos hk hL) (by norm_num)
  · exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).2 hmul

/-- Complete existence and uniqueness of the exact original positive
two-body Bethe root on (0,pi/L), with physical epsilon/L normalization. -/
theorem bethe_positive_root_existsUnique (L eps : ℝ)
    (hL : 0 < L) (heps : 0 < eps) :
    ∃! k : ℝ, 0 < k ∧ k < Real.pi / L ∧
      2 * k * Real.tan (k * L / 2) = eps := by
  obtain ⟨k, hkpos, hkupper, hroot⟩ :=
    bethe_positive_root_exists L eps hL heps
  refine ⟨k, ⟨hkpos, hkupper, hroot⟩, ?_⟩
  intro y hy
  have hphasek := bethe_positive_root_phase L k hL hkpos hkupper
  have hphasey := bethe_positive_root_phase L y hL hy.1 hy.2.1
  exact (bethe_positive_root_unique L eps hL k y hkpos hy.1
    hphasek hphasey hroot hy.2.2).symm


end LLFP.A009Reuse
