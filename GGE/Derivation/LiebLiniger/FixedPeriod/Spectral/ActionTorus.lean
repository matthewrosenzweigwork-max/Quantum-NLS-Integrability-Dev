import LiebLiniger.FixedPeriod.FiniteRotations
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff

/-! Whole coordinate atom F0-018. Only positive-action coordinates carry circle
phases; zero coordinates are literally zero. The topology on RotationL2 is its
strong lp2 norm. A summable uniform bound 4*I on squared coordinate distances
makes the squared-distance series continuous, by finite-head/uniform-tail
control. This earns norm continuity before product compactness is used.
No physical Birkhoff map, inverse map, or physical compactness is assumed. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ENNReal BigOperators
namespace LiebLiniger.FixedPeriod.FiniteRotations

/-- Only coordinates with positive action have a phase. -/
abbrev ActiveAction (I : ℤ → ℝ) := {n : ℤ // 0 < I n}

/-- The actual compact product of unit circles on active integer indices. -/
abbrev ActionPhases (I : ℤ → ℝ) := ActiveAction I → Circle

/-- Literal source phase parameterization, with no phase at a zero action. -/
def actionPhaseCoordinate (I : ℤ → ℝ) (theta : ActionPhases I) (n : ℤ) : ℂ :=
  if hn : 0 < I n then (Real.sqrt (I n) : ℂ) * (theta ⟨n, hn⟩ : ℂ) else 0

theorem actionPhaseCoordinate_norm_sq (I : ℤ → ℝ) (h0 : ∀ n, 0 ≤ I n)
    (theta : ActionPhases I) (n : ℤ) :
    ‖actionPhaseCoordinate I theta n‖^2 = I n := by
  by_cases hn : 0 < I n
  · rw [actionPhaseCoordinate, dite_eq_left hn, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (h0 n)]
  · have hz : I n = 0 := le_antisymm (le_of_not_gt hn) (h0 n)
    rw [actionPhaseCoordinate, dite_eq_right hn, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact hz.symm

/-- Membership in actual lp2 is proved from summability before the vector exists. -/
def actionPhaseMap (I : ℤ → ℝ) (h0 : ∀ n, 0 ≤ I n) (hI : Summable I)
    (theta : ActionPhases I) : RotationL2 :=
  ⟨actionPhaseCoordinate I theta,
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        hI.congr (fun n => (actionPhaseCoordinate_norm_sq I h0 theta n).symm))⟩

@[simp] theorem actionPhaseMap_apply (I : ℤ → ℝ) (h0 : ∀ n, 0 ≤ I n)
    (hI : Summable I) (theta : ActionPhases I) (n : ℤ) :
    actionPhaseMap I h0 hI theta n = actionPhaseCoordinate I theta n := rfl

theorem actionPhaseMap_mem_fiber (I : ℤ → ℝ) (h0 : ∀ n, 0 ≤ I n)
    (hI : Summable I) (theta : ActionPhases I) :
    actionFiber I (actionPhaseMap I h0 hI theta) :=
  actionPhaseCoordinate_norm_sq I h0 theta

/-- Each scalar coordinate is continuous for the source product topology. -/
theorem continuous_actionPhaseCoordinate (I : ℤ → ℝ) (n : ℤ) :
    Continuous (fun theta : ActionPhases I => actionPhaseCoordinate I theta n) := by
  by_cases hn : 0 < I n
  · simp only [actionPhaseCoordinate, dite_eq_left hn]
    exact continuous_const.mul
      ((continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).comp
        (continuous_apply (⟨n, hn⟩ : ActiveAction I)))
  · simp only [actionPhaseCoordinate, dite_eq_right hn]
    exact continuous_const

/-- Actual squared residual sums are finite before the real tsum norm identity. -/
theorem actionPhaseMap_distance_sq_hasSum (I : ℤ → ℝ) (h0 : ∀ n, 0 ≤ I n)
    (hI : Summable I) (theta phi : ActionPhases I) :
    HasSum (fun n : ℤ =>
      ‖actionPhaseCoordinate I theta n - actionPhaseCoordinate I phi n‖^2)
      (‖actionPhaseMap I h0 hI theta - actionPhaseMap I h0 hI phi‖^2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (actionPhaseMap I h0 hI theta - actionPhaseMap I h0 hI phi)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply,
    actionPhaseMap_apply] using h

/-- Strong lp2 continuity. continuous_tsum is applied to the squared distances,
not to the generally nonsummable radii sqrt(I). Its proof uses finite heads
and the uniform summable tail bound, precisely the source strategy. -/
theorem continuous_actionPhaseMap (I : ℤ → ℝ) (h0 : ∀ n, 0 ≤ I n)
    (hI : Summable I) : Continuous (actionPhaseMap I h0 hI) := by
  rw [continuous_iff_continuousAt]
  intro phi
  have hbound (n : ℤ) (theta : ActionPhases I) :
      ‖‖actionPhaseCoordinate I theta n - actionPhaseCoordinate I phi n‖^2‖ ≤
        4 * I n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact actionFiber_sq_distance_le (actionPhaseMap_mem_fiber I h0 hI theta)
      (actionPhaseMap_mem_fiber I h0 hI phi) n
  have hs : Continuous (fun theta : ActionPhases I => ∑' n : ℤ,
      ‖actionPhaseCoordinate I theta n - actionPhaseCoordinate I phi n‖^2) :=
    continuous_tsum (fun n =>
      ((continuous_actionPhaseCoordinate I n).sub continuous_const).norm.pow 2)
      (hI.mul_left 4) hbound
  have hzero : Tendsto (fun theta : ActionPhases I => ∑' n : ℤ,
      ‖actionPhaseCoordinate I theta n - actionPhaseCoordinate I phi n‖^2)
      (𝓝 phi) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), tsum_zero] using
      hs.tendsto phi
  have hnorm (theta : ActionPhases I) :
      ‖actionPhaseMap I h0 hI theta - actionPhaseMap I h0 hI phi‖^2 =
        ∑' n : ℤ, ‖actionPhaseCoordinate I theta n - actionPhaseCoordinate I phi n‖^2 :=
    (actionPhaseMap_distance_sq_hasSum I h0 hI theta phi).tsum_eq.symm
  have hsq : Tendsto
      (fun theta : ActionPhases I =>
        ‖actionPhaseMap I h0 hI theta - actionPhaseMap I h0 hI phi‖^2)
      (𝓝 phi) (𝓝 (0 : ℝ)) := by
    simpa only [hnorm] using hzero
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq
  change Tendsto
    (fun theta : ActionPhases I =>
      Real.sqrt (‖actionPhaseMap I h0 hI theta - actionPhaseMap I h0 hI phi‖^2))
    (𝓝 phi) (𝓝 (Real.sqrt (0 : ℝ))) at h
  have hf :
      (fun theta : ActionPhases I =>
        Real.sqrt (‖actionPhaseMap I h0 hI theta - actionPhaseMap I h0 hI phi‖^2)) =
      (fun theta : ActionPhases I =>
        ‖actionPhaseMap I h0 hI theta - actionPhaseMap I h0 hI phi‖) := by
    funext theta
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hf, Real.sqrt_zero] at h
  exact h

/-- Recover only active phases. The denominator is strictly positive at every
index in this domain; zero coordinates never acquire a phase. -/
def actionFiberPhases (I : ℤ → ℝ) (z : {z : RotationL2 // actionFiber I z}) :
    ActionPhases I := fun n =>
  ⟨z.val n.val / (Real.sqrt (I n.val) : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    have hrootpos : 0 < Real.sqrt (I n.val) := Real.sqrt_pos.mpr n.property
    have hnorm : ‖z.val n.val‖ = Real.sqrt (I n.val) :=
      (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        ((z.property n.val).trans (Real.sq_sqrt n.property.le).symm)
    rw [norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrootpos,
      div_self (ne_of_gt hrootpos)]⟩

/-- Actual two-sided phase parameterization of the entire fixed-action fiber. -/
def actionPhaseEquiv (I : ℤ → ℝ) (h0 : ∀ n, 0 ≤ I n) (hI : Summable I) :
    ActionPhases I ≃ {z : RotationL2 // actionFiber I z} where
  toFun theta := ⟨actionPhaseMap I h0 hI theta, actionPhaseMap_mem_fiber I h0 hI theta⟩
  invFun := actionFiberPhases I
  left_inv theta := by
    funext n
    apply Circle.ext
    change actionPhaseCoordinate I theta n.val / (Real.sqrt (I n.val) : ℂ) =
      (theta n : ℂ)
    rw [actionPhaseCoordinate, dite_eq_left n.property]
    exact mul_div_cancel_left₀ _ (by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr n.property))
  right_inv z := by
    apply Subtype.ext
    apply lp.ext
    funext n
    change actionPhaseCoordinate I (actionFiberPhases I z) n = z.val n
    by_cases hn : 0 < I n
    · rw [actionPhaseCoordinate, dite_eq_left hn]
      change (Real.sqrt (I n) : ℂ) * (z.val n / (Real.sqrt (I n) : ℂ)) = z.val n
      rw [mul_div_cancel₀ _ (by
        exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hn))]
    · have hIzero : I n = 0 := le_antisymm (le_of_not_gt hn) (h0 n)
      have hz : z.val n = 0 := by
        apply norm_eq_zero.mp
        have hs := z.property n
        rw [hIzero] at hs
        nlinarith only [hs, norm_nonneg (z.val n)]
      simp only [actionPhaseCoordinate, dite_eq_right hn, hz]

/-- Homeomorphism from the actual compact product of active circles onto the
entire action fiber in its strong lp2 subspace topology. The inverse is
continuous by compact-to-Hausdorff closedness, after norm continuity is earned. -/
def actionPhaseHomeomorph (I : ℤ → ℝ) (h0 : ∀ n, 0 ≤ I n) (hI : Summable I) :
    ActionPhases I ≃ₜ {z : RotationL2 // actionFiber I z} := by
  let e := actionPhaseEquiv I h0 hI
  have hc : Continuous e :=
    (continuous_actionPhaseMap I h0 hI).subtype_mk (actionPhaseMap_mem_fiber I h0 hI)
  exact e.toHomeomorphOfContinuousClosed hc hc.isClosedMap

@[simp] theorem actionPhaseHomeomorph_apply (I : ℤ → ℝ) (h0 : ∀ n, 0 ≤ I n)
    (hI : Summable I) (theta : ActionPhases I) :
    ((actionPhaseHomeomorph I h0 hI) theta : RotationL2) =
      actionPhaseMap I h0 hI theta := rfl

@[simp] theorem actionPhaseHomeomorph_symm_apply (I : ℤ → ℝ) (h0 : ∀ n, 0 ≤ I n)
    (hI : Summable I) (z : {z : RotationL2 // actionFiber I z}) :
    (actionPhaseHomeomorph I h0 hI).symm z = actionFiberPhases I z := rfl

/-- The same literal phase map is injective and its image is exactly the fiber. -/
theorem actionPhaseMap_range (I : ℤ → ℝ) (h0 : ∀ n, 0 ≤ I n) (hI : Summable I) :
    Function.Injective (actionPhaseMap I h0 hI) ∧
      range (actionPhaseMap I h0 hI) = {z : RotationL2 | actionFiber I z} := by
  constructor
  · intro theta phi heq
    apply (actionPhaseEquiv I h0 hI).injective
    exact Subtype.ext heq
  · ext z
    constructor
    · rintro ⟨theta, rfl⟩
      exact actionPhaseMap_mem_fiber I h0 hI theta
    · intro hz
      refine ⟨actionFiberPhases I ⟨z, hz⟩, ?_⟩
      exact congrArg Subtype.val ((actionPhaseEquiv I h0 hI).apply_symm_apply ⟨z, hz⟩)

/-- Whole F0-018 compactness, including all zero coordinates. If a proposed
real action is negative the fiber is empty, so the compactness statement itself
needs only summability, as in the packet's proposed declaration. -/
theorem actionFiber_compact (I : ℤ → ℝ) (hI : Summable I) :
    IsCompact {z : RotationL2 | actionFiber I z} := by
  by_cases h0 : ∀ n, 0 ≤ I n
  · rw [← (actionPhaseMap_range I h0 hI).2]
    exact isCompact_range (continuous_actionPhaseMap I h0 hI)
  · have hempty : {z : RotationL2 | actionFiber I z} = ∅ := by
      ext z
      constructor
      · intro hz
        exfalso
        apply h0
        intro n
        rw [← hz n]
        exact sq_nonneg _
      · intro hz
        exact False.elim hz
    rw [hempty]
    exact isCompact_empty

end LiebLiniger.FixedPeriod.FiniteRotations
