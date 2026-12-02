import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-! Finite coordinate rotations are strongly dense on the actual complex action torus.
Source: frozen LLFP TeX line 245. The packet's 243--244 excerpt is mislocated.
The ambient topology is the norm topology of lp (fun _ : Int => Complex) 2.
The proof uses the pinned lp.hasSum_single theorem, whose proof is the same
finite-coordinate squared-norm tail argument, and also proves the explicit
source bound with constant four. No Birkhoff map is supplied or assumed here. -/
set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology BigOperators ENNReal

namespace LiebLiniger.FixedPeriod.FiniteRotations

abbrev RotationL2 := lp (fun _ : ℤ => ℂ) 2

/-- Literal fixed-action torus, including every zero action. -/
def actionFiber (I : ℤ → ℝ) (z : RotationL2) : Prop :=
  ∀ n, ‖z n‖ ^ 2 = I n

/-- The actual unit-complex coordinate action for arbitrary real angles. -/
def rotateCoordinates (θ : ℤ → ℝ) (z : RotationL2) : RotationL2 :=
  ⟨fun n => Complex.exp ((θ n : ℂ) * Complex.I) * z n,
    (lp.memℓp z).mono' (fun n => by
      simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] using
        (le_refl ‖z n‖))⟩

@[simp] theorem rotateCoordinates_apply (θ : ℤ → ℝ) (z : RotationL2) (n : ℤ) :
    rotateCoordinates θ z n = Complex.exp ((θ n : ℂ) * Complex.I) * z n := rfl

/-- Finite rotations are actual real-angle rotations supported on a finite set. -/
def finiteRotationOrbit (z : RotationL2) : Set RotationL2 :=
  {v | ∃ θ : ℤ → ℝ, Set.Finite {n | θ n ≠ 0} ∧ v = rotateCoordinates θ z}

theorem rotateCoordinates_norm_apply (θ : ℤ → ℝ) (z : RotationL2) (n : ℤ) :
    ‖rotateCoordinates θ z n‖ = ‖z n‖ := by
  rw [rotateCoordinates_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem actionFiber_rotateCoordinates {I : ℤ → ℝ} {z : RotationL2}
    (hz : actionFiber I z) (θ : ℤ → ℝ) : actionFiber I (rotateCoordinates θ z) := by
  intro n
  rw [rotateCoordinates_norm_apply]
  exact hz n

/-- The angle zero at a zero coordinate is the identity rotation, not a
division by zero convention used to assert a false phase-matching identity. -/
def coordinateMatchingAngle (z w : RotationL2) (n : ℤ) : ℝ :=
  if z n = 0 then 0 else Complex.arg (w n / z n)

/-- Only the chosen finite coordinates are rotated. -/
def finiteMatchingAngles (s : Finset ℤ) (z w : RotationL2) (n : ℤ) : ℝ :=
  if n ∈ s then coordinateMatchingAngle z w n else 0

theorem finiteMatchingAngles_finite (s : Finset ℤ) (z w : RotationL2) :
    Set.Finite {n | finiteMatchingAngles s z w n ≠ 0} := by
  apply s.finite_toSet.subset
  intro n hn
  by_contra hns
  change n ∉ s at hns
  exact hn (by simp only [finiteMatchingAngles, if_neg hns])

theorem actionFiber_norm_eq {I : ℤ → ℝ} {z w : RotationL2}
    (hz : actionFiber I z) (hw : actionFiber I w) (n : ℤ) : ‖w n‖ = ‖z n‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hw n).trans (hz n).symm)

/-- The chosen principal argument gives an exact phase, with zero coordinates
handled by equality of their actual squared norms first. -/
theorem coordinateMatchingAngle_matches {I : ℤ → ℝ} {z w : RotationL2}
    (hz : actionFiber I z) (hw : actionFiber I w) (n : ℤ) :
    Complex.exp ((coordinateMatchingAngle z w n : ℂ) * Complex.I) * z n = w n := by
  have hnorm := actionFiber_norm_eq hz hw n
  by_cases hn : z n = 0
  · have hwn : w n = 0 := norm_eq_zero.mp (by simpa only [hn, norm_zero] using hnorm)
    simp only [hn, hwn, mul_zero]
  · have hratio : ‖w n / z n‖ = 1 := by
      rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hn)]
    have hexp : Complex.exp ((Complex.arg (w n / z n) : ℂ) * Complex.I) = w n / z n := by
      have h := Complex.norm_mul_exp_arg_mul_I (w n / z n)
      simpa only [hratio, Complex.ofReal_one, one_mul] using h
    simp only [coordinateMatchingAngle, if_neg hn, hexp]
    exact div_mul_cancel₀ (w n) hn

/-- The finite-rotation witness equals the target on s and the original vector outside s. -/
theorem finiteMatchingRotation_apply {I : ℤ → ℝ} {z w : RotationL2}
    (hz : actionFiber I z) (hw : actionFiber I w) (s : Finset ℤ) (n : ℤ) :
    rotateCoordinates (finiteMatchingAngles s z w) z n = if n ∈ s then w n else z n := by
  by_cases hn : n ∈ s
  · simp only [rotateCoordinates_apply, finiteMatchingAngles, if_pos hn]
    exact coordinateMatchingAngle_matches hz hw n
  · simp only [rotateCoordinates_apply, finiteMatchingAngles, if_neg hn,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

theorem finiteMatchingRotation_mem_orbit (s : Finset ℤ) (z w : RotationL2) :
    rotateCoordinates (finiteMatchingAngles s z w) z ∈ finiteRotationOrbit z :=
  ⟨finiteMatchingAngles s z w, finiteMatchingAngles_finite s z w, rfl⟩

/-- Exact finite-coordinate correction in the actual lp space. -/
theorem finiteMatchingRotation_eq_finite_correction {I : ℤ → ℝ} {z w : RotationL2}
    (hz : actionFiber I z) (hw : actionFiber I w) (s : Finset ℤ) :
    rotateCoordinates (finiteMatchingAngles s z w) z =
      z + ∑ n ∈ s, lp.single 2 n ((w - z) n) := by
  apply lp.ext
  funext n
  rw [finiteMatchingRotation_apply hz hw s n]
  simp only [lp.coeFn_add, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply,
    Finset.sum_pi_single, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply]
  split_ifs <;> abel

/-- The exact pointwise source estimate, including zero actions. -/
theorem actionFiber_sq_distance_le {I : ℤ → ℝ} {z w : RotationL2}
    (hz : actionFiber I z) (hw : actionFiber I w) (n : ℤ) :
    ‖z n - w n‖ ^ 2 ≤ 4 * I n := by
  have hnorm := actionFiber_norm_eq hz hw n
  calc
    ‖z n - w n‖ ^ 2 ≤ (‖z n‖ + ‖w n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    _ = 4 * I n := by rw [hnorm, ← hz n]; ring

/-- Finiteness of the real tail is earned before any real tsum comparison. -/
theorem action_tail_summable {I : ℤ → ℝ} {z : RotationL2}
    (hI : Summable I) (hz : actionFiber I z) (s : Finset ℤ) :
    Summable (fun n : ℤ => if n ∈ s then 0 else I n) := by
  have hnonneg (n : ℤ) : 0 ≤ I n := by rw [← hz n]; positivity
  apply Summable.of_nonneg_of_le _ _ hI
  · intro n
    by_cases hn : n ∈ s
    · simp only [if_pos hn, le_refl]
    · simpa only [if_neg hn] using hnonneg n
  · intro n
    by_cases hn : n ∈ s
    · simpa only [if_pos hn] using hnonneg n
    · simp only [if_neg hn, le_refl]

/-- The literal squared strong-norm tail bound from the source: four times the
summable actions outside the finite set. All sums are proved finite first. -/
theorem finiteMatchingRotation_sq_tail_le {I : ℤ → ℝ} {z w : RotationL2}
    (hI : Summable I) (hz : actionFiber I z) (hw : actionFiber I w) (s : Finset ℤ) :
    ‖rotateCoordinates (finiteMatchingAngles s z w) z - w‖ ^ 2 ≤
      4 * ∑' n : ℤ, if n ∈ s then 0 else I n := by
  let v := rotateCoordinates (finiteMatchingAngles s z w) z
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsquared : Summable (fun n : ℤ => ‖(v - w) n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp (v - w)).summable hp
  have htail := action_tail_summable hI hz s
  have hbound (n : ℤ) : ‖(v - w) n‖ ^ 2 ≤ 4 * (if n ∈ s then 0 else I n) := by
    change ‖v n - w n‖ ^ 2 ≤ _
    dsimp only [v]
    rw [finiteMatchingRotation_apply hz hw s n]
    by_cases hn : n ∈ s
    · simp only [if_pos hn, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact le_rfl
    · simp only [if_neg hn]
      exact actionFiber_sq_distance_le hz hw n
  have hnorm : ‖v - w‖ ^ 2 = ∑' n : ℤ, ‖(v - w) n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp (v - w)
  change ‖v - w‖ ^ 2 ≤ _
  rw [hnorm]
  exact (hsquared.tsum_le_tsum hbound (htail.mul_left 4)).trans_eq (tsum_mul_left)

/-- Strong lp2 convergence along all finite subsets, ordered by inclusion.
This net exhausts every integer coordinate and is stronger than choosing one
particular sequence of finite coordinate cutoffs. -/
theorem finiteMatchingRotation_tendsto {I : ℤ → ℝ} {z w : RotationL2}
    (hz : actionFiber I z) (hw : actionFiber I w) :
    Tendsto (fun s : Finset ℤ => rotateCoordinates (finiteMatchingAngles s z w) z)
      atTop (𝓝 w) := by
  have h := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (w - z)
  have hsum : Tendsto (fun s : Finset ℤ => z + ∑ n ∈ s, lp.single 2 n ((w - z) n))
      atTop (𝓝 (z + (w - z))) := tendsto_const_nhds.add h
  have heq : z + (w - z) = w := by abel
  rw [heq] at hsum
  exact hsum.congr' (Eventually.of_forall fun s =>
    (finiteMatchingRotation_eq_finite_correction hz hw s).symm)

/-- Whole F0-016: finite phase rotations are dense on every summable action
torus, in the actual strong complex lp2 topology, with zero actions retained. -/
theorem finite_rotations_dense {I : ℤ → ℝ} (hI : Summable I) {z w : RotationL2}
    (hz : actionFiber I z) (hw : actionFiber I w) :
    w ∈ closure (finiteRotationOrbit z) := by
  exact mem_closure_of_tendsto (finiteMatchingRotation_tendsto hz hw)
    (Eventually.of_forall fun s => finiteMatchingRotation_mem_orbit s z w)

end LiebLiniger.FixedPeriod.FiniteRotations
