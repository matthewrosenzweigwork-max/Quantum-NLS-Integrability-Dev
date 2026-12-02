import LiebLiniger.FixedPeriod.Quantum.IntrinsicPositiveHusimi
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Genuine positive nuclear trace pairing, preceding partial-trace/Husimi
marginals. Absolute column summability is earned first. The original positive
operator is reconstructed by an operator-norm absolutely convergent rank-one
series. Strong uniformly bounded observable convergence is sufficient for
trace-pair convergence; no operator-norm finite-rank-density claim is used.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators ENNReal InnerProductSpace Topology
namespace LiebLiniger.FixedPeriod.Quantum
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual square-root column series. Identities below require and earn
absolute summability from genuine finite positive trace before using this sum. -/
def positiveOperatorTracePair (b : HilbertBasis ι ℂ H)
    (rho A : H →L[ℂ] H) : ℂ :=
  ∑' a : ι, inner ℂ (CFC.sqrt rho (b a)) (A (CFC.sqrt rho (b a)))

/-- The bound used for absolute convergence and strong dominated convergence. -/
theorem positiveOperatorTracePair_column_bound
    (rho A : H →L[ℂ] H) (v : H) :
    ‖inner ℂ (CFC.sqrt rho v) (A (CFC.sqrt rho v))‖ ≤
      ‖A‖ * ‖CFC.sqrt rho v‖ ^ 2 := by
  calc
    _ ≤ ‖CFC.sqrt rho v‖ * ‖A (CFC.sqrt rho v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖CFC.sqrt rho v‖ * (‖A‖ * ‖CFC.sqrt rho v‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

/-- Genuine absolute summability, before any complex trace sum identity. -/
theorem positiveOperatorTracePair_summable_norm
    (b : HilbertBasis ι ℂ H) (rho A : H →L[ℂ] H)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt rho)) :
    Summable (fun a : ι =>
      ‖inner ℂ (CFC.sqrt rho (b a)) (A (CFC.sqrt rho (b a)))‖) := by
  have hsq := NlsGge.Pilot.summable_basis_of_isComplexHilbertSchmidt b hfinite
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun a => positiveOperatorTracePair_column_bound rho A (b a)) (hsq.mul_left ‖A‖)

/-- True nuclear reconstruction in operator norm. Its summable rank-one norms
are exactly the square-root HS column energies, including zero/infinite rank. -/
theorem positiveOperator_hasSum_rankOne_sqrt
    (b : HilbertBasis ι ℂ H) (rho : H →L[ℂ] H) (hrho : rho.IsPositive)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt rho)) :
    HasSum (fun a : ι => InnerProductSpace.rankOne ℂ
      (CFC.sqrt rho (b a)) (CFC.sqrt rho (b a))) rho := by
  let S : H →L[ℂ] H := CFC.sqrt rho
  have hS : S.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg rho)
  have hsquare : S * S = rho :=
    CFC.sqrt_mul_sqrt_self rho (ContinuousLinearMap.nonneg_iff_isPositive.mpr hrho)
  have hsq := NlsGge.Pilot.summable_basis_of_isComplexHilbertSchmidt b hfinite
  have hnorm : Summable (fun a : ι =>
      ‖InnerProductSpace.rankOne ℂ (S (b a)) (S (b a))‖) := by
    simpa only [InnerProductSpace.norm_rankOne, pow_two] using hsq
  have hs := hnorm.of_norm.hasSum
  have heq : (∑' a : ι, InnerProductSpace.rankOne ℂ (S (b a)) (S (b a))) = rho := by
    ext x
    have happ := hs.mapL (ContinuousLinearMap.apply ℂ H x)
    have hrepr := (b.hasSum_repr (S x)).mapL S
    have hsx : S (S x) = rho x :=
      congrArg (fun T : H →L[ℂ] H => T x) hsquare
    rw [hsx] at hrepr
    have hrepr' : HasSum (fun a : ι => InnerProductSpace.rankOne ℂ
        (S (b a)) (S (b a)) x) (rho x) := by
      convert hrepr using 1
      · funext a
        simp only [InnerProductSpace.rankOne_apply, map_smul, b.repr_apply_apply,
          hS.inner_left_eq_inner_right]
    exact happ.unique hrepr'
  change HasSum (fun a : ι => InnerProductSpace.rankOne ℂ
    (S (b a)) (S (b a))) rho
  exact (congrArg (fun t : H →L[ℂ] H => HasSum
    (fun a : ι => InnerProductSpace.rankOne ℂ (S (b a)) (S (b a))) t) heq).mp hs

/-- The pairing is bounded by the genuine positive nuclear column mass. -/
theorem positiveOperatorTracePair_norm_le
    (b : HilbertBasis ι ℂ H) (rho A : H →L[ℂ] H)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt rho)) :
    ‖positiveOperatorTracePair b rho A‖ ≤
      ‖A‖ * (∑' a : ι, ‖CFC.sqrt rho (b a)‖ ^ 2) := by
  have habs := positiveOperatorTracePair_summable_norm b rho A hfinite
  have hsq := NlsGge.Pilot.summable_basis_of_isComplexHilbertSchmidt b hfinite
  calc
    _ ≤ ∑' a : ι, ‖inner ℂ (CFC.sqrt rho (b a)) (A (CFC.sqrt rho (b a)))‖ :=
      norm_tsum_le_tsum_norm habs
    _ ≤ ∑' a : ι, ‖A‖ * ‖CFC.sqrt rho (b a)‖ ^ 2 :=
      habs.tsum_le_tsum (fun a => positiveOperatorTracePair_column_bound rho A (b a))
        (hsq.mul_left ‖A‖)
    _ = _ := tsum_mul_left

/-- All positive rank-one tests are the original operator quadratic form;
this identity does not assume a marginal or any Husimi integral. -/
theorem positiveOperatorTracePair_rankOne
    (b : HilbertBasis ι ℂ H) (rho : H →L[ℂ] H) (hrho : rho.IsPositive)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt rho)) (x y : H) :
    positiveOperatorTracePair b rho (InnerProductSpace.rankOne ℂ x y) =
      inner ℂ y (rho x) := by
  have habs := positiveOperatorTracePair_summable_norm b rho
    (InnerProductSpace.rankOne ℂ x y) hfinite
  let S : H →L[ℂ] H := CFC.sqrt rho
  have hS : S.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg rho)
  have hsquare : S * S = rho :=
    CFC.sqrt_mul_sqrt_self rho (ContinuousLinearMap.nonneg_iff_isPositive.mpr hrho)
  unfold positiveOperatorTracePair
  calc
    _ = ∑' a : ι, inner ℂ (S y) (b a) * inner ℂ (b a) (S x) := by
      apply tsum_congr
      intro a
      rw [InnerProductSpace.inner_right_rankOne_apply,
        hS.inner_left_eq_inner_right, ← hS.inner_left_eq_inner_right y]
      exact mul_comm _ _
    _ = inner ℂ (S y) (S x) := b.tsum_inner_mul_inner _ _
    _ = inner ℂ y (rho x) := by
      rw [hS.inner_left_eq_inner_right]
      exact congrArg (fun v : H => inner ℂ y v)
        (congrArg (fun T : H →L[ℂ] H => T x) hsquare)

/-- The identity observable recovers the original extended positive diagonal,
after actual summability. Thus this trace pair has the correct trace mass. -/
theorem positiveOperatorTracePair_id_trace
    (b : HilbertBasis ι ℂ H) (rho : H →L[ℂ] H) (hrho : rho.IsPositive)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt rho)) :
    ENNReal.ofReal (positiveOperatorTracePair b rho (ContinuousLinearMap.id ℂ H)).re =
      ∑' a : ι, ENNReal.ofReal (inner ℂ (b a) (rho (b a))).re := by
  have hs := positiveOperatorTracePair_summable_norm b rho
    (ContinuousLinearMap.id ℂ H) hfinite
  have hsq := NlsGge.Pilot.summable_basis_of_isComplexHilbertSchmidt b hfinite
  unfold positiveOperatorTracePair
  rw [Complex.re_tsum hs.of_norm]
  simp only [ContinuousLinearMap.id_apply]
  have hpositive (a : ι) : (inner ℂ (b a) (rho (b a))).re =
      ‖CFC.sqrt rho (b a)‖ ^ 2 :=
    positiveOperator_sqrt_norm_sq rho hrho (b a)
  have hsum : (∑' a : ι, (inner ℂ (CFC.sqrt rho (b a))
      (CFC.sqrt rho (b a))).re) = ∑' a : ι, ‖CFC.sqrt rho (b a)‖ ^ 2 := by
    apply tsum_congr
    intro a
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (CFC.sqrt rho (b a))).symm
  rw [hsum, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsq]
  apply tsum_congr
  intro a
  rw [hpositive a]

/-- Strong operator convergence with an eventual uniform norm bound gives
trace-pair convergence by the actual absolutely summable nuclear columns.
In particular the future finite-basis-compression argument needs strong
convergence only; finite-rank operator-norm density is never asserted. -/
theorem positiveOperatorTracePair_tendsto_of_strong_bounded
    {α : Type*} {l : Filter α} (b : HilbertBasis ι ℂ H)
    (rho : H →L[ℂ] H)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt rho))
    (A : α → H →L[ℂ] H) (B : H →L[ℂ] H) (C : ℝ)
    (hstrong : ∀ v : H, Tendsto (fun n => A n v) l (𝓝 (B v)))
    (hbound : ∀ᶠ n in l, ‖A n‖ ≤ C) :
    Tendsto (fun n => positiveOperatorTracePair b rho (A n)) l
      (𝓝 (positiveOperatorTracePair b rho B)) := by
  have hsq := NlsGge.Pilot.summable_basis_of_isComplexHilbertSchmidt b hfinite
  apply tendsto_tsum_of_dominated_convergence (hsq.mul_left C)
  · intro a
    exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp
      (hstrong (CFC.sqrt rho (b a)))
  · filter_upwards [hbound] with n hn a
    exact (positiveOperatorTracePair_column_bound rho (A n) (b a)).trans
      (mul_le_mul_of_nonneg_right hn (sq_nonneg _))

end LiebLiniger.FixedPeriod.Quantum

end
