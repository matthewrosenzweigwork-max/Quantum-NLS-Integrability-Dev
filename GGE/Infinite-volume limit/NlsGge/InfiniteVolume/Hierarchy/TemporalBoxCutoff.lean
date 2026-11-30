import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Scalar time cutoff and its product estimates for HI-10

The cutoff equals one on the closed inner box and has compact support
strictly inside the enlarged box. Its constants depend only on the time
space, T and the finite derivative order, never on the Hilbert target.
-/
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff BigOperators

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport

/-- The cutoff demanded by the source, with a margin on both boxes. -/
theorem exists_time_box_cutoff (ι : Type) [Fintype ι] (T : ℝ) (hT : 1 ≤ T) :
    ∃ η : (ι → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ t, 0 ≤ η t ∧ η t ≤ 1) ∧
      (∀ t ∈ Icc (fun _ => -T) (fun _ => T), η t = 1) ∧
      (∀ t ∈ tsupport η, ∀ j, -T - 1 < t j ∧ t j < T + 1) := by
  let b : ContDiffBump (0 : ι → ℝ) :=
    ⟨T + 1 / 4, T + 1 / 2, by linarith, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun t => ⟨b.nonneg, b.le_one⟩, ?_, ?_⟩
  · intro t ht
    apply b.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff]
    apply (pi_norm_le_iff_of_nonneg (by dsimp [b]; linarith)).mpr
    intro j
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have := ht.1 j; dsimp [b]; linarith,
      by have := ht.2 j; dsimp [b]; linarith⟩
  · intro t ht j
    rw [b.tsupport_eq, mem_closedBall_zero_iff] at ht
    have hj : ‖t j‖ ≤ T + 1 / 2 := (norm_le_pi_norm t j).trans ht
    rw [Real.norm_eq_abs, abs_le] at hj
    constructor <;> linarith [hj.1, hj.2]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The cutoff product is genuinely smooth and compactly supported. -/
theorem smooth_compact_cutoff_product {η : E → ℝ} {f : E → H}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t => η t • f t) ∧ HasCompactSupport (fun t => η t • f t) :=
  ⟨hη.smul hf, hηc.smul_right⟩

/-- A fixed smooth compact scalar cutoff has a uniform squared product-rule
estimate in every target normed space, simultaneously through order s. -/
theorem cutoff_product_derivatives_bound {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
      (f : E → H), ContDiff ℝ ∞ f →
      ∀ r ≤ s, ∀ t,
        ‖iteratedFDeriv ℝ r (fun y => η y • f y) t‖ ^ 2 ≤
          C * ∑ q ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ q f t‖ ^ 2 := by
  obtain ⟨A, hA, hbound⟩ := hηc.exists_bound_iteratedFDeriv hη s
  let B : ℝ := (s + 1) * (2 : ℝ) ^ s * (A + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B ^ 2 * (s + 1), by positivity, fun H _ _ f hf r hrs t => ?_⟩
  let Q : ℝ := ∑ q ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ q f t‖
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun q _ => norm_nonneg _)
  have hterm (i : ℕ) (hi : i ∈ Finset.range (r + 1)) :
      (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i η t‖ *
        ‖iteratedFDeriv ℝ (r - i) f t‖ ≤ (2 : ℝ) ^ s * (A + 1) * Q := by
    have his : i ≤ s := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hrs
    have hchoose : (r.choose i : ℝ) ≤ (2 : ℝ) ^ s := by
      exact_mod_cast (Nat.choose_le_two_pow r i).trans (Nat.pow_le_pow_right (by omega) hrs)
    have hjet : ‖iteratedFDeriv ℝ (r - i) f t‖ ≤ Q :=
      Finset.single_le_sum (f := fun q => ‖iteratedFDeriv ℝ q f t‖) (fun q _ => norm_nonneg _)
        (show r - i ∈ Finset.range (s + 1) from Finset.mem_range.mpr (by omega))
    exact mul_le_mul (mul_le_mul hchoose ((hbound i his t).trans (by linarith))
      (norm_nonneg _) (by positivity)) hjet (norm_nonneg _) (by positivity)
  have hnorm : ‖iteratedFDeriv ℝ r (fun y => η y • f y) t‖ ≤ B * Q := by
    apply (norm_iteratedFDeriv_smul_le hη hf t (by simp)).trans
    calc
      _ ≤ ∑ _i ∈ Finset.range (r + 1), (2 : ℝ) ^ s * (A + 1) * Q :=
        Finset.sum_le_sum hterm
      _ = (r + 1) * ((2 : ℝ) ^ s * (A + 1) * Q) := by simp
      _ ≤ (s + 1) * ((2 : ℝ) ^ s * (A + 1) * Q) := by gcongr
      _ = B * Q := by dsimp [B]; ring
  calc
    _ ≤ (B * Q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = B ^ 2 * Q ^ 2 := mul_pow _ _ _
    _ ≤ B ^ 2 * ((s + 1) * ∑ q ∈ Finset.range (s + 1),
        ‖iteratedFDeriv ℝ q f t‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
      simpa only [Finset.card_range, Nat.cast_add, Nat.cast_one, Q] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.range (s + 1))
          (f := fun q => ‖iteratedFDeriv ℝ q f t‖))
    _ = _ := by ring

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
