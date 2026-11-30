import NlsGge.InfiniteVolume.Fields.LogGaussianSupportCompact
import NlsGge.InfiniteVolume.Fields.Weighted
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Deterministic compact Sobolev inclusion for proof:ST-01. The precision,
physical circle and every Fourier coefficient are unchanged. No physical law
or unfinished canonical estimate occurs as a premise. -/
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped NNReal ENNReal
namespace NlsGge.Thermodynamic.ST01Compact
open NlsGge.InfiniteVolume NlsGge.Pilot

theorem weight_eq_factor (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (t s r : ℝ) :
    (sobolevWeight S hS s).toFun r =
      (1 + r ^ 2) ^ (-(s - t)) * (sobolevWeight S hS t).toFun r := by
  dsimp only [sobolevWeight]
  have he : (1 + r ^ 2) ^ (-s) =
      (1 + r ^ 2) ^ (-(s - t)) * (1 + r ^ 2) ^ (-t) := by
    rw [← Real.rpow_add (by positivity : 0 < 1 + r ^ 2)]
    congr 1
    ring
  rw [he]
  ring

theorem weight_le (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) {t s : ℝ}
    (hts : t ≤ s) (r : ℝ) :
    (sobolevWeight S hS s).toFun r ≤ (sobolevWeight S hS t).toFun r := by
  apply mul_le_mul_of_nonneg_left _ (hS r).le
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith only [sq_nonneg r])
    (neg_le_neg hts)

theorem weight_tail_le (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) {t s R r : ℝ}
    (hts : t ≤ s) (hR : 0 ≤ R) (hr : R ≤ |r|) :
    (sobolevWeight S hS s).toFun r ≤
      (1 + R ^ 2) ^ (-(s - t)) * (sobolevWeight S hS t).toFun r := by
  rw [weight_eq_factor S hS t s r]
  apply mul_le_mul_of_nonneg_right _ ((sobolevWeight S hS t).pos r).le
  apply Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + R ^ 2) _
    (neg_nonpos.mpr (sub_nonneg.mpr hts))
  have hh := mul_self_le_mul_self hR hr
  simpa only [sq_abs, ← pow_two] using add_le_add_right hh 1

/-- The coefficient identity from the stronger exponent t to s is compact.
The proof approximates it by finite Fourier truncations in operator norm. -/
theorem weightedCircle_compact_inclusion (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
    {T : ℝ} (hT : 0 < T) {t s : ℝ} (hts : t < s) :
    ∃ A : WeightedCircle (sobolevWeight S hS t) T →L[ℂ]
        WeightedCircle (sobolevWeight S hS s) T,
      (∀ c n, (A c : ℤ → ℂ) n = (c : ℤ → ℂ) n) ∧ IsCompactOperator A := by
  let w : ℤ → ℝ := fun n => (sobolevWeight S hS t).toFun (freq T n)
  let v : ℤ → ℝ := fun n => (sobolevWeight S hS s).toFun (freq T n)
  have hcmp (n : ℤ) : v n ≤ 1 * w n := by
    simpa only [one_mul] using weight_le S hS hts.le (freq T n)
  let F : ℕ → Finset ℤ := fun N => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let R : ℕ → ℝ := fun N => (2 * Real.pi / T) * (N : ℝ)
  let δ : ℕ → ℝ := fun N => Real.sqrt ((1 + R N ^ 2) ^ (-(s - t)))
  have ha : 0 < 2 * Real.pi / T := div_pos (mul_pos (by norm_num) Real.pi_pos) hT
  have hR (N : ℕ) : 0 ≤ R N := mul_nonneg ha.le (Nat.cast_nonneg N)
  have hlimR : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have hbase : Tendsto (fun N => 1 + R N ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hlimR)
  have hlimδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hts)).comp hbase)
  have htail (N : ℕ) (n : ℤ) (hn : n ∉ F N) : v n ≤ δ N ^ 2 * w n := by
    have hnabs : (N : ℤ) < |n| := by
      apply lt_of_not_ge
      intro h
      exact hn (Finset.mem_Icc.mpr (abs_le.mp h))
    have hnreal : (N : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hnabs.le
    have hfreq : |freq T n| = (2 * Real.pi / T) * |(n : ℝ)| := by
      have he : freq T n = (2 * Real.pi / T) * (n : ℝ) := by dsimp only [freq]; ring
      rw [he, abs_mul, abs_of_pos ha]
    have hr : R N ≤ |freq T n| := by
      rw [hfreq]
      exact mul_le_mul_of_nonneg_left hnreal ha.le
    dsimp only [δ]
    rw [Real.sq_sqrt (Real.rpow_nonneg (by positivity : 0 ≤ 1 + R N ^ 2) _)]
    exact weight_tail_le S hS hts.le (hR N) hr
  exact ⟨weightedComparisonContinuous w v 1 (by norm_num) hcmp,
    fun _ _ => rfl, WeightedCompact.comparison_isCompact w v 1 (by norm_num) hcmp F δ
      (fun _ => Real.sqrt_nonneg _) hlimδ htail⟩

/-- The stronger closed ball has compact closure in the target Hilbert space. -/
theorem weightedCircle_ball_compact_closure (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
    {T : ℝ} (hT : 0 < T) {t s : ℝ} (hts : t < s) :
    ∃ A : WeightedCircle (sobolevWeight S hS t) T →L[ℂ]
        WeightedCircle (sobolevWeight S hS s) T,
      (∀ c n, (A c : ℤ → ℂ) n = (c : ℤ → ℂ) n) ∧
      ∀ R : ℝ, IsCompact (closure (A '' Metric.closedBall 0 R)) := by
  obtain ⟨A, hA, hc⟩ := weightedCircle_compact_inclusion S hS hT hts
  exact ⟨A, hA, fun R => hc.isCompact_closure_image_closedBall R⟩
/-- A stronger squared-norm sublevel, expressed directly on the target
coefficients, lies in a compact set. Finiteness of the nonnegative extended
sum is established before constructing its stronger Hilbert representative. -/
theorem compact_contains_stronger_normSq_sublevel (S : ℝ → ℝ)
    (hS : ∀ r, 0 < S r) {T : ℝ} (hT : 0 < T) {t s : ℝ}
    (hts : t < s) (R : ℝ≥0) :
    ∃ K : Set (WeightedCircle (sobolevWeight S hS s) T), IsCompact K ∧
      ∀ y : WeightedCircle (sobolevWeight S hS s) T,
        coeffNormSq (sobolevWeight S hS t) T (y : ℤ → ℂ) ≤ R → y ∈ K := by
  obtain ⟨A, hA, hc⟩ := weightedCircle_compact_inclusion S hS hT hts
  refine ⟨closure (A '' Metric.closedBall 0 (Real.sqrt R)),
    hc.isCompact_closure_image_closedBall _, fun y hy => ?_⟩
  have hfin : coeffNormSq (sobolevWeight S hS t) T (y : ℤ → ℂ) < ⊤ :=
    hy.trans_lt ENNReal.coe_lt_top
  let x : WeightedCircle (sobolevWeight S hS t) T :=
    ⟨(y : ℤ → ℂ), (weightedCoordinates_mem_l2_iff _
      (fun n => (sobolevWeight S hS t).nonneg _) _).mpr
      (summable_of_coeffNormSq_lt_top _ _ _ hfin)⟩
  have hxnorm : ‖x‖ ^ 2 ≤ (R : ℝ) := by
    have hh : ENNReal.ofReal (‖x‖ ^ 2) ≤ ENNReal.ofReal (R : ℝ) := by
      rw [← coeffNormSq_eq]
      exact hy.trans_eq ENNReal.ofReal_coe_nnreal.symm
    exact (ENNReal.ofReal_le_ofReal_iff R.property).mp hh
  have hxball : x ∈ Metric.closedBall 0 (Real.sqrt R) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Real.le_sqrt (norm_nonneg _) R.property).mpr hxnorm
  have heq : A x = y := by
    apply Subtype.ext
    funext n
    exact hA x n
  exact subset_closure ⟨x, hxball, heq⟩

end NlsGge.Thermodynamic.ST01Compact
