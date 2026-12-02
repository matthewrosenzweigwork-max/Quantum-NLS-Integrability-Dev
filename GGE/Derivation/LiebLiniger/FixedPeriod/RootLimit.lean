import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Rat
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Read-only reconstruction candidate. NOT COMPILED. No campaign status upgrade.
   Pinned source inspected: Lean 4.34.1, mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
   This file supplies generic source-literal analysis obligations, not the concrete
   Bethe-root compactness or variational identification theorem. -/

open Set Filter MeasureTheory
open scoped Topology

namespace LiebLiniger.FixedPeriod.RootLimitCandidate

/-- S3-010, using precisely monotonicity on the actual open quantile interval. -/
theorem monotone_discontinuities_countable {f : ℝ → ℝ}
    (hf : MonotoneOn f (Ioo 0 1)) :
    Set.Countable {t | t ∈ Ioo (0 : ℝ) 1 ∧ ¬ ContinuousAt f t} := by
  apply hf.countable_not_continuousWithinAt.mono
  rintro t ⟨ht, hcont⟩
  exact ⟨ht, fun hc => hcont
    ((continuousWithinAt_iff_continuousAt (isOpen_Ioo.mem_nhds ht)).mp hc)⟩

/-- The a.e. conclusion that S3-011 consumes from S3-009/S3-010.
    The only missing mathematical input here is convergence at continuity points. -/
theorem ae_tendsto_of_tendsto_at_continuity_points
    {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f (Ioo 0 1))
    (hconv : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt f t →
      Tendsto (fun n => u n t) atTop (𝓝 (f t))) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun n => u n t) atTop (𝓝 (f t)) := by
  have hnull := (monotone_discontinuities_countable hf).ae_notMem
    (volume.restrict (Ioo (0 : ℝ) 1))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hnull] with t ht hgood
  apply hconv t ht
  by_contra hbad
  exact hgood ⟨ht, hbad⟩

/-- S3-022, preserving the exact regularized diagonal expression. -/
theorem epsilon_log_diagonal_tendsto_zero :
    Tendsto (fun ε : ℝ => -ε * (Real.log ε - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : Continuous (fun ε : ℝ => -(ε * Real.log ε) + ε) :=
    Real.continuous_mul_log.neg.add continuous_id
  have hfull : Tendsto (fun ε : ℝ => -(ε * Real.log ε) + ε)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul, neg_zero, zero_add] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have h : Tendsto (fun ε : ℝ => -(ε * Real.log ε) + ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hfull.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  convert h using 1
  funext ε
  ring

/-- Source-literal S3-008 energy estimate, avoiding totalized divergent integrals. -/
theorem monotone_point_sq_mul_min_le_integral {f : ℝ → ℝ} {t : ℝ}
    (hf : MonotoneOn f (Ioo 0 1))
    (hfi : IntegrableOn (fun x => f x ^ 2) (Ioo 0 1) volume)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    min t (1 - t) * f t ^ 2 ≤ ∫ x in Ioo (0 : ℝ) 1, f x ^ 2 := by
  by_cases hpos : 0 ≤ f t
  · have hsub : Ioo t 1 ⊆ Ioo (0 : ℝ) 1 :=
      fun x hx => ⟨ht.1.trans hx.1, hx.2⟩
    have hpoint : ∀ x ∈ Ioo t 1, f t ^ 2 ≤ f x ^ 2 := by
      intro x hx
      have htx := hf ht (hsub hx) hx.1.le
      exact (sq_le_sq₀ hpos (hpos.trans htx)).mpr htx
    have hcomp := setIntegral_mono_of_nonneg
      (fun _ _ => sq_nonneg (f t)) hpoint (hfi.mono_set hsub)
    have htail := setIntegral_mono_set hfi
      (Filter.Eventually.of_forall (fun x => sq_nonneg (f x)))
      (Filter.Eventually.of_forall hsub)
    calc
      min t (1 - t) * f t ^ 2 ≤ (1 - t) * f t ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = ∫ x in Ioo t 1, f t ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.2.le]
      _ ≤ ∫ x in Ioo t 1, f x ^ 2 := hcomp
      _ ≤ ∫ x in Ioo (0 : ℝ) 1, f x ^ 2 := htail
  · have hneg : f t < 0 := lt_of_not_ge hpos
    have hsub : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) 1 :=
      fun x hx => ⟨hx.1, hx.2.trans ht.2⟩
    have hpoint : ∀ x ∈ Ioo (0 : ℝ) t, f t ^ 2 ≤ f x ^ 2 := by
      intro x hx
      have hxt := hf (hsub hx) ht hx.2.le
      have hle : -f t ≤ -f x := neg_le_neg hxt
      simpa only [neg_sq] using
        (sq_le_sq₀ (neg_nonneg.mpr hneg.le)
          (neg_nonneg.mpr (hxt.trans hneg.le))).mpr hle
    have hcomp := setIntegral_mono_of_nonneg
      (fun _ _ => sq_nonneg (f t)) hpoint (hfi.mono_set hsub)
    have htail := setIntegral_mono_set hfi
      (Filter.Eventually.of_forall (fun x => sq_nonneg (f x)))
      (Filter.Eventually.of_forall hsub)
    calc
      min t (1 - t) * f t ^ 2 ≤ t * f t ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ = ∫ x in Ioo (0 : ℝ) t, f t ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.1.le, sub_zero]
      _ ≤ ∫ x in Ioo (0 : ℝ) t, f x ^ 2 := hcomp
      _ ≤ ∫ x in Ioo (0 : ℝ) 1, f x ^ 2 := htail

/-- Full S3-008 point bound. MemLp is essential: lpNorm is totalized to zero
    outside Lp, so an lpNorm upper bound alone is not a valid source contract. -/
theorem monotone_L2_point_bound {f : ℝ → ℝ} {B t : ℝ}
    (hf : MonotoneOn f (Ioo 0 1))
    (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hB : lpNorm f 2 (volume.restrict (Ioo (0 : ℝ) 1)) ≤ B)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    |f t| ≤ B / Real.sqrt (min t (1 - t)) := by
  have hB0 : 0 ≤ B := lpNorm_nonneg.trans hB
  have hd : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
  have hnorm : lpNorm f 2 (volume.restrict (Ioo (0 : ℝ) 1)) =
      Real.sqrt (∫ x in Ioo (0 : ℝ) 1, f x ^ 2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hf2.aestronglyMeasurable, Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have henergy : (∫ x in Ioo (0 : ℝ) 1, f x ^ 2) ≤ B ^ 2 := by
    have hs : Real.sqrt (∫ x in Ioo (0 : ℝ) 1, f x ^ 2) ≤ B := by
      rwa [← hnorm]
    exact (Real.sqrt_le_iff.mp hs).2
  have hmain := (monotone_point_sq_mul_min_le_integral hf hf2.integrable_sq ht).trans henergy
  apply (le_div_iff₀ (Real.sqrt_pos.2 hd)).mpr
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hB0).mp
  calc
    (|f t| * Real.sqrt (min t (1 - t))) ^ 2 = min t (1 - t) * f t ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt hd.le, mul_comm]
    _ ≤ B ^ 2 := hmain

/-- The rational-coordinate extraction part of S3-009, as one countable
    compact product. This yields a strictly increasing subsequence directly. -/
theorem rational_coordinate_subsequence
    {u : ℕ → ℝ → ℝ}
    (bound : {r : ℚ // (r : ℝ) ∈ Ioo (0 : ℝ) 1} → ℝ)
    (hbound : ∀ n r, |u n (r.1 : ℝ)| ≤ bound r) :
    ∃ (φ : ℕ → ℕ) (a : {r : ℚ // (r : ℝ) ∈ Ioo (0 : ℝ) 1} → ℝ),
      StrictMono φ ∧ ∀ r,
        Tendsto (fun n => u (φ n) (r.1 : ℝ)) atTop (𝓝 (a r)) := by
  let R := {r : ℚ // (r : ℝ) ∈ Ioo (0 : ℝ) 1}
  let K : Set (R → ℝ) := Set.pi Set.univ (fun r => Icc (-bound r) (bound r))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hmem : ∀ n, (fun r : R => u n (r.1 : ℝ)) ∈ K := by
    intro n r _
    exact abs_le.mp (hbound n r)
  obtain ⟨a, _, φ, hφ, ha⟩ := hK.tendsto_subseq hmem
  exact ⟨φ, a, hφ, fun r => (continuous_apply r).tendsto a |>.comp ha⟩


/-- Construct the finite monotone function from the rational coordinate limits,
    and prove the source's continuity-point sandwich. All order assertions are
    restricted to the genuine quantile interval. -/
theorem monotone_limit_of_rational_limits
    {u : ℕ → ℝ → ℝ}
    (hu : ∀ n, MonotoneOn (u n) (Ioo (0 : ℝ) 1))
    (a : {r : ℚ // (r : ℝ) ∈ Ioo (0 : ℝ) 1} → ℝ)
    (ha : ∀ r, Tendsto (fun n => u n (r.1 : ℝ)) atTop (𝓝 (a r))) :
    ∃ f : ℝ → ℝ, MonotoneOn f (Ioo (0 : ℝ) 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt f t →
        Tendsto (fun n => u n t) atTop (𝓝 (f t)) := by
  let R := {r : ℚ // (r : ℝ) ∈ Ioo (0 : ℝ) 1}
  have hamono (r s : R) (hrs : (r.1 : ℝ) ≤ (s.1 : ℝ)) : a r ≤ a s := by
    exact le_of_tendsto_of_tendsto (ha r) (ha s)
      (Filter.Eventually.of_forall (fun n => hu n r.2 s.2 hrs))
  let S : ℝ → Set ℝ := fun t => a '' {r : R | (r.1 : ℝ) < t}
  have hSne (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : (S t).Nonempty := by
    obtain ⟨r, hr0, hrt⟩ := exists_rat_btwn ht.1
    let r' : R := ⟨r, hr0, hrt.trans ht.2⟩
    exact ⟨a r', ⟨r', hrt, rfl⟩⟩
  have hSbdd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : BddAbove (S t) := by
    obtain ⟨s, hts, hs1⟩ := exists_rat_btwn ht.2
    let s' : R := ⟨s, ht.1.trans hts, hs1⟩
    refine ⟨a s', ?_⟩
    rintro v ⟨r, hrt, rfl⟩
    exact hamono r s' (hrt.trans hts).le
  -- sSup is finite on the actual domain by hSne/hSbdd. No behavior outside
  -- the open interval is asserted or used.
  let f : ℝ → ℝ := fun t => sSup (S t)
  have hfmono : MonotoneOn f (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    change sSup (S x) ≤ sSup (S y)
    apply csSup_le_csSup (hSbdd y hy) (hSne x hx)
    rintro v ⟨r, hrx, rfl⟩
    exact ⟨r, hrx.trans_le hxy, rfl⟩
  have ha_le_f (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
      (r : R) (hrt : (r.1 : ℝ) < t) : a r ≤ f t := by
    exact le_csSup (hSbdd t ht) ⟨r, hrt, rfl⟩
  have hf_le_a (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
      (s : R) (hts : t ≤ (s.1 : ℝ)) : f t ≤ a s := by
    apply csSup_le (hSne t ht)
    rintro v ⟨r, hrt, rfl⟩
    exact hamono r s (hrt.le.trans hts)
  refine ⟨f, hfmono, ?_⟩
  intro t ht hcont
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    have hct : Tendsto f (𝓝[<] t) (𝓝 (f t)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hleft : ∀ᶠ y in 𝓝[<] t, c < f y ∧ 0 < y ∧ y < t := by
      filter_upwards [hct.eventually_const_lt hc,
        (eventually_gt_nhds ht.1).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hcy hy0 hyt
      exact ⟨hcy, hy0, hyt⟩
    obtain ⟨y, hcy, hy0, hyt⟩ := hleft.exists
    have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hyt.trans ht.2⟩
    obtain ⟨r, hyr, hrt⟩ := exists_rat_btwn hyt
    let r' : R := ⟨r, hy0.trans hyr, hrt.trans ht.2⟩
    have hcar : c < a r' := hcy.trans_le (hf_le_a y hy r' hyr.le)
    filter_upwards [(ha r').eventually_const_lt hcar] with n hn
    exact hn.trans_le (hu n r'.2 ht hrt.le)
  · intro d hd
    have hct : Tendsto f (𝓝[>] t) (𝓝 (f t)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hright : ∀ᶠ z in 𝓝[>] t, f z < d ∧ z < 1 ∧ t < z := by
      filter_upwards [hct.eventually_lt_const hd,
        (eventually_lt_nhds ht.2).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z hzd hz1 htz
      exact ⟨hzd, hz1, htz⟩
    obtain ⟨z, hzd, hz1, htz⟩ := hright.exists
    have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans htz, hz1⟩
    obtain ⟨s, hts, hsz⟩ := exists_rat_btwn htz
    let s' : R := ⟨s, ht.1.trans hts, hsz.trans hz1⟩
    have hasd : a s' < d := (ha_le_f z hz s' hsz).trans_lt hzd
    filter_upwards [(ha s').eventually_lt_const hasd] with n hn
    exact (hu n ht s'.2 hts.le).trans_lt hn

/-- S3-009 in full: an L2-bounded sequence of genuine monotone representatives
    admits a strictly increasing subsequence and a finite monotone limit, with
    convergence at every continuity point in the open quantile interval. -/
theorem monotone_rational_subsequence
    {u : ℕ → ℝ → ℝ} {B : ℝ}
    (hu : ∀ n, MonotoneOn (u n) (Ioo (0 : ℝ) 1))
    (hu2 : ∀ n, MemLp (u n) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hB : ∀ n, lpNorm (u n) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ≤ B) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℝ),
      StrictMono φ ∧ MonotoneOn f (Ioo (0 : ℝ) 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt f t →
        Tendsto (fun n => u (φ n) t) atTop (𝓝 (f t)) := by
  let R := {r : ℚ // (r : ℝ) ∈ Ioo (0 : ℝ) 1}
  let bound : R → ℝ := fun r => B / Real.sqrt (min (r.1 : ℝ) (1 - (r.1 : ℝ)))
  obtain ⟨φ, a, hφ, ha⟩ := rational_coordinate_subsequence (u := u) bound
    (fun n r => monotone_L2_point_bound (hu n) (hu2 n) (hB n) r.2)
  obtain ⟨f, hf, hconv⟩ := monotone_limit_of_rational_limits
    (u := fun n => u (φ n)) (fun n => hu (φ n)) a ha
  exact ⟨φ, f, hφ, hf, hconv⟩

/-- S3-009 with the S3-010 null-set conclusion already applied. -/
theorem monotone_L2_ae_subsequence
    {u : ℕ → ℝ → ℝ} {B : ℝ}
    (hu : ∀ n, MonotoneOn (u n) (Ioo (0 : ℝ) 1))
    (hu2 : ∀ n, MemLp (u n) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hB : ∀ n, lpNorm (u n) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ≤ B) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℝ),
      StrictMono φ ∧ MonotoneOn f (Ioo (0 : ℝ) 1) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        Tendsto (fun n => u (φ n) t) atTop (𝓝 (f t)) := by
  obtain ⟨φ, f, hφ, hf, hconv⟩ := monotone_rational_subsequence hu hu2 hB
  exact ⟨φ, f, hφ, hf,
    ae_tendsto_of_tendsto_at_continuity_points hf hconv⟩

end LiebLiniger.FixedPeriod.RootLimitCandidate
