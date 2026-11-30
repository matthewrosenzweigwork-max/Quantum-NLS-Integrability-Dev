import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Finite orbit blocks for the pointwise ergodic theorem

The bounded-block estimate is the deterministic coloring step in Sarig,
*Lecture Notes on Ergodic Theory* (2023), Theorem 2.2, pp. 37–38.
These are generic supporting lemmas; they do not assert PB-11.
-/

open MeasureTheory Filter
open scoped Topology

namespace NlsGge.InfiniteVolume.Probability

variable {Ω : Type*}

/-- A sum of terms bounded below by `-C` has the corresponding linear lower bound. -/
theorem birkhoffSum_lower_bound (T : Ω → Ω) (g : Ω → ℝ) {C : ℝ}
    (hg : ∀ x, -C ≤ g x) (N : ℕ) (x : Ω) :
    -(N : ℝ) * C ≤ birkhoffSum T g N x := by
  unfold birkhoffSum
  calc
    -(N : ℝ) * C = ∑ _k ∈ Finset.range N, -C := by simp
    _ ≤ ∑ k ∈ Finset.range N, g (T^[k] x) :=
      Finset.sum_le_sum (fun k _ => hg (T^[k] x))

/-- Greedily use a nonnegative block of length at most `M` whenever it fits.
Only the final, incomplete block contributes an error, bounded by `M * C`. -/
theorem birkhoffSum_lower_bound_of_bounded_blocks (T : Ω → Ω) (g : Ω → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x, -C ≤ g x) (M : ℕ)
    (hblock : ∀ x, ∃ k : ℕ, 0 < k ∧ k ≤ M ∧ 0 ≤ birkhoffSum T g k x)
    (N : ℕ) (x : Ω) :
    -(M : ℝ) * C ≤ birkhoffSum T g N x := by
  induction N using Nat.strong_induction_on generalizing x with
  | h N ih =>
    obtain ⟨k, hk, hkM, hkg⟩ := hblock x
    by_cases hkN : k ≤ N
    · have hsub : N - k < N := by omega
      have hrest := ih (N - k) hsub (T^[k] x)
      have hsplit := birkhoffSum_add_right_apply T g k (N - k) x
      rw [Nat.add_sub_of_le hkN] at hsplit
      linarith only [hrest, hsplit, hkg]
    · have hNM : N ≤ M := by omega
      have hcast : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
      have hmul := mul_le_mul_of_nonneg_right hcast hC
      have hsum := birkhoffSum_lower_bound T g hg N x
      linarith only [hmul, hsum]

variable [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → Ω} {g : Ω → ℝ}

/-- Every finite Birkhoff sum of an integrable observable is integrable. -/
theorem integrable_birkhoffSum (hT : MeasurePreserving T P P) (hg : Integrable g P)
    (N : ℕ) : Integrable (birkhoffSum T g N) P := by
  exact integrable_finsetSum (Finset.range N)
    (fun k _ => (hT.iterate k).integrable_comp_of_integrable hg)

/-- The expected finite sum equals `N` times the expected observable. -/
theorem integral_birkhoffSum (hT : MeasurePreserving T P P) (hg : Integrable g P)
    (N : ℕ) :
    (∫ x, birkhoffSum T g N x ∂P) = (N : ℝ) * ∫ x, g x ∂P := by
  have hcomp (k : ℕ) : (∫ x, g (T^[k] x) ∂P) = ∫ x, g x ∂P := by
    have hmeas : AEStronglyMeasurable g (Measure.map T^[k] P) := by
      simpa only [(hT.iterate k).map_eq] using hg.aestronglyMeasurable
    simpa only [(hT.iterate k).map_eq] using
      (integral_map (hT.iterate k).measurable.aemeasurable hmeas).symm
  unfold birkhoffSum
  rw [integral_finsetSum]
  · simp only [hcomp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · exact fun k _ => (hT.iterate k).integrable_comp_of_integrable hg

/-- Every finite Birkhoff average of an integrable observable is integrable. -/
theorem integrable_birkhoffAverage (hT : MeasurePreserving T P P) (hg : Integrable g P)
    (N : ℕ) : Integrable (birkhoffAverage ℝ T g N) P :=
  (integrable_birkhoffSum hT hg N).smul (N : ℝ)⁻¹

/-- On a finite measure space, bounded nonnegative orbit blocks force a
nonnegative integral. The block length is uniform, while the chosen length
may depend on the point. -/
theorem integral_nonneg_of_bounded_blocks [IsFiniteMeasure P]
    (hT : MeasurePreserving T P P) (hg : Integrable g P) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, -C ≤ g x) (M : ℕ)
    (hblock : ∀ x, ∃ k : ℕ, 0 < k ∧ k ≤ M ∧ 0 ≤ birkhoffSum T g k x) :
    0 ≤ ∫ x, g x ∂P := by
  have hN (N : ℕ) : P.real Set.univ * (-(M : ℝ) * C) ≤
      (N : ℝ) * ∫ x, g x ∂P := by
    have hi := integral_mono (integrable_const (-(M : ℝ) * C))
      (integrable_birkhoffSum hT hg N)
      (birkhoffSum_lower_bound_of_bounded_blocks T g hC hbound M hblock N)
    simpa only [integral_const, smul_eq_mul,
      integral_birkhoffSum hT hg N] using hi
  by_contra hneg
  have hpos : 0 < -(∫ x, g x ∂P) := neg_pos.mpr (lt_of_not_ge hneg)
  obtain ⟨N, hNlarge⟩ := exists_nat_gt (-(P.real Set.univ * (-(M : ℝ) * C)) / -(∫ x, g x ∂P))
  have hm := (div_lt_iff₀ hpos).mp hNlarge
  have hb := hN N
  nlinarith only [hm, hb]

/-- Finite orbit sums of a measurable real observable are measurable. -/
theorem measurable_birkhoffSum (hT : Measurable T) (hg : Measurable g) (N : ℕ) :
    Measurable (birkhoffSum T g N) := by
  exact Finset.measurable_sum _ (fun k _ => hg.comp (hT.iterate k))

/-- The orbit-block integral inequality with no uniform bound on the usable
block length. A bounded correction is supported on the set with no usable
block of length at most `M`; dominated convergence removes that correction. -/
theorem integral_nonneg_of_nonnegative_blocks_bddBelow [IsFiniteMeasure P]
    (hT : MeasurePreserving T P P) (hg : Integrable g P) (hgm : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, -C ≤ g x)
    (hblock : ∀ x, ∃ k : ℕ, 0 < k ∧ 0 ≤ birkhoffSum T g k x) :
    0 ≤ ∫ x, g x ∂P := by
  classical
  let bad (M : ℕ) : Set Ω := {x | ¬ ∃ k : ℕ, 0 < k ∧ k ≤ M ∧
    0 ≤ birkhoffSum T g k x}
  have hbad (M : ℕ) : MeasurableSet (bad M) := by
    apply MeasurableSet.compl
    change MeasurableSet {x | ∃ k : ℕ, 0 < k ∧ k ≤ M ∧
      0 ≤ birkhoffSum T g k x}
    simp only [Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion (fun k => (MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter
        (measurableSet_le measurable_const (measurable_birkhoffSum hT.measurable hgm k))))
  let corr (M : ℕ) : Ω → ℝ := (bad M).indicator (fun _ => C)
  have hcorr_int (M : ℕ) : Integrable (corr M) P :=
    (integrable_const C).indicator (hbad M)
  have hcorr_nonneg (M : ℕ) (x : Ω) : 0 ≤ corr M x :=
    Set.indicator_nonneg (fun _ _ => hC) x
  have hcorr_le (M : ℕ) (x : Ω) : corr M x ≤ C := by
    by_cases hx : x ∈ bad M <;> simp [corr, hx, hC]
  have hpos (M : ℕ) : 0 ≤ ∫ x, (g x + corr (M + 1) x) ∂P := by
    apply integral_nonneg_of_bounded_blocks hT (hg.add (hcorr_int (M + 1))) hC
      (fun x => (hbound x).trans (le_add_of_nonneg_right (hcorr_nonneg _ x))) (M + 1)
    intro x
    by_cases hx : x ∈ bad (M + 1)
    · refine ⟨1, by omega, by omega, ?_⟩
      simpa only [birkhoffSum_one_apply, Pi.add_apply, corr, Set.indicator_of_mem hx] using
        (show 0 ≤ g x + C by linarith only [hbound x])
    · obtain ⟨k, hk, hkM, hkg⟩ := not_not.mp hx
      refine ⟨k, hk, hkM, hkg.trans ?_⟩
      unfold birkhoffSum
      exact Finset.sum_le_sum (fun i _ => le_add_of_nonneg_right (hcorr_nonneg _ _))
  have hc_lim : Tendsto (fun M => ∫ x, corr (M + 1) x ∂P) atTop (𝓝 0) := by
    have hzero : (∫ _x : Ω, (0 : ℝ) ∂P) = 0 := integral_zero Ω ℝ
    rw [← hzero]
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · intro M
      exact (hcorr_int (M + 1)).aestronglyMeasurable
    · exact integrable_const C
    · intro M
      exact Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hcorr_nonneg _ x)]
        exact hcorr_le _ x)
    · apply Filter.Eventually.of_forall
      intro x
      obtain ⟨k, hk, hkg⟩ := hblock x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with M hM
      have hx : x ∉ bad (M + 1) := by
        intro hx
        exact hx ⟨k, hk, by omega, hkg⟩
      exact (Set.indicator_of_notMem hx _).symm
  have hlim : Tendsto (fun M => ∫ x, (g x + corr (M + 1) x) ∂P)
      atTop (𝓝 (∫ x, g x ∂P)) := by
    simpa only [integral_add hg (hcorr_int _), add_zero] using
      tendsto_const_nhds.add hc_lim
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hpos)

/-- The orbit-block integral inequality for any integrable real observable.
Truncation from below removes the lower bound used in the coloring estimate. -/
theorem integral_nonneg_of_nonnegative_blocks [IsFiniteMeasure P]
    (hT : MeasurePreserving T P P) (hg : Integrable g P) (hgm : Measurable g)
    (hblock : ∀ x, ∃ k : ℕ, 0 < k ∧ 0 ≤ birkhoffSum T g k x) :
    0 ≤ ∫ x, g x ∂P := by
  let G (n : ℕ) (x : Ω) : ℝ := max (g x) (-(n : ℝ))
  have hGint (n : ℕ) : Integrable (G n) P := hg.sup (integrable_const _)
  have hGpos (n : ℕ) : 0 ≤ ∫ x, G n x ∂P := by
    apply integral_nonneg_of_nonnegative_blocks_bddBelow hT (hGint n)
      (hgm.max measurable_const) (Nat.cast_nonneg n) (fun x => le_max_right _ _)
    intro x
    obtain ⟨k, hk, hkg⟩ := hblock x
    refine ⟨k, hk, hkg.trans ?_⟩
    exact Finset.sum_le_sum (fun i _ => le_max_left _ _)
  have hlim : Tendsto (fun n => ∫ x, G n x ∂P) atTop (𝓝 (∫ x, g x ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |g x|)
    · exact fun n => (hGint n).aestronglyMeasurable
    · exact hg.abs
    · intro n
      apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      constructor
      · exact (neg_abs_le (g x)).trans (le_max_left _ _)
      · exact max_le (le_abs_self (g x))
          ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (abs_nonneg _))
    · apply Filter.Eventually.of_forall
      intro x
      obtain ⟨n, hn⟩ := exists_nat_gt (-g x)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with m hm
      have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact (max_eq_left (by linarith only [hn, hnm] : -(m : ℝ) ≤ g x)).symm
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hGpos)

/-- The block inequality is unchanged if the usable-block condition holds
almost everywhere. Intersect its pullbacks to obtain a forward-invariant
full-measure set before applying the pointwise coloring estimate. -/
theorem integral_nonneg_of_ae_nonnegative_blocks [IsFiniteMeasure P]
    (hT : MeasurePreserving T P P) (hg : Integrable g P) (hgm : Measurable g)
    (hblock : ∀ᵐ x ∂P, ∃ k : ℕ, 0 < k ∧ 0 ≤ birkhoffSum T g k x) :
    0 ≤ ∫ x, g x ∂P := by
  let good : Set Ω := {x | ∃ k : ℕ, 0 < k ∧ 0 ≤ birkhoffSum T g k x}
  have hgood : MeasurableSet good := by
    simp only [good, Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion (fun k => (MeasurableSet.const _).inter
      (measurableSet_le measurable_const (measurable_birkhoffSum hT.measurable hgm k)))
  let s : Set Ω := {x | ∀ n : ℕ, T^[n] x ∈ good}
  have hs : MeasurableSet s := by
    simp only [s, Set.ofPred_forall]
    exact MeasurableSet.iInter (fun n => hgood.preimage (hT.measurable.iterate n))
  have hs_ae : ∀ᵐ x ∂P, x ∈ s :=
    ae_all_iff.mpr (fun n => (hT.iterate n).quasiMeasurePreserving.ae hblock)
  have hs_iter {x : Ω} (hx : x ∈ s) (k : ℕ) : T^[k] x ∈ s := by
    intro n
    simpa only [← Function.iterate_add_apply] using hx (n + k)
  have heq : s.indicator g =ᵐ[P] g := by
    filter_upwards [hs_ae] with x hx
    exact Set.indicator_of_mem hx g
  rw [← integral_congr_ae heq]
  apply integral_nonneg_of_nonnegative_blocks hT (hg.indicator hs) (hgm.indicator hs)
  intro x
  classical
  by_cases hx : x ∈ s
  · obtain ⟨k, hk, hkg⟩ := hx 0
    refine ⟨k, hk, ?_⟩
    have hsum : birkhoffSum T (s.indicator g) k x = birkhoffSum T g k x := by
      exact Finset.sum_congr rfl (fun i _ => Set.indicator_of_mem (hs_iter hx i) g)
    rw [hsum]
    exact hkg
  · refine ⟨1, by omega, ?_⟩
    simp only [birkhoffSum_one_apply, Set.indicator_of_notMem hx, le_refl]

omit [MeasurableSpace Ω] in
/-- Subtracting an invariant observable subtracts its constant orbit sum. -/
theorem birkhoffSum_sub_invariant (f c : Ω → ℝ) (hc : c ∘ T = c)
    (n : ℕ) (x : Ω) :
    birkhoffSum T (f - c) n x = birkhoffSum T f n x - (n : ℝ) * c x := by
  rw [birkhoffSum_sub_apply, birkhoffSum_apply_of_comp_eq hc, nsmul_eq_mul]

omit [MeasurableSpace Ω] in
/-- A finite average above an invariant level supplies a positive orbit block. -/
theorem exists_nonnegative_block_sub_of_frequently (f c : Ω → ℝ) (hc : c ∘ T = c)
    (x : Ω) (hx : ∃ᶠ n : ℕ in atTop, c x < birkhoffAverage ℝ T f n x) :
    ∃ k : ℕ, 0 < k ∧ 0 ≤ birkhoffSum T (f - c) k x := by
  obtain ⟨k, hkavg, hk⟩ := (hx.and_eventually (eventually_ge_atTop 1)).exists
  have hk0 : 0 < k := by omega
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hscale : (k : ℝ) * birkhoffAverage ℝ T f k x = birkhoffSum T f k x := by
    simp only [birkhoffAverage, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt hkR), one_mul]
  refine ⟨k, hk0, ?_⟩
  rw [birkhoffSum_sub_invariant f c hc]
  have hmul := mul_lt_mul_of_pos_left hkavg hkR
  linarith only [hmul, hscale]

omit [MeasurableSpace Ω] in
/-- A finite average below an invariant level supplies a positive block
for the reversed difference. -/
theorem exists_nonnegative_block_invariant_sub_of_frequently (f c : Ω → ℝ)
    (hc : c ∘ T = c) (x : Ω)
    (hx : ∃ᶠ n : ℕ in atTop, birkhoffAverage ℝ T f n x < c x) :
    ∃ k : ℕ, 0 < k ∧ 0 ≤ birkhoffSum T (c - f) k x := by
  obtain ⟨k, hkavg, hk⟩ := (hx.and_eventually (eventually_ge_atTop 1)).exists
  have hk0 : 0 < k := by omega
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hscale : (k : ℝ) * birkhoffAverage ℝ T f k x = birkhoffSum T f k x := by
    simp only [birkhoffAverage, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt hkR), one_mul]
  refine ⟨k, hk0, ?_⟩
  rw [birkhoffSum_sub_apply, birkhoffSum_apply_of_comp_eq hc, nsmul_eq_mul]
  have hmul := mul_lt_mul_of_pos_left hkavg hkR
  linarith only [hmul, hscale]

/-- If averages frequently lie above an invariant integrable level almost
everywhere, the integral of that level is at most the observable's integral. -/
theorem integral_le_of_invariant_lt_frequently [IsFiniteMeasure P]
    (hT : MeasurePreserving T P P) {f c : Ω → ℝ}
    (hf : Integrable f P) (hfm : Measurable f) (hc : Integrable c P)
    (hcm : Measurable c) (hcinv : c ∘ T = c)
    (hfreq : ∀ᵐ x ∂P, ∃ᶠ n : ℕ in atTop, c x < birkhoffAverage ℝ T f n x) :
    (∫ x, c x ∂P) ≤ ∫ x, f x ∂P := by
  have hblock := hfreq.mono (fun x hx =>
    exists_nonnegative_block_sub_of_frequently f c hcinv x hx)
  have h := integral_nonneg_of_ae_nonnegative_blocks hT (hf.sub hc) (hfm.sub hcm) hblock
  simp only [Pi.sub_apply, integral_sub hf hc] at h
  exact sub_nonneg.mp h

/-- The reverse integral comparison follows from averages frequently below
the same invariant integrable level. -/
theorem integral_le_of_frequently_lt_invariant [IsFiniteMeasure P]
    (hT : MeasurePreserving T P P) {f c : Ω → ℝ}
    (hf : Integrable f P) (hfm : Measurable f) (hc : Integrable c P)
    (hcm : Measurable c) (hcinv : c ∘ T = c)
    (hfreq : ∀ᵐ x ∂P, ∃ᶠ n : ℕ in atTop, birkhoffAverage ℝ T f n x < c x) :
    (∫ x, f x ∂P) ≤ ∫ x, c x ∂P := by
  have hblock := hfreq.mono (fun x hx =>
    exists_nonnegative_block_invariant_sub_of_frequently f c hcinv x hx)
  have h := integral_nonneg_of_ae_nonnegative_blocks hT (hc.sub hf) (hcm.sub hfm) hblock
  simp only [Pi.sub_apply, integral_sub hc hf] at h
  exact sub_nonneg.mp h

end NlsGge.InfiniteVolume.Probability


/-!
# Extended nonnegative orbit limits

For a nonnegative observable the limsup and liminf of its orbit averages are
extended nonnegative real numbers. They are invariant even before their
finiteness has been established (Sarig, Theorem 2.2).
-/

open Filter
open scoped ENNReal Topology

set_option maxHeartbeats 200000

namespace NlsGge.InfiniteVolume.Probability

/-- Multiplication by a nonnegative sequence tending to one preserves an
extended nonnegative limsup, including the value infinity. -/
theorem ennreal_limsup_mul_tendsto_one (u v : ℕ → ℝ≥0∞)
    (hv : Tendsto v atTop (𝓝 1)) :
    limsup (fun n => u n * v n) atTop = limsup u atTop := by
  have hsup := hv.limsup_eq
  have hinf := hv.liminf_eq
  apply le_antisymm
  · have h := ENNReal.limsup_mul_le' (u := u) (v := v) (f := atTop)
      (Or.inr (by rw [hsup]; exact ENNReal.one_ne_top))
      (Or.inr (by rw [hsup]; exact one_ne_zero))
    simpa only [hsup, mul_one, Pi.mul_def] using h
  · have h := ENNReal.le_limsup_mul (u := u) (v := v) (f := atTop)
    simpa only [hinf, mul_one, Pi.mul_def] using h

/-- Multiplication by a nonnegative sequence tending to one preserves an
extended nonnegative liminf. -/
theorem ennreal_liminf_mul_tendsto_one (u v : ℕ → ℝ≥0∞)
    (hv : Tendsto v atTop (𝓝 1)) :
    liminf (fun n => u n * v n) atTop = liminf u atTop := by
  have hsup := hv.limsup_eq
  have hinf := hv.liminf_eq
  apply le_antisymm
  · have h := ENNReal.liminf_mul_le (u := v) (v := u) (f := atTop)
      (Or.inl (by rw [hsup]; exact one_ne_zero))
      (Or.inl (by rw [hsup]; exact ENNReal.one_ne_top))
    simpa only [hsup, one_mul, Pi.mul_def, mul_comm, mul_one] using h
  · have h := ENNReal.le_liminf_mul (u := u) (v := v) (f := atTop)
    simpa only [hinf, mul_one, Pi.mul_def] using h

variable {Ω : Type*}

/-- The exact first-term decomposition of a real Birkhoff average. -/
theorem birkhoffAverage_succ_first (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    birkhoffAverage ℝ T f (n + 1) x =
      birkhoffAverage ℝ T f n (T x) * ((n : ℝ) / (n + 1)) + f x / (n + 1) := by
  by_cases hn : n = 0
  · subst n
    simp [birkhoffAverage_zero_apply, birkhoffAverage_one_apply]
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsucc : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [birkhoffAverage, smul_eq_mul, birkhoffSum_succ_apply', Nat.cast_add,
      Nat.cast_one]
    field_simp
    ring

/-- Nonnegative observables have nonnegative finite averages. -/
theorem birkhoffAverage_nonneg (T : Ω → Ω) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    (n : ℕ) (x : Ω) : 0 ≤ birkhoffAverage ℝ T f n x := by
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg (fun k _ => hf (T^[k] x)))

/-- The extended nonnegative limsup of nonnegative orbit averages is invariant. -/
theorem limsup_birkhoffAverage_ofReal_invariant (T : Ω → Ω) (f : Ω → ℝ)
    (hf : ∀ x, 0 ≤ f x) (x : Ω) :
    limsup (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n (T x))) atTop =
      limsup (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) atTop := by
  let u (n : ℕ) := ENNReal.ofReal (birkhoffAverage ℝ T f n (T x))
  let v (n : ℕ) := ENNReal.ofReal ((n : ℝ) / (n + 1))
  let w (n : ℕ) := ENNReal.ofReal (f x / (n + 1))
  have hv : Tendsto v atTop (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal (tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1)
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [w, Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((tendsto_const_div_atTop_nhds_zero_nat (f x)).comp
        (tendsto_add_atTop_nat 1))
  have hseq (n : ℕ) : ENNReal.ofReal (birkhoffAverage ℝ T f (n + 1) x) =
      u n * v n + w n := by
    rw [birkhoffAverage_succ_first]
    rw [ENNReal.ofReal_add (mul_nonneg (birkhoffAverage_nonneg T f hf n (T x))
      (by positivity)) (div_nonneg (hf x) (by positivity)),
      ENNReal.ofReal_mul (birkhoffAverage_nonneg T f hf n (T x))]
  have hp := ennreal_limsup_mul_tendsto_one u v hv
  have ha := ENNReal.limsup_add_of_right_tendsto_zero hw (fun n => u n * v n)
  simp only [Pi.add_def] at ha
  have hb := congrArg (fun z : ℕ → ℝ≥0∞ => limsup z atTop) (funext hseq)
  have hc := limsup_nat_add (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) 1
  exact hp.symm.trans (ha.symm.trans (hb.symm.trans hc))

/-- The extended nonnegative liminf of nonnegative orbit averages is invariant. -/
theorem liminf_birkhoffAverage_ofReal_invariant (T : Ω → Ω) (f : Ω → ℝ)
    (hf : ∀ x, 0 ≤ f x) (x : Ω) :
    liminf (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n (T x))) atTop =
      liminf (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) atTop := by
  let u (n : ℕ) := ENNReal.ofReal (birkhoffAverage ℝ T f n (T x))
  let v (n : ℕ) := ENNReal.ofReal ((n : ℝ) / (n + 1))
  let w (n : ℕ) := ENNReal.ofReal (f x / (n + 1))
  have hv : Tendsto v atTop (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal (tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1)
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [w, Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((tendsto_const_div_atTop_nhds_zero_nat (f x)).comp
        (tendsto_add_atTop_nat 1))
  have hseq (n : ℕ) : ENNReal.ofReal (birkhoffAverage ℝ T f (n + 1) x) =
      u n * v n + w n := by
    rw [birkhoffAverage_succ_first]
    rw [ENNReal.ofReal_add (mul_nonneg (birkhoffAverage_nonneg T f hf n (T x))
      (by positivity)) (div_nonneg (hf x) (by positivity)),
      ENNReal.ofReal_mul (birkhoffAverage_nonneg T f hf n (T x))]
  have hp := ennreal_liminf_mul_tendsto_one u v hv
  have ha := ENNReal.liminf_add_of_right_tendsto_zero hw (fun n => u n * v n)
  simp only [Pi.add_def] at ha
  have hb := congrArg (fun z : ℕ → ℝ≥0∞ => liminf z atTop) (funext hseq)
  have hc := liminf_nat_add (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) 1
  exact hp.symm.trans (ha.symm.trans (hb.symm.trans hc))

end NlsGge.InfiniteVolume.Probability

namespace NlsGge.InfiniteVolume.Probability
open MeasureTheory Filter
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {T : Ω → Ω} {f : Ω → ℝ}

/-- Measurability of each finite real orbit average. -/
theorem measurable_birkhoffAverage (hT : Measurable T) (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffAverage ℝ T f n) :=
  measurable_const.mul (measurable_birkhoffSum hT hf n)

/-- Sarig's upper integral estimate, with extended nonnegative limsup. -/
theorem lintegral_limsup_birkhoffAverage_le
    (hT : MeasurePreserving T P P) (hf : Integrable f P) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) :
    (∫⁻ x, limsup (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) atTop ∂P)
      ≤ ENNReal.ofReal (∫ x, f x ∂P) := by
  let U (x : Ω) := limsup (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) atTop
  have hUm : Measurable U :=
    Measurable.limsup (fun n => (measurable_birkhoffAverage hT.measurable hfm n).ennreal_ofReal)
  have hUinv (x : Ω) : U (T x) = U x :=
    limsup_birkhoffAverage_ofReal_invariant T f hf0 x
  let c (n : ℕ) (x : Ω) : ℝ := (min (U x) (n : ℝ≥0∞)).toReal
  have hcapfin (n : ℕ) (x : Ω) : min (U x) (n : ℝ≥0∞) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
  have hcm (n : ℕ) : Measurable (c n) :=
    (hUm.min measurable_const).ennreal_toReal
  have hc0 (n : ℕ) (x : Ω) : 0 ≤ c n x := ENNReal.toReal_nonneg
  have hcb (n : ℕ) (x : Ω) : c n x ≤ n := by
    simpa only [ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right (U x) (n : ℝ≥0∞))
  have hci (n : ℕ) : Integrable (c n) P := by
    apply (integrable_const (n : ℝ)).mono' (hcm n).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc0 n x)]
      exact hcb n x)
  have hc_inv (n : ℕ) : c n ∘ T = c n := by
    funext x
    change (min (U (T x)) (n : ℝ≥0∞)).toReal = (min (U x) (n : ℝ≥0∞)).toReal
    rw [hUinv x]
  have hcle (n : ℕ) : (∫ x, c n x ∂P) ≤ ∫ x, f x ∂P := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let d : Ω → ℝ := fun x => c n x - ε
    have hdi : Integrable d P := (hci n).sub (integrable_const ε)
    have hdm : Measurable d := (hcm n).sub measurable_const
    have hdinv : d ∘ T = d := by
      funext x
      change c n (T x) - ε = c n x - ε
      exact congrArg (fun z : ℝ => z - ε) (congrFun (hc_inv n) x)
    have hfreq : ∀ᵐ x ∂P, ∃ᶠ k : ℕ in atTop,
        d x < birkhoffAverage ℝ T f k x := by
      apply Filter.Eventually.of_forall
      intro x
      by_cases hd : d x < 0
      · exact (Filter.Eventually.of_forall (fun k =>
          hd.trans_le (birkhoffAverage_nonneg T f hf0 k x))).frequently
      · have hd0 : 0 ≤ d x := le_of_not_gt hd
        have hdc : d x < c n x := sub_lt_self _ hε
        have hcnpos : 0 < c n x := hd0.trans_lt hdc
        have hlt : ENNReal.ofReal (d x) < U x := by
          calc
            ENNReal.ofReal (d x) < ENNReal.ofReal (c n x) :=
              (ENNReal.ofReal_lt_ofReal_iff hcnpos).mpr hdc
            _ = min (U x) (n : ℝ≥0∞) := ENNReal.ofReal_toReal (hcapfin n x)
            _ ≤ U x := min_le_left _ _
        exact (frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).mono (fun k hk =>
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd0).mp hk)
    have h := integral_le_of_invariant_lt_frequently hT hf hfm hdi hdm hdinv hfreq
    have hId : (∫ x, d x ∂P) = (∫ x, c n x ∂P) - ε := by
      simp only [d, integral_sub (hci n) (integrable_const ε), integral_const,
        probReal_univ, one_smul]
    rw [hId] at h
    linarith only [h]
  have hcaple (n : ℕ) : (∫⁻ x, min (U x) (n : ℝ≥0∞) ∂P) ≤
      ENNReal.ofReal (∫ x, f x ∂P) := by
    calc
      (∫⁻ x, min (U x) (n : ℝ≥0∞) ∂P) = ENNReal.ofReal (∫ x, c n x ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hci n)
          (Filter.Eventually.of_forall (hc0 n))]
        apply lintegral_congr
        intro x
        exact (ENNReal.ofReal_toReal (hcapfin n x)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hcle n)
  have hsup (x : Ω) : (⨆ n : ℕ, min (U x) (n : ℝ≥0∞)) = U x := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  change (∫⁻ x, U x ∂P) ≤ _
  calc
    (∫⁻ x, U x ∂P) = ∫⁻ x, ⨆ n : ℕ, min (U x) (n : ℝ≥0∞) ∂P := by
      apply lintegral_congr
      intro x
      exact (hsup x).symm
    _ = ⨆ n : ℕ, ∫⁻ x, min (U x) (n : ℝ≥0∞) ∂P :=
      lintegral_iSup (fun n => hUm.min measurable_const)
        (fun m n hmn x => min_le_min_left (U x) (by exact_mod_cast hmn))
    _ ≤ _ := iSup_le hcaple

/-- The lower integral comparison; finiteness precedes conversion to reals. -/
theorem integral_le_liminf_birkhoffAverage
    (hT : MeasurePreserving T P P) (hf : Integrable f P) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) :
    Integrable (fun x => (liminf
      (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) atTop).toReal) P ∧
    (∫ x, f x ∂P) ≤ ∫ x, (liminf
      (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) atTop).toReal ∂P := by
  let U (x : Ω) := limsup (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) atTop
  let L (x : Ω) := liminf (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) atTop
  have hLm : Measurable L :=
    Measurable.liminf (fun n => (measurable_birkhoffAverage hT.measurable hfm n).ennreal_ofReal)
  have hLU (x : Ω) : L x ≤ U x := liminf_le_limsup
  have hLbound : (∫⁻ x, L x ∂P) ≤ ENNReal.ofReal (∫ x, f x ∂P) :=
    (lintegral_mono hLU).trans (lintegral_limsup_birkhoffAverage_le hT hf hfm hf0)
  have hLfin : (∫⁻ x, L x ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLbound
  have hLi := integrable_toReal_of_lintegral_ne_top hLm.aemeasurable hLfin
  have hLae := ae_lt_top hLm hLfin
  refine ⟨hLi, ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  let d : Ω → ℝ := fun x => (L x).toReal + ε
  have hdi : Integrable d P := hLi.add (integrable_const ε)
  have hdm : Measurable d := hLm.ennreal_toReal.add measurable_const
  have hdinv : d ∘ T = d := by
    funext x
    change (L (T x)).toReal + ε = (L x).toReal + ε
    rw [show L (T x) = L x from liminf_birkhoffAverage_ofReal_invariant T f hf0 x]
  have hfreq : ∀ᵐ x ∂P, ∃ᶠ n : ℕ in atTop,
      birkhoffAverage ℝ T f n x < d x := by
    filter_upwards [hLae] with x hx
    have hdpos : 0 < d x := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
    have hlt : L x < ENNReal.ofReal (d x) := by
      calc
        L x = ENNReal.ofReal (L x).toReal := (ENNReal.ofReal_toReal hx.ne).symm
        _ < ENNReal.ofReal (d x) :=
          (ENNReal.ofReal_lt_ofReal_iff hdpos).mpr (lt_add_of_pos_right _ hε)
    exact (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).mono (fun n hn =>
      (ENNReal.ofReal_lt_ofReal_iff hdpos).mp hn)
  have h := integral_le_of_frequently_lt_invariant hT hf hfm hdi hdm hdinv hfreq
  simpa only [d, integral_add hLi (integrable_const ε), integral_const,
    probReal_univ, one_smul] using h

end NlsGge.InfiniteVolume.Probability

namespace NlsGge.InfiniteVolume.Probability
open MeasureTheory Filter
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {T : Ω → Ω} {f : Ω → ℝ}

/-- Nonnegative real L1 observables have almost-everywhere convergent
one-sided Birkhoff averages. The extended liminf is finite almost everywhere
before its real conversion is used. -/
theorem ae_tendsto_birkhoffAverage_of_nonneg
    (hT : MeasurePreserving T P P) (hf : Integrable f P) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) :
    ∀ᵐ x ∂P, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop
      (𝓝 (liminf (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) atTop).toReal) := by
  let U (x : Ω) := limsup (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) atTop
  let L (x : Ω) := liminf (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) atTop
  have hUm : Measurable U :=
    Measurable.limsup (fun n => (measurable_birkhoffAverage hT.measurable hfm n).ennreal_ofReal)
  have hLm : Measurable L :=
    Measurable.liminf (fun n => (measurable_birkhoffAverage hT.measurable hfm n).ennreal_ofReal)
  have hUbound : (∫⁻ x, U x ∂P) ≤ ENNReal.ofReal (∫ x, f x ∂P) :=
    lintegral_limsup_birkhoffAverage_le hT hf hfm hf0
  have hUfin : (∫⁻ x, U x ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUbound
  have hUae := ae_lt_top hUm hUfin
  have hUi := integrable_toReal_of_lintegral_ne_top hUm.aemeasurable hUfin
  obtain ⟨hLi, hLI⟩ := integral_le_liminf_birkhoffAverage hT hf hfm hf0
  have hLU (x : Ω) : L x ≤ U x := liminf_le_limsup
  have hLUae : (fun x => (L x).toReal) ≤ᵐ[P] (fun x => (U x).toReal) := by
    filter_upwards [hUae] with x hx
    exact ENNReal.toReal_mono hx.ne (hLU x)
  have hUI : (∫ x, (U x).toReal ∂P) ≤ ∫ x, f x ∂P := by
    calc
      (∫ x, (U x).toReal ∂P) = (∫⁻ x, U x ∂P).toReal :=
        integral_toReal hUm.aemeasurable hUae
      _ ≤ (ENNReal.ofReal (∫ x, f x ∂P)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hUbound
      _ = _ := ENNReal.toReal_ofReal (integral_nonneg hf0)
  have hEqInt : (∫ x, (L x).toReal ∂P) = ∫ x, (U x).toReal ∂P :=
    le_antisymm (integral_mono_ae hLi hUi hLUae) (hUI.trans hLI)
  have hEq := (integral_eq_iff_of_ae_le hLi hUi hLUae).mp hEqInt
  filter_upwards [hUae, hEq] with x hUx hx
  have hLx : L x ≠ ∞ := ne_top_of_le_ne_top hUx.ne (hLU x)
  have hEqE : L x = U x := (ENNReal.toReal_eq_toReal_iff' hLx hUx.ne).mp hx
  have hlim : Tendsto (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x))
      atTop (𝓝 (L x)) := tendsto_of_liminf_eq_limsup rfl hEqE.symm
  have hreal := (ENNReal.tendsto_toReal hLx).comp hlim
  have heq : (fun n => (ENNReal.ofReal (birkhoffAverage ℝ T f n x)).toReal) =
      (fun n => birkhoffAverage ℝ T f n x) := by
    funext n
    exact ENNReal.toReal_ofReal (birkhoffAverage_nonneg T f hf0 n x)
  change Tendsto (fun n => (ENNReal.ofReal (birkhoffAverage ℝ T f n x)).toReal)
    atTop (𝓝 (L x).toReal) at hreal
  rw [heq] at hreal
  exact hreal

/-- The generic one-sided pointwise ergodic existence theorem for an arbitrary
probability space and an arbitrary integrable real observable. No ergodicity,
invertibility, boundedness or L2 hypothesis is imposed. -/
theorem ae_exists_tendsto_birkhoffAverage
    (hT : MeasurePreserving T P P) (F : Ω → ℝ) (hF : Integrable F P) :
    ∀ᵐ x ∂P, ∃ l : ℝ,
      Tendsto (fun n : ℕ => birkhoffAverage ℝ T F n x) atTop (𝓝 l) := by
  let f₀ : Ω → ℝ := hF.aestronglyMeasurable.mk F
  have hf₀m : Measurable f₀ := hF.aestronglyMeasurable.measurable_mk
  have hF_eq : F =ᵐ[P] f₀ := hF.aestronglyMeasurable.ae_eq_mk
  have hf₀ : Integrable f₀ P := hF.congr hF_eq
  let p : Ω → ℝ := fun x => max (f₀ x) 0
  let q : Ω → ℝ := fun x => max (-f₀ x) 0
  have hp : Integrable p P := hf₀.sup (integrable_const 0)
  have hq : Integrable q P := hf₀.neg.sup (integrable_const 0)
  have hpm : Measurable p := hf₀m.max measurable_const
  have hqm : Measurable q := hf₀m.neg.max measurable_const
  have hp0 (x : Ω) : 0 ≤ p x := le_max_right _ _
  have hq0 (x : Ω) : 0 ≤ q x := le_max_right _ _
  have hpq : p - q = f₀ := by
    funext x
    exact max_zero_sub_max_neg_zero_eq_self (f₀ x)
  have havg : ∀ᵐ x ∂P, ∀ n : ℕ,
      birkhoffAverage ℝ T F n x = birkhoffAverage ℝ T f₀ n x :=
    ae_all_iff.mpr (fun n =>
      hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hF_eq n)
  filter_upwards [ae_tendsto_birkhoffAverage_of_nonneg hT hp hpm hp0,
    ae_tendsto_birkhoffAverage_of_nonneg hT hq hqm hq0, havg] with x hpx hqx hFx
  refine ⟨(liminf (fun n => ENNReal.ofReal (birkhoffAverage ℝ T p n x)) atTop).toReal -
    (liminf (fun n => ENNReal.ofReal (birkhoffAverage ℝ T q n x)) atTop).toReal, ?_⟩
  have hsub := hpx.sub hqx
  have hseq : (fun n => birkhoffAverage ℝ T p n x - birkhoffAverage ℝ T q n x) =
      (fun n => birkhoffAverage ℝ T F n x) := by
    funext n
    rw [← birkhoffAverage_sub_apply, hpq, hFx n]
  rw [hseq] at hsub
  exact hsub

end NlsGge.InfiniteVolume.Probability

namespace NlsGge.InfiniteVolume.Probability
open MeasureTheory Filter
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {T : Ω → Ω} {f : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- A nonzero finite average has the same integral as its observable. -/
theorem integral_birkhoffAverage (hT : MeasurePreserving T P P) (hf : Integrable f P)
    {n : ℕ} (hn : n ≠ 0) :
    (∫ x, birkhoffAverage ℝ T f n x ∂P) = ∫ x, f x ∂P := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [birkhoffAverage, smul_eq_mul, integral_const_mul, integral_birkhoffSum hT hf n,
    ← mul_assoc, inv_mul_cancel₀ hnR, one_mul]

/-- The integral comparisons identify the integral of the nonnegative limit. -/
theorem integral_liminf_birkhoffAverage_eq
    (hT : MeasurePreserving T P P) (hf : Integrable f P) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) :
    (∫ x, (liminf (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) atTop).toReal ∂P)
      = ∫ x, f x ∂P := by
  let L (x : Ω) := liminf (fun n => ENNReal.ofReal (birkhoffAverage ℝ T f n x)) atTop
  have hLm : Measurable L :=
    Measurable.liminf (fun n => (measurable_birkhoffAverage hT.measurable hfm n).ennreal_ofReal)
  have hb : (∫⁻ x, L x ∂P) ≤ ENNReal.ofReal (∫ x, f x ∂P) :=
    (lintegral_mono (fun x => liminf_le_limsup)).trans
      (lintegral_limsup_birkhoffAverage_le hT hf hfm hf0)
  have hfin : (∫⁻ x, L x ∂P) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have hle : (∫ x, (L x).toReal ∂P) ≤ ∫ x, f x ∂P := by
    calc
      (∫ x, (L x).toReal ∂P) = (∫⁻ x, L x ∂P).toReal :=
        integral_toReal hLm.aemeasurable (ae_lt_top hLm hfin)
      _ ≤ (ENNReal.ofReal (∫ x, f x ∂P)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      _ = _ := ENNReal.toReal_ofReal (integral_nonneg hf0)
  exact le_antisymm hle (integral_le_liminf_birkhoffAverage hT hf hfm hf0).2

omit [IsProbabilityMeasure P] in
/-- For nonnegative integrable functions, a.e. convergence and convergence
of the integrals imply convergence in mean absolute difference. The proof
uses the identity `|a-b| = a+b-2*min a b` and dominated convergence for `min`. -/
theorem tendsto_integral_abs_sub_of_nonneg
    {a : ℕ → Ω → ℝ} {b : Ω → ℝ}
    (ha : ∀ n, Integrable (a n) P) (hb : Integrable b P)
    (ha0 : ∀ n x, 0 ≤ a n x) (hb0 : ∀ x, 0 ≤ b x)
    (hae : ∀ᵐ x ∂P, Tendsto (fun n => a n x) atTop (𝓝 (b x)))
    (hI : Tendsto (fun n => ∫ x, a n x ∂P) atTop (𝓝 (∫ x, b x ∂P))) :
    Tendsto (fun n => ∫ x, |a n x - b x| ∂P) atTop (𝓝 0) := by
  have hminI (n : ℕ) : Integrable (fun x => min (a n x) (b x)) P := (ha n).inf hb
  have hmin : Tendsto (fun n => ∫ x, min (a n x) (b x) ∂P) atTop (𝓝 (∫ x, b x ∂P)) := by
    apply tendsto_integral_of_dominated_convergence b
    · exact fun n => (hminI n).aestronglyMeasurable
    · exact hb
    · intro n
      apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (ha0 n x) (hb0 x))]
      exact min_le_right _ _
    · filter_upwards [hae] with x hx
      simpa only [min_self] using hx.min (tendsto_const_nhds (x := b x))
  have hid (n : ℕ) : (∫ x, |a n x - b x| ∂P) =
      (∫ x, a n x ∂P) + (∫ x, b x ∂P) - 2 * ∫ x, min (a n x) (b x) ∂P := by
    have hfun : (fun x => |a n x - b x|) =
        (fun x => (a n x + b x) - 2 * min (a n x) (b x)) := by
      funext x
      rcases le_total (a n x) (b x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    have hsumI : Integrable (fun x => a n x + b x) P := (ha n).add hb
    rw [hfun, integral_sub hsumI ((hminI n).const_mul 2),
      integral_add (ha n) hb, integral_const_mul]
  have ht : Tendsto (fun n => (∫ x, a n x ∂P) + (∫ x, b x ∂P) -
      2 * (∫ x, min (a n x) (b x) ∂P)) atTop
      (𝓝 ((∫ x, b x ∂P) + (∫ x, b x ∂P) - 2 * (∫ x, b x ∂P))) :=
    (hI.add tendsto_const_nhds).sub (tendsto_const_nhds.mul hmin)
  have hz : (∫ x, b x ∂P) + (∫ x, b x ∂P) - 2 * (∫ x, b x ∂P) = 0 := by ring
  rw [hz] at ht
  exact ht.congr (fun n => (hid n).symm)

/-- Nonnegative one-sided averages converge in L1 to their actual pointwise limit. -/
theorem tendsto_integral_abs_birkhoffAverage_sub_liminf
    (hT : MeasurePreserving T P P) (hf : Integrable f P) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun n => ∫ x, |birkhoffAverage ℝ T f n x -
      (liminf (fun k => ENNReal.ofReal (birkhoffAverage ℝ T f k x)) atTop).toReal| ∂P)
      atTop (𝓝 0) := by
  apply tendsto_integral_abs_sub_of_nonneg (fun n => integrable_birkhoffAverage hT hf n)
    (integral_le_liminf_birkhoffAverage hT hf hfm hf0).1
    (birkhoffAverage_nonneg T f hf0) (fun _ => ENNReal.toReal_nonneg)
    (ae_tendsto_birkhoffAverage_of_nonneg hT hf hfm hf0)
  rw [integral_liminf_birkhoffAverage_eq hT hf hfm hf0]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (integral_birkhoffAverage hT hf hn).symm

end NlsGge.InfiniteVolume.Probability

namespace NlsGge.InfiniteVolume.Probability
open MeasureTheory Filter
open scoped ENNReal Topology
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {T : Ω → Ω}

/-- Real L1 averages have an integrable invariant-measurable limit, both
pointwise almost everywhere and in mean absolute difference. -/
theorem exists_integrable_invariant_birkhoffAverage_limit
    (hT : MeasurePreserving T P P) (F : Ω → ℝ) (hF : Integrable F P) :
    ∃ G : Ω → ℝ, Integrable G P ∧ Measurable[MeasurableSpace.invariants T] G ∧
      (∀ᵐ x ∂P, Tendsto (fun n => birkhoffAverage ℝ T F n x) atTop (𝓝 (G x))) ∧
      Tendsto (fun n => ∫ x, |birkhoffAverage ℝ T F n x - G x| ∂P) atTop (𝓝 0) := by
  let f₀ : Ω → ℝ := hF.aestronglyMeasurable.mk F
  have hf₀m : Measurable f₀ := hF.aestronglyMeasurable.measurable_mk
  have hF_eq : F =ᵐ[P] f₀ := hF.aestronglyMeasurable.ae_eq_mk
  have hf₀ : Integrable f₀ P := hF.congr hF_eq
  let p : Ω → ℝ := fun x => max (f₀ x) 0
  let q : Ω → ℝ := fun x => max (-f₀ x) 0
  have hp : Integrable p P := hf₀.sup (integrable_const 0)
  have hq : Integrable q P := hf₀.neg.sup (integrable_const 0)
  have hpm : Measurable p := hf₀m.max measurable_const
  have hqm : Measurable q := hf₀m.neg.max measurable_const
  have hp0 (x : Ω) : 0 ≤ p x := le_max_right _ _
  have hq0 (x : Ω) : 0 ≤ q x := le_max_right _ _
  have hpq : p - q = f₀ := by
    funext x
    exact max_zero_sub_max_neg_zero_eq_self (f₀ x)
  let gp (x : Ω) := (liminf (fun n => ENNReal.ofReal (birkhoffAverage ℝ T p n x)) atTop).toReal
  let gq (x : Ω) := (liminf (fun n => ENNReal.ofReal (birkhoffAverage ℝ T q n x)) atTop).toReal
  let G : Ω → ℝ := fun x => gp x - gq x
  have hgpi : Integrable gp P := (integral_le_liminf_birkhoffAverage hT hp hpm hp0).1
  have hgqi : Integrable gq P := (integral_le_liminf_birkhoffAverage hT hq hqm hq0).1
  have hgi : Integrable G P := hgpi.sub hgqi
  have hgpm : Measurable gp :=
    (Measurable.liminf (fun n => (measurable_birkhoffAverage hT.measurable hpm n).ennreal_ofReal)).ennreal_toReal
  have hgqm : Measurable gq :=
    (Measurable.liminf (fun n => (measurable_birkhoffAverage hT.measurable hqm n).ennreal_ofReal)).ennreal_toReal
  have hgm : Measurable G := hgpm.sub hgqm
  have hginv : G ∘ T = G := by
    funext x
    change (liminf (fun n => ENNReal.ofReal (birkhoffAverage ℝ T p n (T x))) atTop).toReal -
        (liminf (fun n => ENNReal.ofReal (birkhoffAverage ℝ T q n (T x))) atTop).toReal = gp x - gq x
    rw [liminf_birkhoffAverage_ofReal_invariant T p hp0 x,
      liminf_birkhoffAverage_ofReal_invariant T q hq0 x]
  have hgmI : Measurable[MeasurableSpace.invariants T] G := by
    apply MeasurableSpace.measurable_invariants_dom.mpr
    exact ⟨hgm, fun s _ => by rw [hginv]⟩
  have havg : ∀ᵐ x ∂P, ∀ n : ℕ,
      birkhoffAverage ℝ T F n x = birkhoffAverage ℝ T p n x - birkhoffAverage ℝ T q n x := by
    have h := ae_all_iff.mpr (fun n =>
      hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hF_eq n)
    filter_upwards [h] with x hx
    intro n
    rw [hx n, ← birkhoffAverage_sub_apply, hpq]
  have hpoint : ∀ᵐ x ∂P, Tendsto (fun n => birkhoffAverage ℝ T F n x) atTop (𝓝 (G x)) := by
    filter_upwards [ae_tendsto_birkhoffAverage_of_nonneg hT hp hpm hp0,
      ae_tendsto_birkhoffAverage_of_nonneg hT hq hqm hq0, havg] with x hpx hqx hx
    exact (hpx.sub hqx).congr (fun n => (hx n).symm)
  refine ⟨G, hgi, hgmI, hpoint, ?_⟩
  have hpL := tendsto_integral_abs_birkhoffAverage_sub_liminf hT hp hpm hp0
  have hqL := tendsto_integral_abs_birkhoffAverage_sub_liminf hT hq hqm hq0
  have hb (n : ℕ) : (∫ x, |birkhoffAverage ℝ T F n x - G x| ∂P) ≤
      (∫ x, |birkhoffAverage ℝ T p n x - gp x| ∂P) +
      (∫ x, |birkhoffAverage ℝ T q n x - gq x| ∂P) := by
    have hpi := ((integrable_birkhoffAverage hT hp n).sub hgpi).abs
    have hqi := ((integrable_birkhoffAverage hT hq n).sub hgqi).abs
    calc
      (∫ x, |birkhoffAverage ℝ T F n x - G x| ∂P) ≤
          ∫ x, |birkhoffAverage ℝ T p n x - gp x| +
            |birkhoffAverage ℝ T q n x - gq x| ∂P := by
        apply integral_mono_ae ((integrable_birkhoffAverage hT hF n).sub hgi).abs (hpi.add hqi)
        filter_upwards [havg] with x hx
        simp only [Pi.sub_apply, Pi.add_apply]
        rw [hx n]
        change |(birkhoffAverage ℝ T p n x - birkhoffAverage ℝ T q n x) - (gp x - gq x)| ≤ _
        rw [show (birkhoffAverage ℝ T p n x - birkhoffAverage ℝ T q n x) - (gp x - gq x) =
          (birkhoffAverage ℝ T p n x - gp x) - (birkhoffAverage ℝ T q n x - gq x) by ring]
        exact abs_sub _ _
      _ = _ := integral_add hpi hqi
  exact squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _)) hb
    (by simpa only [add_zero] using hpL.add hqL)

end NlsGge.InfiniteVolume.Probability

namespace NlsGge.InfiniteVolume.Probability
open MeasureTheory Filter
open scoped ENNReal Topology
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {T : Ω → Ω}

/-- The one-sided nonergodic theorem: a.e. and L1 convergence to conditional
expectation on the raw invariant sigma-algebra. All measures and integrals
use the ambient measurable space `mΩ`. -/
theorem birkhoffAverage_tendsto_condExp
    (hT : MeasurePreserving T P P) (F : Ω → ℝ) (hF : Integrable F P) :
    (∀ᵐ x ∂P, Tendsto (fun n => birkhoffAverage ℝ T F n x) atTop
      (𝓝 (P[F | MeasurableSpace.invariants T] x))) ∧
    Tendsto (fun n => ∫ x, |birkhoffAverage ℝ T F n x -
      P[F | MeasurableSpace.invariants T] x| ∂P) atTop (𝓝 0) := by
  obtain ⟨G, hGi, hGm, hpoint, hL1⟩ := exists_integrable_invariant_birkhoffAverage_limit hT F hF
  have hEL1 : Tendsto (fun n => ∫⁻ x, ‖birkhoffAverage ℝ T F n x - G x‖ₑ ∂P)
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hL1
    simp only [ENNReal.ofReal_zero] at h
    have heq (n : ℕ) : ENNReal.ofReal (∫ x, |birkhoffAverage ℝ T F n x - G x| ∂P) =
        ∫⁻ x, ‖birkhoffAverage ℝ T F n x - G x‖ₑ ∂P := by
      simpa only [Pi.sub_apply, Real.enorm_eq_ofReal_abs] using
        (ofReal_integral_eq_lintegral_ofReal
          ((integrable_birkhoffAverage hT hF n).sub hGi).abs
          (Filter.Eventually.of_forall (fun x => abs_nonneg _)))
    exact h.congr heq
  have hset : ∀ s : Set Ω, MeasurableSet[MeasurableSpace.invariants T] s → P s < ∞ →
      (∫ x in s, G x ∂P) = ∫ x in s, F x ∂P := by
    intro s hs _
    obtain ⟨hsm, hsinv⟩ := MeasurableSpace.measurableSet_invariants.mp hs
    have hTs : MeasurePreserving T (P.restrict s) (P.restrict s) := by
      simpa only [hsinv] using hT.restrict_preimage hsm
    have ht := tendsto_setIntegral_of_L1 G hGi.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun n => integrable_birkhoffAverage hT hF n)) hEL1 s
    have hc : Tendsto (fun n => ∫ x in s, birkhoffAverage ℝ T F n x ∂P)
        atTop (𝓝 (∫ x in s, F x ∂P)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact (integral_birkhoffAverage hTs hF.integrableOn hn).symm
    exact tendsto_nhds_unique ht hc
  have hGCE : G =ᵐ[P] P[F | MeasurableSpace.invariants T] :=
    ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le T) hF
      (fun _ _ _ => hGi.integrableOn) hset hGm.stronglyMeasurable.aestronglyMeasurable
  constructor
  · filter_upwards [hpoint, hGCE] with x hx heq
    simpa only [heq] using hx
  · apply hL1.congr
    intro n
    apply integral_congr_ae
    filter_upwards [hGCE] with x hx
    rw [hx]

end NlsGge.InfiniteVolume.Probability

namespace NlsGge.InfiniteVolume.Probability

/-- The literal one-sided pointwise existence clause of the CP7 PB-11
minimal-missing packet, with its original quantifier and binder order. -/
theorem one_sided_pointwise_ergodic :
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
      (T : Ω → Ω), MeasureTheory.MeasurePreserving T P P →
      ∀ (F : Ω → ℝ), MeasureTheory.Integrable F P →
        ∀ᵐ ω ∂P, ∃ l : ℝ,
          Filter.Tendsto (fun N : ℕ => birkhoffAverage ℝ T F N ω)
            Filter.atTop (nhds l) := by
  intro Ω mΩ P hP T hT F hF
  exact ae_exists_tendsto_birkhoffAverage hT F hF

end NlsGge.InfiniteVolume.Probability
