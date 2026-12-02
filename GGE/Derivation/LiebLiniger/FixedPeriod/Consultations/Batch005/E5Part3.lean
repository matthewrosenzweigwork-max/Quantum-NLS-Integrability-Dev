/-
Batch005 E5 (completeness) statement skeleton, Part 3 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-333, 0013-334, 0013-335, 0013-337, 0013-339.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P3_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part2

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-333
-- NEW (names proposed)
def LLFPB4_B5_modeFrequencies {N : ℕ}
    (L : ℝ) (m : Fin N → ℤ) : Fin N → ℝ :=
  fun a => 2 * Real.pi * (m a : ℝ) / L

noncomputable def LLFPB4_B5_modeRoots {N : ℕ}
    (L : ℝ) (hL : 0 < L) (m : Fin N → ℤ)
    (hm : Monotone m) (t : ℝ) : Fin N → ℝ :=
  if ht : 0 < t then
    LiebLiniger.FixedPeriod.Spectral.auxiliaryRoots L t hL ht
      (LLFPB4_B5_modeFrequencies L m)
      (monotone_bethe_integer_frequencies hL hm)
  else LLFPB4_B5_modeFrequencies L m

-- NEW (names proposed)
-- AUX-BEGIN LLFPB4_B5_modeRoots_spec
theorem LLFPB5_aux_E5P3_modeRoots_pos {N : ℕ} (L : ℝ) (hL : 0 < L) (m : Fin N → ℤ)
    (hm : Monotone m) (t : ℝ) (ht : 0 < t) :
    LLFPB4_B5_modeRoots L hL m hm t =
      LiebLiniger.FixedPeriod.Spectral.auxiliaryRoots L t hL ht
        (LLFPB4_B5_modeFrequencies L m) (monotone_bethe_integer_frequencies hL hm) := by
  unfold LLFPB4_B5_modeRoots
  simp [ht]

theorem LLFPB5_aux_E5P3_residual {N : ℕ} (L : ℝ) (hL : 0 < L) (m : Fin N → ℤ)
    (hm : Monotone m) (t : ℝ) (ht : 0 < t) :
    StrictMono (LLFPB4_B5_modeRoots L hL m hm t) ∧
      ∀ a, L * (LLFPB4_B5_modeRoots L hL m hm t a - LLFPB4_B5_modeFrequencies L m a) -
        2 * ∑ b ∈ Finset.univ.erase a,
          Real.arctan (t / (LLFPB4_B5_modeRoots L hL m hm t a - LLFPB4_B5_modeRoots L hL m hm t b)) = 0 := by
  rw [LLFPB5_aux_E5P3_modeRoots_pos L hL m hm t ht]
  exact LiebLiniger.FixedPeriod.Spectral.auxiliaryRoots_spec L t hL ht
    (LLFPB4_B5_modeFrequencies L m) (monotone_bethe_integer_frequencies hL hm)
-- AUX-END
theorem LLFPB4_B5_modeRoots_spec {N : ℕ}
    (L : ℝ) (hL : 0 < L) (m : Fin N → ℤ)
    (hm : Monotone m) (t : ℝ) (ht : 0 < t) :
    StrictMono (LLFPB4_B5_modeRoots L hL m hm t) ∧
      LogBethe L t (betheQuantumOfIntegerLabels m)
        (LLFPB4_B5_modeRoots L hL m hm t) := by
  obtain ⟨hmono, hres⟩ := LLFPB5_aux_E5P3_residual L hL m hm t ht
  refine ⟨hmono, ?_⟩
  rw [logarithmic_bethe_iff_existing_residual hL ht _ hmono]
  have hfreq : betheOccupationFrequency L (betheQuantumOfIntegerLabels m) =
      LLFPB4_B5_modeFrequencies L m := by
    funext a
    rw [betheOccupationFrequency_quantumOfIntegerLabels]
    rfl
  rw [hfreq]
  exact hres

theorem LLFPB4_B5_modeRoots_bound {N : ℕ}
    (L : ℝ) (hL : 0 < L) (m : Fin N → ℤ)
    (hm : Monotone m) (t : ℝ) (ht : 0 < t)
    (a : Fin N) :
    |LLFPB4_B5_modeRoots L hL m hm t a| ≤
      (2 * Real.pi * |betheQuantumOfIntegerLabels m a| +
        ((N - 1 : ℕ) : ℝ) * Real.pi) / L := by
  obtain ⟨_, hlog⟩ := LLFPB4_B5_modeRoots_spec L hL m hm t ht
  have h := hlog a
  set k := LLFPB4_B5_modeRoots L hL m hm t with hk
  have hsum : |∑ b ∈ Finset.univ.erase a, Real.arctan ((k a - k b) / t)| ≤
      ((N - 1 : ℕ) : ℝ) * (Real.pi / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Real.pi / 2) fun b _ => ?_).trans ?_
    · exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  have hLk : |L * k a| ≤ 2 * Real.pi * |betheQuantumOfIntegerLabels m a| +
      ((N - 1 : ℕ) : ℝ) * Real.pi := by
    have e : L * k a = 2 * Real.pi * betheQuantumOfIntegerLabels m a -
        2 * ∑ b ∈ Finset.univ.erase a, Real.arctan ((k a - k b) / t) := by linarith
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h1 : |2 * Real.pi * betheQuantumOfIntegerLabels m a| =
        2 * Real.pi * |betheQuantumOfIntegerLabels m a| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have h2 : |2 * ∑ b ∈ Finset.univ.erase a, Real.arctan ((k a - k b) / t)| =
        2 * |∑ b ∈ Finset.univ.erase a, Real.arctan ((k a - k b) / t)| := by
      rw [abs_mul, abs_two]
    rw [h1, h2]
    nlinarith [hsum, Real.pi_pos]
  rw [le_div_iff₀ hL]
  have : |k a| * L = |L * k a| := by rw [abs_mul, abs_of_pos hL]; ring
  rw [this]
  exact hLk

-- B4-0013-334
-- NEW (name proposed)
-- AUX-BEGIN LLFPB4_B5_modeRoots_continuousOn_pos
theorem LLFPB5_aux_E5P3_log_limit {N : ℕ} (L : ℝ) (I : Fin N → ℝ) (t0 : ℝ) (ht0 : 0 < t0)
    (x : ℕ → Fin N → ℝ) (τ : ℕ → ℝ) (κ : Fin N → ℝ)
    (hx : Filter.Tendsto x Filter.atTop (nhds κ)) (hτ : Filter.Tendsto τ Filter.atTop (nhds t0))
    (heq : ∀ n a, L * x n a + 2 * ∑ b ∈ Finset.univ.erase a, Real.arctan ((x n a - x n b) / τ n) =
      2 * Real.pi * I a) :
    LogBethe L t0 I κ := by
  intro a
  have hcoord : ∀ b, Filter.Tendsto (fun n => x n b) Filter.atTop (nhds (κ b)) :=
    fun b => (tendsto_pi_nhds.1 hx) b
  have hsum : Filter.Tendsto (fun n => L * x n a + 2 * ∑ b ∈ Finset.univ.erase a,
      Real.arctan ((x n a - x n b) / τ n)) Filter.atTop
      (nhds (L * κ a + 2 * ∑ b ∈ Finset.univ.erase a, Real.arctan ((κ a - κ b) / t0))) := by
    refine ((hcoord a).const_mul L).add (Filter.Tendsto.const_mul 2 ?_)
    refine tendsto_finset_sum _ fun b _ => ?_
    exact (Real.continuous_arctan.tendsto _).comp (((hcoord a).sub (hcoord b)).div hτ ht0.ne')
  have hconst : Filter.Tendsto (fun n => L * x n a + 2 * ∑ b ∈ Finset.univ.erase a,
      Real.arctan ((x n a - x n b) / τ n)) Filter.atTop (nhds (2 * Real.pi * I a)) := by
    simp only [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hsum hconst

theorem LLFPB5_aux_E5P3_limit_strictMono {N : ℕ} (L : ℝ) (m : Fin N → ℤ) (hm : Monotone m)
    (t0 : ℝ) (ht0 : 0 < t0) (κ : Fin N → ℝ) (hmono : Monotone κ)
    (hlog : LogBethe L t0 (betheQuantumOfIntegerLabels m) κ) : StrictMono κ := by
  intro a b hab
  refine lt_of_le_of_ne (hmono hab.le) fun hEq => ?_
  have hIab : betheQuantumOfIntegerLabels m a < betheQuantumOfIntegerLabels m b := by
    unfold betheQuantumOfIntegerLabels
    have h1 : (m a : ℝ) ≤ m b := by exact_mod_cast hm hab.le
    have h2 : (a.val : ℝ) < b.val := by exact_mod_cast hab
    linarith
  have hfull : ∀ c : Fin N, ∑ d ∈ Finset.univ.erase c, Real.arctan ((κ c - κ d) / t0) =
      ∑ d, Real.arctan ((κ c - κ d) / t0) := by
    intro c
    exact Finset.sum_erase _ (by simp)
  have ha := hlog a
  have hb := hlog b
  rw [hfull] at ha hb
  have hmul : 2 * Real.pi * betheQuantumOfIntegerLabels m a =
      2 * Real.pi * betheQuantumOfIntegerLabels m b := by
    rw [← ha, ← hb, hEq]
  have := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) hmul
  linarith
-- AUX-END
theorem LLFPB4_B5_modeRoots_continuousOn_pos {N : ℕ}
    (L : ℝ) (hL : 0 < L) (m : Fin N → ℤ)
    (hm : Monotone m) :
    ContinuousOn (LLFPB4_B5_modeRoots L hL m hm) (Set.Ioi 0) := by
  classical
  have hat : ∀ t0 : ℝ, 0 < t0 → ContinuousAt (LLFPB4_B5_modeRoots L hL m hm) t0 := by
    intro t0 ht0
    set g : ℝ → Fin N → ℝ := fun t => LLFPB4_B5_modeRoots L hL m hm (max t (t0 / 2)) with hg
    have hgeq : g =ᶠ[nhds t0] LLFPB4_B5_modeRoots L hL m hm := by
      filter_upwards [Ioi_mem_nhds (show t0 / 2 < t0 by linarith)] with t ht
      show LLFPB4_B5_modeRoots L hL m hm (max t (t0 / 2)) = LLFPB4_B5_modeRoots L hL m hm t
      rw [max_eq_left (le_of_lt ht)]
    suffices hgc : ContinuousAt g t0 from hgc.congr hgeq
    rw [ContinuousAt, Filter.tendsto_iff_seq_tendsto]
    intro w hw
    set w' : ℕ → ℝ := fun n => max (w n) (t0 / 2) with hw'
    have hw'pos : ∀ n, 0 < w' n := fun n => lt_max_of_lt_right (by linarith)
    have hw'lim : Filter.Tendsto w' Filter.atTop (nhds t0) := by
      have := hw.max (tendsto_const_nhds (x := t0 / 2))
      rwa [max_eq_left (by linarith : t0 / 2 ≤ t0)] at this
    show Filter.Tendsto (fun n => LLFPB4_B5_modeRoots L hL m hm (w' n)) Filter.atTop (nhds _)
    -- uniform box
    set B : Fin N → ℝ := fun a =>
      (2 * Real.pi * |betheQuantumOfIntegerLabels m a| + ((N - 1 : ℕ) : ℝ) * Real.pi) / L with hB
    have hbox : ∀ n, LLFPB4_B5_modeRoots L hL m hm (w' n) ∈
        Set.pi Set.univ (fun a => Set.Icc (-B a) (B a)) := by
      intro n a _
      exact abs_le.1 (LLFPB4_B5_modeRoots_bound L hL m hm (w' n) (hw'pos n) a)
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨κ, _, φ, hφ, hφlim⟩ := (isCompact_univ_pi (fun a => isCompact_Icc)).tendsto_subseq
      (x := fun n => LLFPB4_B5_modeRoots L hL m hm (w' (ns n))) (fun n => hbox (ns n))
    refine ⟨φ, ?_⟩
    have hτ : Filter.Tendsto (fun n => w' (ns (φ n))) Filter.atTop (nhds t0) :=
      (hw'lim.comp hns).comp hφ.tendsto_atTop
    have hlog := LLFPB5_aux_E5P3_log_limit L (betheQuantumOfIntegerLabels m) t0 ht0
      (fun n => LLFPB4_B5_modeRoots L hL m hm (w' (ns (φ n)))) (fun n => w' (ns (φ n))) κ hφlim hτ
      (fun n a => (LLFPB4_B5_modeRoots_spec L hL m hm _ (hw'pos _)).2 a)
    have hκmono : Monotone κ := by
      intro a b hab
      rcases eq_or_lt_of_le hab with h | h
      · rw [h]
      · refine le_of_tendsto_of_tendsto' ((tendsto_pi_nhds.1 hφlim) a) ((tendsto_pi_nhds.1 hφlim) b)
          fun n => ?_
        exact ((LLFPB4_B5_modeRoots_spec L hL m hm _ (hw'pos _)).1 h).le
    have hκstrict := LLFPB5_aux_E5P3_limit_strictMono L m hm t0 ht0 κ hκmono hlog
    have hκeq : κ = LLFPB4_B5_modeRoots L hL m hm t0 := by
      rw [LLFPB5_aux_E5P3_modeRoots_pos L hL m hm t0 ht0]
      refine LiebLiniger.FixedPeriod.Spectral.auxiliaryRoots_unique L t0 hL ht0
        (LLFPB4_B5_modeFrequencies L m) (monotone_bethe_integer_frequencies hL hm) hκstrict ?_
      have := (logarithmic_bethe_iff_existing_residual hL ht0 (betheQuantumOfIntegerLabels m)
        hκstrict).1 hlog
      have hfreq : betheOccupationFrequency L (betheQuantumOfIntegerLabels m) =
          LLFPB4_B5_modeFrequencies L m := by
        funext a
        rw [betheOccupationFrequency_quantumOfIntegerLabels]
        rfl
      rw [hfreq] at this
      exact this
    have hgt0 : g t0 = LLFPB4_B5_modeRoots L hL m hm t0 := by
      show LLFPB4_B5_modeRoots L hL m hm (max t0 (t0 / 2)) = _
      rw [max_eq_left (by linarith)]
    rw [hgt0, ← hκeq]
    exact hφlim
  exact fun t0 ht0 => (hat t0 ht0).continuousWithinAt

-- B4-0013-335
-- NEW (names proposed)
theorem LLFPB4_B5_root_displacement_pair_identity {N : ℕ}
    (L : ℝ) (hL : 0 < L) (m : Fin N → ℤ)
    (hm : Monotone m) (t : ℝ) (ht : 0 < t) :
    let k := LLFPB4_B5_modeRoots L hL m hm t
    let p := LLFPB4_B5_modeFrequencies L m
    L * ∑ a : Fin N, (k a - p a) ^ 2 =
      2 * ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => a < b),
        ((k b - k a) - (p b - p a)) *
          Real.arctan (t / (k b - k a)) := by
  intro k p
  have hres : ∀ a, L * (k a - p a) -
      2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (t / (k a - k b)) = 0 :=
    (LLFPB5_aux_E5P3_residual L hL m hm t ht).2
  have hskew : ∀ a b : Fin N, a ≠ b →
      Real.arctan (t / (k b - k a)) = -Real.arctan (t / (k a - k b)) := by
    intro a b _
    have e : k b - k a = -(k a - k b) := by ring
    rw [e, div_neg, Real.arctan_neg]
  have hpair := LLFPB4_B5_skew_kernel_pairing (fun a => k a - p a)
    (fun a b => Real.arctan (t / (k a - k b))) (fun a b hab => hskew a b hab)
  have h1 : L * ∑ a, (k a - p a) ^ 2 =
      2 * ∑ a, (k a - p a) * ∑ b ∈ Finset.univ.erase a, Real.arctan (t / (k a - k b)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : L * (k a - p a) = 2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (t / (k a - k b)) := by
      linarith [hres a]
    calc L * (k a - p a) ^ 2 = (k a - p a) * (L * (k a - p a)) := by ring
      _ = (k a - p a) * (2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (t / (k a - k b))) := by rw [e]
      _ = 2 * ((k a - p a) * ∑ b ∈ Finset.univ.erase a, Real.arctan (t / (k a - k b))) := by ring
  rw [h1]
  rw [hpair]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem LLFPB4_B5_root_displacement_sq_bound {N : ℕ}
    (L : ℝ) (hL : 0 < L) (m : Fin N → ℤ)
    (hm : Monotone m) (t : ℝ) (ht : 0 < t) :
    ∑ a : Fin N,
      (LLFPB4_B5_modeRoots L hL m hm t a -
        LLFPB4_B5_modeFrequencies L m a) ^ 2 ≤
      t * (N : ℝ) * ((N : ℝ) - 1) / L := by
  have hid := LLFPB4_B5_root_displacement_pair_identity L hL m hm t ht
  simp only at hid
  have hmono := (LLFPB5_aux_E5P3_residual L hL m hm t ht).1
  set k := LLFPB4_B5_modeRoots L hL m hm t with hk
  set p := LLFPB4_B5_modeFrequencies L m with hp
  have hpmono : Monotone p := monotone_bethe_integer_frequencies hL hm
  have hterm : ∀ a b : Fin N, a < b →
      ((k b - k a) - (p b - p a)) * Real.arctan (t / (k b - k a)) ≤ t := by
    intro a b hab
    have hd : 0 < k b - k a := sub_pos.2 (hmono hab)
    have he : 0 ≤ p b - p a := sub_nonneg.2 (hpmono hab.le)
    have hX0 : 0 ≤ Real.arctan (t / (k b - k a)) := Real.arctan_nonneg.2 (div_nonneg ht.le hd.le)
    have hX1 : Real.arctan (t / (k b - k a)) ≤ t / (k b - k a) :=
      Real.arctan_le_self (div_nonneg ht.le hd.le)
    by_cases hc : (k b - k a) - (p b - p a) ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hc hX0).trans ht.le
    · have hc := not_le.1 hc
      calc ((k b - k a) - (p b - p a)) * Real.arctan (t / (k b - k a))
          ≤ (k b - k a) * Real.arctan (t / (k b - k a)) :=
            mul_le_mul_of_nonneg_right (by linarith) hX0
        _ ≤ (k b - k a) * (t / (k b - k a)) := mul_le_mul_of_nonneg_left hX1 hd.le
        _ = t := mul_div_cancel₀ _ hd.ne'
  have hsum : ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => a < b),
      ((k b - k a) - (p b - p a)) * Real.arctan (t / (k b - k a)) ≤
      ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => a < b), t :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb =>
      hterm a b (Finset.mem_filter.1 hb).2
  have hcount : ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => a < b), t =
      t * ((N : ℝ) * ((N : ℝ) - 1) / 2) := by
    rw [← LLFPB4_B5_unordered_pair_count N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    simp
  rw [le_div_iff₀ hL]
  nlinarith [hid, hsum, hcount]

-- B4-0013-337
-- NEW (name proposed)
noncomputable def LLFPB4_B5_gapConstant (L : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (L * ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12) *
    (N : ℝ) * ((N : ℝ) - 1))

-- NEW (names proposed)
-- AUX-BEGIN LLFPB4_B5_scaled_gap_rank_bound
theorem LLFPB5_aux_E5P3_gap_identity {N : ℕ} (L : ℝ) (hL : 0 < L) (m : Fin N → ℤ)
    (hm : Monotone m) (t : ℝ) (ht : 0 < t) :
    L * ∑ a : Fin N, LiebLiniger.FixedPeriod.centeredCollisionDirection a *
        (LLFPB4_B5_modeRoots L hL m hm t a - LLFPB4_B5_modeFrequencies L m a) =
      2 * ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => a < b),
        (((b.val : ℝ) - (a.val : ℝ)) *
          Real.arctan (t / (LLFPB4_B5_modeRoots L hL m hm t b - LLFPB4_B5_modeRoots L hL m hm t a))) := by
  have hres : ∀ a, L * (LLFPB4_B5_modeRoots L hL m hm t a - LLFPB4_B5_modeFrequencies L m a) -
      2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (t / (LLFPB4_B5_modeRoots L hL m hm t a -
        LLFPB4_B5_modeRoots L hL m hm t b)) = 0 :=
    (LLFPB5_aux_E5P3_residual L hL m hm t ht).2
  set k := LLFPB4_B5_modeRoots L hL m hm t with hk
  set p := LLFPB4_B5_modeFrequencies L m with hp
  have hskew : ∀ a b : Fin N, a ≠ b →
      Real.arctan (t / (k b - k a)) = -Real.arctan (t / (k a - k b)) := by
    intro a b _
    have e : k b - k a = -(k a - k b) := by ring
    rw [e, div_neg, Real.arctan_neg]
  have hpair := LLFPB4_B5_skew_kernel_pairing (fun a => LiebLiniger.FixedPeriod.centeredCollisionDirection a)
    (fun a b => Real.arctan (t / (k a - k b))) (fun a b hab => hskew a b hab)
  have h1 : L * ∑ a : Fin N, LiebLiniger.FixedPeriod.centeredCollisionDirection a * (k a - p a) =
      2 * ∑ a, LiebLiniger.FixedPeriod.centeredCollisionDirection a *
        ∑ b ∈ Finset.univ.erase a, Real.arctan (t / (k a - k b)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : L * (k a - p a) = 2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (t / (k a - k b)) := by
      linarith [hres a]
    calc L * (LiebLiniger.FixedPeriod.centeredCollisionDirection a * (k a - p a))
        = LiebLiniger.FixedPeriod.centeredCollisionDirection a * (L * (k a - p a)) := by ring
      _ = LiebLiniger.FixedPeriod.centeredCollisionDirection a *
          (2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (t / (k a - k b))) := by rw [e]
      _ = 2 * (LiebLiniger.FixedPeriod.centeredCollisionDirection a *
          ∑ b ∈ Finset.univ.erase a, Real.arctan (t / (k a - k b))) := by ring
  rw [h1, hpair]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [LiebLiniger.FixedPeriod.centeredCollisionDirection]
  ring

theorem LLFPB5_aux_E5P3_le_two_arctan (x : ℝ) (hx : 0 ≤ x) (h : Real.arctan x ≤ 1 / 2) :
    x ≤ 2 * Real.arctan x := by
  have hy0 : 0 ≤ Real.arctan x := Real.arctan_nonneg.2 hx
  have htan : Real.tan (Real.arctan x) = x := Real.tan_arctan x
  have hcos : 7 / 8 ≤ Real.cos (Real.arctan x) := by
    have := Real.one_sub_sq_div_two_le_cos (x := Real.arctan x)
    nlinarith
  have hsin : Real.sin (Real.arctan x) ≤ Real.arctan x := Real.sin_le hy0
  have hcpos : 0 < Real.cos (Real.arctan x) := by linarith
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hcpos.ne'] at htan
  nlinarith

theorem LLFPB5_aux_E5P3_rank_sum_bound {N : ℕ} (hN : 2 ≤ N) (L : ℝ) (hL : 0 < L)
    (m : Fin N → ℤ) (hm : Monotone m) (t : ℝ) (ht : 0 < t) :
    2 * ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => a < b),
        (((b.val : ℝ) - (a.val : ℝ)) *
          Real.arctan (t / (LLFPB4_B5_modeRoots L hL m hm t b - LLFPB4_B5_modeRoots L hL m hm t a))) ≤
      LLFPB4_B5_gapConstant L N * Real.sqrt t := by
  have hid := LLFPB5_aux_E5P3_gap_identity L hL m hm t ht
  have hmono := (LLFPB5_aux_E5P3_residual L hL m hm t ht).1
  have hw2 := LLFPB4_B5_root_displacement_sq_bound L hL m hm t ht
  have hc2 := LLFPB4_B5_centered_rank_sq_sum N
  set k := LLFPB4_B5_modeRoots L hL m hm t with hk
  set p := LLFPB4_B5_modeFrequencies L m with hp
  set S := 2 * ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b => a < b),
        (((b.val : ℝ) - (a.val : ℝ)) * Real.arctan (t / (k b - k a))) with hS
  have hSnn : 0 ≤ S := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b hb => ?_)
    have hab : a < b := (Finset.mem_filter.1 hb).2
    have h1 : (0 : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) := by
      have : (a.val : ℝ) < b.val := by exact_mod_cast hab
      linarith
    have h2 : 0 ≤ Real.arctan (t / (k b - k a)) :=
      Real.arctan_nonneg.2 (div_nonneg ht.le (sub_nonneg.2 (hmono hab).le))
    exact mul_nonneg h1 h2
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set C : ℝ := (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 with hC
  have hC0 : 0 ≤ C := by rw [hC]; apply div_nonneg _ (by norm_num); apply mul_nonneg <;> nlinarith
  set R : ℝ := L * C * (N : ℝ) * ((N : ℝ) - 1) with hR
  have hR0 : 0 ≤ R := by
    rw [hR]
    have : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
    positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a : Fin N => LiebLiniger.FixedPeriod.centeredCollisionDirection a) (fun a => k a - p a)
  have hsq : S ^ 2 ≤ R * t := by
    have hW : ∑ a : Fin N, (k a - p a) ^ 2 ≤ t * (N : ℝ) * ((N : ℝ) - 1) / L := hw2
    calc S ^ 2 = L ^ 2 * (∑ a : Fin N, LiebLiniger.FixedPeriod.centeredCollisionDirection a * (k a - p a)) ^ 2 := by
          rw [← hid]; ring
      _ ≤ L ^ 2 * ((∑ a : Fin N, LiebLiniger.FixedPeriod.centeredCollisionDirection a ^ 2) *
            ∑ a : Fin N, (k a - p a) ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg L)
      _ ≤ L ^ 2 * (C * (t * (N : ℝ) * ((N : ℝ) - 1) / L)) := by
          rw [hc2]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hC0) (sq_nonneg L)
      _ = R * t := by rw [hR]; field_simp
  have hG : LLFPB4_B5_gapConstant L N = Real.sqrt R := rfl
  have hGs : (LLFPB4_B5_gapConstant L N * Real.sqrt t) ^ 2 = R * t := by
    rw [hG, mul_pow, Real.sq_sqrt hR0, Real.sq_sqrt ht.le]
  exact (abs_le_of_sq_le_sq' (by rw [hGs]; exact hsq)
    (by rw [hG]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
-- AUX-END
theorem LLFPB4_B5_scaled_gap_rank_bound {N : ℕ}
    (hN : 2 ≤ N) (L : ℝ) (hL : 0 < L)
    (m : Fin N → ℤ) (hm : Monotone m)
    (t : ℝ) (ht : 0 < t)
    (hsmall : LLFPB4_B5_gapConstant L N * Real.sqrt t ≤ 1)
    (a b : Fin N) (hab : a < b) :
    t / (LLFPB4_B5_modeRoots L hL m hm t b -
      LLFPB4_B5_modeRoots L hL m hm t a) ≤
      (LLFPB4_B5_gapConstant L N * Real.sqrt t) /
        ((b.val : ℝ) - (a.val : ℝ)) := by
  have hS := LLFPB5_aux_E5P3_rank_sum_bound hN L hL m hm t ht
  have hmono := (LLFPB5_aux_E5P3_residual L hL m hm t ht).1
  set k := LLFPB4_B5_modeRoots L hL m hm t with hk
  set G := LLFPB4_B5_gapConstant L N with hG
  have hab' : (1 : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) := by
    have : a.val + 1 ≤ b.val := hab
    have : ((a.val + 1 : ℕ) : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hd : 0 < k b - k a := sub_pos.2 (hmono hab)
  have hX0 : 0 ≤ Real.arctan (t / (k b - k a)) := Real.arctan_nonneg.2 (div_nonneg ht.le hd.le)
  -- one term of the (nonnegative) double sum
  have hterm : ((b.val : ℝ) - (a.val : ℝ)) * Real.arctan (t / (k b - k a)) ≤
      ∑ a' : Fin N, ∑ b' ∈ Finset.univ.filter (fun b' => a' < b'),
        (((b'.val : ℝ) - (a'.val : ℝ)) * Real.arctan (t / (k b' - k a'))) := by
    have hnn : ∀ a' : Fin N, ∀ b' ∈ Finset.univ.filter (fun b' : Fin N => a' < b'),
        0 ≤ ((b'.val : ℝ) - (a'.val : ℝ)) * Real.arctan (t / (k b' - k a')) := by
      intro a' b' hb'
      have hab2 : a' < b' := (Finset.mem_filter.1 hb').2
      have h1 : (0 : ℝ) ≤ (b'.val : ℝ) - (a'.val : ℝ) := by
        have : (a'.val : ℝ) < b'.val := by exact_mod_cast hab2
        linarith
      exact mul_nonneg h1 (Real.arctan_nonneg.2
        (div_nonneg ht.le (sub_nonneg.2 (hmono hab2).le)))
    calc ((b.val : ℝ) - (a.val : ℝ)) * Real.arctan (t / (k b - k a))
        ≤ ∑ b' ∈ Finset.univ.filter (fun b' => a < b'),
          (((b'.val : ℝ) - (a.val : ℝ)) * Real.arctan (t / (k b' - k a))) :=
          Finset.single_le_sum (f := fun b' : Fin N =>
            (((b'.val : ℝ) - (a.val : ℝ)) * Real.arctan (t / (k b' - k a))))
            (fun b' hb' => hnn a b' hb') (Finset.mem_filter.2 ⟨Finset.mem_univ b, hab⟩)
      _ ≤ _ := Finset.single_le_sum (f := fun a' : Fin N => ∑ b' ∈ Finset.univ.filter (fun b' => a' < b'),
            (((b'.val : ℝ) - (a'.val : ℝ)) * Real.arctan (t / (k b' - k a'))))
            (fun a' _ => Finset.sum_nonneg (hnn a')) (Finset.mem_univ a)
  have h2 : 2 * (((b.val : ℝ) - (a.val : ℝ)) * Real.arctan (t / (k b - k a))) ≤ G * Real.sqrt t := by
    linarith
  have hhalf : Real.arctan (t / (k b - k a)) ≤ 1 / 2 := by
    nlinarith
  have hx := LLFPB5_aux_E5P3_le_two_arctan (t / (k b - k a)) (div_nonneg ht.le hd.le) hhalf
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < (b.val : ℝ) - (a.val : ℝ))]
  nlinarith

theorem LLFPB4_B5_scaled_gap_abs_bound {N : ℕ}
    (hN : 2 ≤ N) (L : ℝ) (hL : 0 < L)
    (m : Fin N → ℤ) (hm : Monotone m)
    (t : ℝ) (ht : 0 < t)
    (hsmall : LLFPB4_B5_gapConstant L N * Real.sqrt t ≤ 1)
    (a b : Fin N) (hab : a ≠ b) :
    |t / (LLFPB4_B5_modeRoots L hL m hm t b -
      LLFPB4_B5_modeRoots L hL m hm t a)| ≤
      LLFPB4_B5_gapConstant L N * Real.sqrt t := by
  have hGnn : 0 ≤ LLFPB4_B5_gapConstant L N * Real.sqrt t := by
    unfold LLFPB4_B5_gapConstant; positivity
  have hmono := (LLFPB5_aux_E5P3_residual L hL m hm t ht).1
  rcases lt_or_gt_of_ne hab with h | h
  · have h1 := LLFPB4_B5_scaled_gap_rank_bound hN L hL m hm t ht hsmall a b h
    have hd : 0 < LLFPB4_B5_modeRoots L hL m hm t b - LLFPB4_B5_modeRoots L hL m hm t a :=
      sub_pos.2 (hmono h)
    rw [abs_of_nonneg (div_nonneg ht.le hd.le)]
    refine h1.trans ?_
    have hab1 : (1 : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) := by
      have : a.val + 1 ≤ b.val := h
      have : ((a.val + 1 : ℕ) : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    exact div_le_self hGnn hab1
  · have h1 := LLFPB4_B5_scaled_gap_rank_bound hN L hL m hm t ht hsmall b a h
    have hd : 0 < LLFPB4_B5_modeRoots L hL m hm t a - LLFPB4_B5_modeRoots L hL m hm t b :=
      sub_pos.2 (hmono h)
    have e : t / (LLFPB4_B5_modeRoots L hL m hm t b - LLFPB4_B5_modeRoots L hL m hm t a) =
        -(t / (LLFPB4_B5_modeRoots L hL m hm t a - LLFPB4_B5_modeRoots L hL m hm t b)) := by
      rw [← div_neg, neg_sub]
    rw [e, abs_neg, abs_of_nonneg (div_nonneg ht.le hd.le)]
    refine h1.trans ?_
    have hab1 : (1 : ℝ) ≤ (a.val : ℝ) - (b.val : ℝ) := by
      have : b.val + 1 ≤ a.val := h
      have : ((b.val + 1 : ℕ) : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    exact div_le_self hGnn hab1

-- B4-0013-339
-- NEW (name proposed)
-- AUX-BEGIN LLFPB4_B5_plane_wave_difference_bound
theorem LLFPB5_aux_E5P3_exp_diff_le (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤ |α - β| := by
  have h1 : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ)) *
        (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := α - β)
-- AUX-END
theorem LLFPB4_B5_plane_wave_difference_bound {N : ℕ}
    (L : ℝ) (hL : 0 < L) (m : Fin N → ℤ)
    (hm : Monotone m) (t : ℝ) (ht : 0 < t)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ)
    (hx : ∀ a : Fin N, |x a| ≤ L / 2) :
    ‖Complex.exp (Complex.I *
        ∑ a : Fin N,
          (LLFPB4_B5_modeRoots L hL m hm t (σ a) : ℂ) * (x a : ℂ)) -
      Complex.exp (Complex.I *
        ∑ a : Fin N,
          (LLFPB4_B5_modeFrequencies L m (σ a) : ℂ) * (x a : ℂ))‖ ≤
      (1 / 2 : ℝ) *
        Real.sqrt (L * (N : ℝ) ^ 2 * ((N : ℝ) - 1)) *
          Real.sqrt t := by
  have hres := LLFPB4_B5_root_displacement_sq_bound L hL m hm t ht
  set k := LLFPB4_B5_modeRoots L hL m hm t with hk
  set p := LLFPB4_B5_modeFrequencies L m with hp
  have hcast : ∀ q : Fin N → ℝ, Complex.I * ∑ a : Fin N, (q (σ a) : ℂ) * (x a : ℂ) =
      Complex.I * ((∑ a : Fin N, q (σ a) * x a : ℝ) : ℂ) := by
    intro q
    push_cast
    rfl
  rw [hcast k, hcast p]
  refine (LLFPB5_aux_E5P3_exp_diff_le _ _).trans ?_
  set B : ℝ := (1 / 2 : ℝ) * Real.sqrt (L * (N : ℝ) ^ 2 * ((N : ℝ) - 1)) * Real.sqrt t with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hdiff : ∑ a : Fin N, k (σ a) * x a - ∑ a : Fin N, p (σ a) * x a =
      ∑ a : Fin N, (k (σ a) - p (σ a)) * x a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hdiff]
  -- |Σ (k-p)(σ a) x_a| ≤ (L/2) Σ |w a|
  have h1 : |∑ a : Fin N, (k (σ a) - p (σ a)) * x a| ≤
      (L / 2) * ∑ a : Fin N, |k a - p a| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∑ a : Fin N, |(k (σ a) - p (σ a)) * x a| ≤
        ∑ a : Fin N, (L / 2) * |k (σ a) - p (σ a)| := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [abs_mul]
      calc |k (σ a) - p (σ a)| * |x a| ≤ |k (σ a) - p (σ a)| * (L / 2) :=
            mul_le_mul_of_nonneg_left (hx a) (abs_nonneg _)
        _ = (L / 2) * |k (σ a) - p (σ a)| := by ring
    refine h2.trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp σ (fun a => |k a - p a|)
  have hcs : (∑ a : Fin N, |k a - p a|) ^ 2 ≤ (N : ℝ) * ∑ a : Fin N, (k a - p a) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun a => |k a - p a|)
    simpa [sq_abs] using this
  have hsq : (|∑ a : Fin N, (k (σ a) - p (σ a)) * x a|) ^ 2 ≤ B ^ 2 := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hrad : 0 ≤ L * (N : ℝ) ^ 2 * ((N : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · subst h0; simp
      · have : (1 : ℝ) ≤ N := by exact_mod_cast hpos
        have : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
        positivity
    have hB2 : B ^ 2 = (1 / 4 : ℝ) * (L * (N : ℝ) ^ 2 * ((N : ℝ) - 1)) * t := by
      rw [hB, mul_pow, mul_pow, Real.sq_sqrt hrad, Real.sq_sqrt ht.le]; ring
    calc (|∑ a : Fin N, (k (σ a) - p (σ a)) * x a|) ^ 2
        ≤ ((L / 2) * ∑ a : Fin N, |k a - p a|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (L / 2) ^ 2 * (∑ a : Fin N, |k a - p a|) ^ 2 := by ring
      _ ≤ (L / 2) ^ 2 * ((N : ℝ) * ∑ a : Fin N, (k a - p a) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ (L / 2) ^ 2 * ((N : ℝ) * (t * (N : ℝ) * ((N : ℝ) - 1) / L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hres hN0) (sq_nonneg _)
      _ = B ^ 2 := by rw [hB2]; field_simp; ring
  have := abs_le_of_sq_le_sq hsq hB0
  rwa [abs_abs] at this

end LiebLiniger.FixedPeriod.Quantum
