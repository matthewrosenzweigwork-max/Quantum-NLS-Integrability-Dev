import Mathlib
import NlsGge.Probability.ReverseMartingaleCore

/-!
# Lévy's downward theorem (reverse martingale convergence), helper (CP7 PB-07 plan A-E)

For a decreasing sequence `𝓔 n ≤ mΩ` of sub-σ-algebras of a probability space and `Z ∈ L¹`,
`P[Z | 𝓔 n] → P[Z | ⨅ n, 𝓔 n]` almost everywhere and in `L¹`.

Route.  Horizon `M` is handled by the reversed filtration of `ReverseMartingaleCore`.  The infinite
horizon needs no monotonicity of the reversed upcrossing counts: forward crossing *patterns* of
`n ↦ P[Z|𝓔 n]` inside `[0, M]` form an increasing family of events `A_{K,M}` (in `M`), and each
is contained in `{K ≤ reversed upcrossings of -Y^M}`, whose probability is at most `C/K` by Doob's
inequality and Markov.  The union over `M` therefore has probability at most `C/K`.  No `sorry`.
-/
set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace NlsGge.Probability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The negated reversed conditional expectations, as a process on `ℕ` for horizon `M`. -/
noncomputable def revNeg {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (M : ℕ) : ℕ → Ω → ℝ :=
  fun k ω => -(condExp (reverseFiltration 𝓔 h𝓔 hdec M k) P Z ω)

lemma revNeg_martingale {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (M : ℕ) :
    Martingale (revNeg (P := P) 𝓔 h𝓔 hdec Z M) (reverseFiltration 𝓔 h𝓔 hdec M) P :=
  (reverse_condExp_martingale (P := P) 𝓔 h𝓔 hdec Z M).neg

/-- Doob's bound for the negated reversed process on the horizon `M + 1`. -/
lemma revNeg_expect_bound {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (a b : ℝ) (hab : a < b) (M : ℕ) :
    ∫ ω, ((upcrossingsBefore (-b) (-a) (revNeg (P := P) 𝓔 h𝓔 hdec Z M) (M + 1) ω : ℕ) : ℝ) ∂P
      ≤ (∫ ω, ‖Z ω‖ ∂P + |b|) / (b - a) := by
  set W := revNeg (P := P) 𝓔 h𝓔 hdec Z M with hW
  have hmart := revNeg_martingale (P := P) 𝓔 h𝓔 hdec Z M
  have hD := hmart.submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part (-b) (-a) (M + 1)
  have hfi : Integrable (condExp (reverseFiltration 𝓔 h𝓔 hdec M (M + 1)) P Z) P := integrable_condExp
  have hWi : Integrable (W (M + 1)) P := hfi.neg
  have hpos_int : Integrable (fun ω => (W (M + 1) ω - -b)⁺) P :=
    (hWi.sub (integrable_const (-b))).pos_part
  have hbound : ∀ ω, (W (M + 1) ω - -b)⁺ ≤ ‖W (M + 1) ω‖ + |b| := fun ω => by
    apply max_le
    · have h1 := le_abs_self (W (M + 1) ω)
      have h2 := Real.norm_eq_abs (W (M + 1) ω)
      have h3 := le_abs_self b
      linarith
    · positivity
  have hI : ∫ ω, (W (M + 1) ω - -b)⁺ ∂P ≤ ∫ ω, ‖W (M + 1) ω‖ ∂P + |b| := by
    have hint2 : Integrable (fun ω => ‖W (M + 1) ω‖ + |b|) P := hWi.norm.add (integrable_const |b|)
    have hmono : ∫ ω, (W (M + 1) ω - -b)⁺ ∂P ≤ ∫ ω, (‖W (M + 1) ω‖ + |b|) ∂P :=
      integral_mono hpos_int hint2 hbound
    rw [integral_add hWi.norm (integrable_const |b|)] at hmono
    simpa using hmono
  have hnorm : ∀ ω, ‖W (M + 1) ω‖ = ‖condExp (reverseFiltration 𝓔 h𝓔 hdec M (M + 1)) P Z ω‖ :=
    fun ω => by simp [hW, revNeg]
  have hL1 : ∫ ω, ‖W (M + 1) ω‖ ∂P ≤ ∫ ω, ‖Z ω‖ ∂P := by
    simp_rw [hnorm]
    exact reverse_L1_bound (P := P) 𝓔 h𝓔 hdec Z M (M + 1)
  have hba : 0 < -a - -b := by linarith
  rw [le_div_iff₀ (sub_pos.2 hab), mul_comm]
  have : (-a - -b) = b - a := by ring
  rw [this] at hD
  linarith

/-! ### Crossing patterns and Mathlib's greedy upcrossing count -/

/-- A pattern of `K` upcrossings `s i < t i < s (i+1)` of `[a, b]` inside the horizon `N` forces
`K ≤ upcrossingsBefore a b g N`. -/
lemma pattern_le_upcrossingsBefore {a b : ℝ} (hab : a < b) {g : ℕ → Ω → ℝ} {N K : ℕ} {ω : Ω}
    (s t : ℕ → ℕ)
    (hst : ∀ i < K, s i < t i ∧ g (s i) ω ≤ a ∧ b ≤ g (t i) ω ∧ t i < N)
    (hts : ∀ i, i + 1 < K → t i < s (i + 1)) :
    K ≤ upcrossingsBefore a b g N ω := by
  have key : ∀ i < K, upperCrossingTime a b g N (i + 1) ω ≤ t i := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨h1, h2, h3, h4⟩ := hst 0 hi
      have hlow : lowerCrossingTime a b g N 0 ω ≤ s 0 := by
        simp only [lowerCrossingTime_zero]
        exact hittingBtwn_le_of_mem (Nat.zero_le _) (by omega) (by exact h2)
      rw [upperCrossingTime_succ_eq]
      exact hittingBtwn_le_of_mem (hlow.trans h1.le) (by omega) (by exact h3)
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2, h3, h4⟩ := hst (i + 1) hi
      have hprev : upperCrossingTime a b g N (i + 1) ω ≤ t i := ih (by omega)
      have hlow : lowerCrossingTime a b g N (i + 1) ω ≤ s (i + 1) := by
        unfold lowerCrossingTime
        exact hittingBtwn_le_of_mem (hprev.trans (hts i hi).le) (by omega) (by exact h2)
      rw [upperCrossingTime_succ_eq]
      exact hittingBtwn_le_of_mem (hlow.trans h1.le) (by omega) (by exact h3)
  rcases Nat.eq_zero_or_pos K with hK | hK
  · omega
  · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have hk := key k (by omega)
    have hlt : upperCrossingTime a b g N (k + 1) ω < N :=
      lt_of_le_of_lt hk (hst k (by omega)).2.2.2
    exact le_csSup (upperCrossingTime_lt_bddAbove hab) hlt

/-! ### Forward patterns of `n ↦ P[Z|𝓔 n]` and the reversed count -/

/-- Forward crossing patterns (`≤ a` at `n i`, then `≥ b` at `m i`, increasing in `i`)
inside the index window `[0, M]`. -/
def PatEvent (X : ℕ → Ω → ℝ) (a b : ℝ) (K M : ℕ) : Set Ω :=
  {ω | ∃ n m : ℕ → ℕ, (∀ i < K, n i < m i ∧ m i ≤ M ∧ X (n i) ω ≤ a ∧ b ≤ X (m i) ω) ∧
    ∀ i, i + 1 < K → m i < n (i + 1)}

lemma patEvent_mono (X : ℕ → Ω → ℝ) (a b : ℝ) (K : ℕ) : Monotone (PatEvent X a b K) := by
  intro M M' hMM' ω hω
  obtain ⟨n, m, h1, h2⟩ := hω
  exact ⟨n, m, fun i hi => ⟨(h1 i hi).1, (h1 i hi).2.1.trans hMM', (h1 i hi).2.2⟩, h2⟩

lemma revNeg_apply {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (M k : ℕ) (hk : k ≤ M) (ω : Ω) :
    revNeg (P := P) 𝓔 h𝓔 hdec Z M k ω = -(condExp (𝓔 (M - k)) P Z ω) := by
  simp [revNeg, reverseFiltration_seq, min_eq_left hk]

lemma patEvent_subset {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (a b : ℝ) (hab : a < b) (K M : ℕ) :
    PatEvent (fun n => condExp (𝓔 n) P Z) a b K M ⊆
      {ω | K ≤ upcrossingsBefore (-b) (-a) (revNeg (P := P) 𝓔 h𝓔 hdec Z M) (M + 1) ω} := by
  intro ω hω
  obtain ⟨n, m, h1, h2⟩ := hω
  refine pattern_le_upcrossingsBefore (a := -b) (b := -a) (by linarith) (K := K)
    (fun j => M - m (K - 1 - j)) (fun j => M - n (K - 1 - j)) ?_ ?_
  · intro j hj
    have hi : K - 1 - j < K := by omega
    obtain ⟨hnm, hmM, hna, hbm⟩ := h1 (K - 1 - j) hi
    refine ⟨by omega, ?_, ?_, by omega⟩
    · rw [revNeg_apply 𝓔 h𝓔 hdec Z M _ (by omega)]
      rw [show M - (M - m (K - 1 - j)) = m (K - 1 - j) by omega]
      linarith
    · rw [revNeg_apply 𝓔 h𝓔 hdec Z M _ (by omega)]
      rw [show M - (M - n (K - 1 - j)) = n (K - 1 - j) by omega]
      linarith
  · intro j hj
    have hi : K - 1 - j < K := by omega
    obtain ⟨hnm, hmM, hna, hbm⟩ := h1 (K - 1 - j) hi
    have hi' : K - 1 - (j + 1) + 1 < K := by omega
    have h3 := h2 (K - 1 - (j + 1)) hi'
    rw [show K - 1 - (j + 1) + 1 = K - 1 - j by omega] at h3
    show M - n (K - 1 - j) < M - m (K - 1 - (j + 1))
    omega

/-! ### The probability of long patterns -/

lemma patEvent_measure_le {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (a b : ℝ) (hab : a < b) (K M : ℕ) (hK : 1 ≤ K) :
    P (PatEvent (fun n => condExp (𝓔 n) P Z) a b K M) ≤
      ENNReal.ofReal ((∫ ω, ‖Z ω‖ ∂P + |b|) / (b - a) / K) := by
  set W := revNeg (P := P) 𝓔 h𝓔 hdec Z M with hW
  have hmart := revNeg_martingale (P := P) 𝓔 h𝓔 hdec Z M
  have hint : Integrable (fun ω => ((upcrossingsBefore (-b) (-a) W (M + 1) ω : ℕ) : ℝ)) P :=
    hmart.stronglyAdapted.integrable_upcrossingsBefore (by linarith)
  have hnn : 0 ≤ᵐ[P] (fun ω => ((upcrossingsBefore (-b) (-a) W (M + 1) ω : ℕ) : ℝ)) :=
    Eventually.of_forall fun ω => Nat.cast_nonneg _
  have hmk := mul_meas_ge_le_integral_of_nonneg hnn hint (K : ℝ)
  have hexp := revNeg_expect_bound (P := P) 𝓔 h𝓔 hdec Z a b hab M
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hset : {ω | (K : ℝ) ≤ ((upcrossingsBefore (-b) (-a) W (M + 1) ω : ℕ) : ℝ)} =
      {ω | K ≤ upcrossingsBefore (-b) (-a) W (M + 1) ω} := by
    ext ω; simp
  have hreal : P.real {ω | K ≤ upcrossingsBefore (-b) (-a) W (M + 1) ω} ≤
      (∫ ω, ‖Z ω‖ ∂P + |b|) / (b - a) / K := by
    rw [hset] at hmk
    rw [le_div_iff₀ hKpos]
    nlinarith [hmk, hexp]
  calc P (PatEvent (fun n => condExp (𝓔 n) P Z) a b K M)
      ≤ P {ω | K ≤ upcrossingsBefore (-b) (-a) W (M + 1) ω} :=
        measure_mono (patEvent_subset 𝓔 h𝓔 hdec Z a b hab K M)
    _ = ENNReal.ofReal (P.real {ω | K ≤ upcrossingsBefore (-b) (-a) W (M + 1) ω}) :=
        (ofReal_measureReal (measure_ne_top P _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

lemma patUnion_measure_le {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (a b : ℝ) (hab : a < b) (K : ℕ) (hK : 1 ≤ K) :
    P (⋃ M, PatEvent (fun n => condExp (𝓔 n) P Z) a b K M) ≤
      ENNReal.ofReal ((∫ ω, ‖Z ω‖ ∂P + |b|) / (b - a) / K) := by
  rw [(patEvent_mono (fun n => condExp (𝓔 n) P Z) a b K).measure_iUnion]
  exact iSup_le fun M => patEvent_measure_le 𝓔 h𝓔 hdec Z a b hab K M hK

lemma ae_no_pattern {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (a b : ℝ) (hab : a < b) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ M, ω ∉ PatEvent (fun n => condExp (𝓔 n) P Z) a b K M := by
  set C : ℝ := (∫ ω, ‖Z ω‖ ∂P + |b|) / (b - a) with hC
  have hB : P (⋂ K : ℕ, ⋃ M, PatEvent (fun n => condExp (𝓔 n) P Z) a b (K + 1) M) = 0 := by
    have hle : ∀ K : ℕ, P (⋂ K : ℕ, ⋃ M, PatEvent (fun n => condExp (𝓔 n) P Z) a b (K + 1) M) ≤
        ENNReal.ofReal (C / ((K + 1 : ℕ) : ℝ)) := fun K =>
      (measure_mono (Set.iInter_subset _ K)).trans
        (patUnion_measure_le 𝓔 h𝓔 hdec Z a b hab (K + 1) (by omega))
    have ht : Tendsto (fun K : ℕ => ENNReal.ofReal (C / ((K + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun K : ℕ => C / ((K + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
      simpa using ENNReal.tendsto_ofReal h0
    exact le_antisymm (ge_of_tendsto' ht hle) zero_le
  have := (measure_eq_zero_iff_ae_notMem.1 hB)
  filter_upwards [this] with ω hω
  simp only [Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hω
  obtain ⟨K, hK⟩ := hω
  exact ⟨K + 1, hK⟩

/-! ### Almost-sure convergence -/

/-- Deterministic criterion: bounded `liminf` and no pair of rationals visited infinitely often
below and above implies convergence. -/
lemma tendsto_of_no_frequently {u : ℕ → ℝ}
    (h1 : liminf (fun n => (‖u n‖₊ : ℝ≥0∞)) atTop < ∞)
    (h2 : ∀ a b : ℚ, a < b → ¬((∃ᶠ n in atTop, u n < a) ∧ ∃ᶠ n in atTop, (b : ℝ) < u n)) :
    ∃ c, Tendsto u atTop (𝓝 c) := by
  by_cases h : IsBoundedUnder (· ≤ ·) atTop fun n => |u n|
  · rw [isBoundedUnder_le_abs] at h
    refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_ h.1 h.2
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact h2 a b (Rat.cast_lt.1 hab)
  · obtain ⟨a, b, hab, ha, hb⟩ := ENNReal.exists_upcrossings_of_not_bounded_under h1.ne h
    exact absurd ⟨ha, hb⟩ (h2 a b hab)

/-- Frequent visits below `a` and above `b` give crossing patterns of every length. -/
lemma pattern_of_frequently {u : ℕ → ℝ} {a b : ℝ} (h1 : ∃ᶠ n in atTop, u n < a)
    (h2 : ∃ᶠ n in atTop, b < u n) (K : ℕ) :
    ∃ (M : ℕ) (n m : ℕ → ℕ), (∀ i < K, n i < m i ∧ m i ≤ M ∧ u (n i) ≤ a ∧ b ≤ u (m i)) ∧
      ∀ i, i + 1 < K → m i < n (i + 1) := by
  have h1' : ∀ L : ℕ, ∃ n, L ≤ n ∧ u n < a := fun L => frequently_atTop.1 h1 L
  have h2' : ∀ L : ℕ, ∃ n, L ≤ n ∧ b < u n := fun L => frequently_atTop.1 h2 L
  choose p1 hp1 using h1'
  choose p2 hp2 using h2'
  let nseq : ℕ → ℕ := fun i => Nat.rec (p1 0) (fun _ prev => p1 (p2 (prev + 1) + 1)) i
  have hn0 : nseq 0 = p1 0 := rfl
  have hns : ∀ i, nseq (i + 1) = p1 (p2 (nseq i + 1) + 1) := fun i => rfl
  let mseq : ℕ → ℕ := fun i => p2 (nseq i + 1)
  have hnm : ∀ i, nseq i < mseq i := fun i => Nat.lt_of_succ_le (hp2 (nseq i + 1)).1
  have hmn : ∀ i, mseq i < nseq (i + 1) := fun i => by
    rw [hns]; exact Nat.lt_of_succ_le (hp1 _).1
  have hmono : StrictMono mseq := strictMono_nat_of_lt_succ fun i => (hmn i).trans (hnm (i + 1))
  refine ⟨mseq K, nseq, mseq, ?_, fun i _ => hmn i⟩
  intro i hi
  refine ⟨hnm i, hmono.monotone hi.le, ?_, ?_⟩
  · have : u (nseq i) < a := by
      cases i with
      | zero => rw [hn0]; exact (hp1 0).2
      | succ j => rw [hns]; exact (hp1 _).2
    exact this.le
  · exact (hp2 (nseq i + 1)).2.le

lemma ae_exists_tendsto_condExp {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (hZ : Integrable Z P) :
    ∀ᵐ ω ∂P, ∃ c, Tendsto (fun n => condExp (𝓔 n) P Z ω) atTop (𝓝 c) := by
  have hpat : ∀ᵐ ω ∂P, ∀ a b : ℚ, a < b → ∃ K : ℕ, ∀ M,
      ω ∉ PatEvent (fun n => condExp (𝓔 n) P Z) (a : ℝ) (b : ℝ) K M := by
    simp only [ae_all_iff, eventually_imp_distrib_left]
    intro a b hab
    exact ae_no_pattern 𝓔 h𝓔 hdec Z a b (Rat.cast_lt.2 hab)
  have hfin : eLpNorm Z 1 P ≠ ⊤ := (memLp_one_iff_integrable.2 hZ).eLpNorm_lt_top.ne
  have hbdd : ∀ n, eLpNorm (condExp (𝓔 n) P Z) 1 P ≤ ((eLpNorm Z 1 P).toNNReal : ℝ≥0∞) := fun n => by
    rw [ENNReal.coe_toNNReal hfin]
    exact eLpNorm_one_condExp_le_eLpNorm Z
  filter_upwards [hpat, ae_bdd_liminf_atTop_of_eLpNorm_bdd one_ne_zero hbdd] with ω h1 h2
  refine tendsto_of_no_frequently h2 ?_
  intro a b hab ⟨ha, hb⟩
  obtain ⟨K, hK⟩ := h1 a b hab
  obtain ⟨M, n, m, hnm, hmn⟩ := pattern_of_frequently ha hb K
  exact hK M ⟨n, m, hnm, hmn⟩

/-! ### The canonical limit and its measurability -/

section Limit

variable {α : Type*}

/-- A canonical (measurably defined) limit of a real sequence of functions: it equals the limit
wherever the sequence converges. -/
noncomputable def limitFn (X : ℕ → α → ℝ) : α → ℝ := fun ω =>
  (limsup (fun n => ENNReal.ofReal (X n ω)) atTop).toReal -
    (limsup (fun n => ENNReal.ofReal (-(X n ω))) atTop).toReal

lemma limitFn_eq_of_tendsto {X : ℕ → α → ℝ} {ω : α} {c : ℝ}
    (h : Tendsto (fun n => X n ω) atTop (𝓝 c)) : limitFn X ω = c := by
  unfold limitFn
  have h1 : limsup (fun n => ENNReal.ofReal (X n ω)) atTop = ENNReal.ofReal c :=
    (ENNReal.tendsto_ofReal h).limsup_eq
  have h2 : limsup (fun n => ENNReal.ofReal (-(X n ω))) atTop = ENNReal.ofReal (-c) :=
    (ENNReal.tendsto_ofReal h.neg).limsup_eq
  rw [h1, h2, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total 0 c with hc | hc
  · rw [max_eq_left hc, max_eq_right (by linarith)]; ring
  · rw [max_eq_right hc, max_eq_left (by linarith)]; ring

lemma measurable_limitFn [m : MeasurableSpace α] (X : ℕ → α → ℝ) (r : ℕ)
    (hX : ∀ n, r ≤ n → Measurable (X n)) : Measurable (limitFn X) := by
  have e1 : ∀ ω, limsup (fun n => ENNReal.ofReal (X n ω)) atTop =
      limsup (fun n => ENNReal.ofReal (X (n + r) ω)) atTop := fun ω =>
    (limsup_nat_add (fun n => ENNReal.ofReal (X n ω)) r).symm
  have e2 : ∀ ω, limsup (fun n => ENNReal.ofReal (-(X n ω))) atTop =
      limsup (fun n => ENNReal.ofReal (-(X (n + r) ω))) atTop := fun ω =>
    (limsup_nat_add (fun n => ENNReal.ofReal (-(X n ω))) r).symm
  have hm1 : Measurable fun ω => limsup (fun n => ENNReal.ofReal (X (n + r) ω)) atTop :=
    Measurable.limsup fun n => (hX (n + r) (by omega)).ennreal_ofReal
  have hm2 : Measurable fun ω => limsup (fun n => ENNReal.ofReal (-(X (n + r) ω))) atTop :=
    Measurable.limsup fun n => (hX (n + r) (by omega)).neg.ennreal_ofReal
  have : limitFn X = fun ω =>
      (limsup (fun n => ENNReal.ofReal (X (n + r) ω)) atTop).toReal -
        (limsup (fun n => ENNReal.ofReal (-(X (n + r) ω))) atTop).toReal := by
    funext ω; unfold limitFn; rw [e1, e2]
  rw [this]
  exact hm1.ennreal_toReal.sub hm2.ennreal_toReal

end Limit

/-! ### Lévy's downward theorem -/

/-- **Lévy's downward theorem.**  For a decreasing sequence of sub-σ-algebras `𝓔 n ≤ mΩ` of a
probability space and `Z ∈ L¹(P)`, `P[Z | 𝓔 n] → P[Z | ⨅ n, 𝓔 n]` almost everywhere and in `L¹`. -/
theorem levy_downward {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (hZ : Integrable Z P) :
    (∀ᵐ ω ∂P, Tendsto (fun n => condExp (𝓔 n) P Z ω) atTop
        (𝓝 (condExp (⨅ n, 𝓔 n) P Z ω))) ∧
      Tendsto (fun n => eLpNorm (condExp (𝓔 n) P Z - condExp (⨅ n, 𝓔 n) P Z) 1 P) atTop (𝓝 0) := by
  have hanti : Antitone 𝓔 := antitone_nat_of_succ_le hdec
  have hmInf : (⨅ n, 𝓔 n) ≤ mΩ := (iInf_le _ 0).trans (h𝓔 0)
  set X : ℕ → Ω → ℝ := fun n => condExp (𝓔 n) P Z with hX
  set Y : Ω → ℝ := limitFn X with hY
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [ae_exists_tendsto_condExp 𝓔 h𝓔 hdec Z hZ] with ω ⟨c, hc⟩
    rw [hY, limitFn_eq_of_tendsto hc]; exact hc
  have hUI : UniformIntegrable X 1 P := hZ.uniformIntegrable_condExp h𝓔
  have hYint : Integrable Y P := hUI.integrable_of_ae_tendsto hae
  have hXmeas : ∀ n, AEStronglyMeasurable (X n) P := fun n =>
    (stronglyMeasurable_condExp.mono (h𝓔 n)).aestronglyMeasurable
  have hL1 : Tendsto (fun n => eLpNorm (X n - Y) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hXmeas
      (memLp_one_iff_integrable.2 hYint) hUI.1 hae
  -- measurability of `Y` with respect to the intersection
  have hYr : ∀ r, @Measurable Ω ℝ (𝓔 r) _ Y := fun r =>
    @measurable_limitFn Ω (𝓔 r) X r fun n hn =>
      (stronglyMeasurable_condExp (m := 𝓔 n) (μ := P) (f := Z)).measurable.mono (hanti hn) le_rfl
  have hYm : @Measurable Ω ℝ (⨅ n, 𝓔 n) _ Y := by
    intro t ht
    exact MeasurableSpace.measurableSet_iInf.2 fun r => hYr r ht
  -- identification of the limit
  have hint_eq : ∀ s : Set Ω, MeasurableSet[⨅ n, 𝓔 n] s → ∫ ω in s, Y ω ∂P = ∫ ω in s, Z ω ∂P := by
    intro s hs
    have hsn : ∀ n, MeasurableSet[𝓔 n] s := fun n => MeasurableSpace.measurableSet_iInf.1 hs n
    have hlim : Tendsto (fun n => ∫ ω in s, X n ω ∂P) atTop (𝓝 (∫ ω in s, Y ω ∂P)) := by
      exact tendsto_setIntegral_of_L1' Y (Eventually.of_forall fun n => integrable_condExp) hL1 s
    have hconst : ∀ n, ∫ ω in s, X n ω ∂P = ∫ ω in s, Z ω ∂P := fun n =>
      setIntegral_condExp (h𝓔 n) hZ (hsn n)
    simp_rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hYeq : Y =ᵐ[P] condExp (⨅ n, 𝓔 n) P Z :=
    ae_eq_condExp_of_forall_setIntegral_eq hmInf hZ (fun s _ _ => hYint.integrableOn)
      (fun s hs _ => hint_eq s hs) hYm.stronglyMeasurable.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · filter_upwards [hae, hYeq] with ω h1 h2
    rw [← h2]; exact h1
  · refine hL1.congr fun n => ?_
    exact eLpNorm_congr_ae (Filter.EventuallyEq.sub Filter.EventuallyEq.rfl hYeq)

/-- The same theorem for an antitone family of sub-σ-algebras. -/
theorem levy_downward_of_antitone {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hanti : Antitone 𝓔)
    (Z : Ω → ℝ) (hZ : Integrable Z P) :
    (∀ᵐ ω ∂P, Tendsto (fun n => condExp (𝓔 n) P Z ω) atTop
        (𝓝 (condExp (⨅ n, 𝓔 n) P Z ω))) ∧
      Tendsto (fun n => eLpNorm (condExp (𝓔 n) P Z - condExp (⨅ n, 𝓔 n) P Z) 1 P) atTop (𝓝 0) :=
  levy_downward 𝓔 h𝓔 (fun n => hanti (Nat.le_succ n)) Z hZ

end NlsGge.Probability
