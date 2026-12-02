/-
Batch005 E5 (completeness) statement skeleton, Part 7 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-319, 0013-320, 0013-321, 0013-322.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P7_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part6

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-319
noncomputable def LLFPB4_B5_energyOfWeight (μ : ℝ) : ℝ := μ⁻¹ - 1

-- AUX-BEGIN LLFPB4_B5_ordered_weight_continuous
theorem LLFPB5_aux_E5P7_delta {S : Set ℝ≥0} {s : ℝ≥0} {P : ℝ≥0 → Prop}
    (h : ∀ᶠ t in nhdsWithin s S, P t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, dist t s < δ → P t := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  exact ⟨δ, hδ, fun t ht hd => hsub ⟨Metric.mem_ball.2 hd, ht⟩⟩
-- AUX-END
theorem LLFPB4_B5_ordered_weight_continuous
    (T : ℝ≥0) (R : ℝ≥0 → H →L[ℂ] H)
    (b : ℝ≥0 → HilbertBasis ℕ ℂ H) (μ : ℝ≥0 → ℕ → ℝ)
    (hR : ContinuousOn R (Set.Iic T))
    (he : ∀ t ≤ T, ∀ j, R t (b t j) = (μ t j : ℂ) • b t j)
    (hm : ∀ t ≤ T, Antitone (μ t)) (j : ℕ) :
    ContinuousOn (fun t => μ t j) (Set.Iic T) := by
  intro s hs
  have hRs : Filter.Tendsto R (nhdsWithin s (Set.Iic T)) (nhds (R s)) := hR s hs
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Filter.Tendsto (fun t => ‖R t - R s‖) (nhdsWithin s (Set.Iic T)) (nhds 0) := by
    have := (hRs.sub (tendsto_const_nhds (x := R s))).norm
    simpa using this
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.dist_eq]
  exact LLFPB4_B5_ordered_eigenvalue_weyl (R t) (R s) (b t) (b s) (μ t) (μ s) (he t ht) (he s hs)
    (hm t ht) (hm s hs) j

theorem LLFPB4_B5_ordered_energy_continuous_monotone
    (T : ℝ≥0) (R : ℝ≥0 → H →L[ℂ] H)
    (b : ℝ≥0 → HilbertBasis ℕ ℂ H) (μ : ℝ≥0 → ℕ → ℝ)
    (hR : ContinuousOn R (Set.Iic T))
    (he : ∀ t ≤ T, ∀ j, R t (b t j) = (μ t j : ℂ) • b t j)
    (hm : ∀ t ≤ T, Antitone (μ t))
    (hp : ∀ t ≤ T, ∀ j, 0 < μ t j)
    (ho : ∀ s ≤ T, ∀ t ≤ T, s ≤ t → ∀ x : H,
      (inner ℂ x (R t x)).re ≤ (inner ℂ x (R s x)).re)
    (j : ℕ) :
    ContinuousOn (fun t => LLFPB4_B5_energyOfWeight (μ t j)) (Set.Iic T) ∧
      MonotoneOn (fun t => LLFPB4_B5_energyOfWeight (μ t j)) (Set.Iic T) := by
  have hc := LLFPB4_B5_ordered_weight_continuous T R b μ hR he hm j
  refine ⟨?_, ?_⟩
  · unfold LLFPB4_B5_energyOfWeight
    exact (hc.inv₀ fun t ht => (hp t ht j).ne').sub continuousOn_const
  · intro s hs t ht hst
    have hord := LLFPB4_B5_ordered_eigenvalue_order (R s) (R t) (b s) (b t) (μ s) (μ t)
      (he s hs) (he t ht) (hm s hs) (hm t ht) (ho s hs t ht hst) j
    unfold LLFPB4_B5_energyOfWeight
    have := inv_anti₀ (hp t ht j) hord
    linarith

theorem LLFPB4_B5_ordered_energy_escape
    (μ : ℕ → ℝ) (hp : ∀ j, 0 < μ j)
    (h0 : Filter.Tendsto μ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j => LLFPB4_B5_energyOfWeight (μ j))
      Filter.atTop Filter.atTop := by
  unfold LLFPB4_B5_energyOfWeight
  have h1 : Filter.Tendsto μ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, Filter.Eventually.of_forall hp⟩
  have h2 := h1.inv_tendsto_nhdsGT_zero
  have h3 : Filter.Tendsto (fun j => (μ j)⁻¹ + (-1 : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ h2
  simpa [sub_eq_add_neg] using h3

theorem LLFPB4_B5_ordered_energy_nonnegative
    (R : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ)
    (he : ∀ j, R (b j) = (μ j : ℂ) • b j)
    (hp : ∀ j, 0 < μ j) (hn : ‖R‖ ≤ 1) (j : ℕ) :
    0 ≤ LLFPB4_B5_energyOfWeight (μ j) := by
  unfold LLFPB4_B5_energyOfWeight
  have h1 : ‖R (b j)‖ ≤ ‖R‖ * ‖b j‖ := R.le_opNorm _
  rw [he j, norm_smul, b.orthonormal.1 j, Complex.norm_real, Real.norm_of_nonneg (hp j).le] at h1
  have hle : μ j ≤ 1 := by linarith
  have := one_le_inv₀ (hp j) |>.2 hle
  linarith

-- B4-0013-320
theorem LLFPB4_B5_label_energy_continuous
    (T : ℝ≥0) (R : ℝ≥0 → H →L[ℂ] H)
    (u : ℝ≥0 → H) (e : ℝ≥0 → ℝ)
    (hR : ContinuousOn R (Set.Iic T))
    (hu : ContinuousOn u (Set.Iic T))
    (hn : ∀ t ≤ T, ‖u t‖ = 1)
    (hp : ∀ t ≤ T, 0 ≤ e t)
    (he : ∀ t ≤ T, R t (u t) = ((1 + (e t : ℂ))⁻¹) • u t) :
    ContinuousOn e (Set.Iic T) := by
  have hf : ContinuousOn (fun t => inner ℂ (u t) (R t (u t))) (Set.Iic T) :=
    ContinuousOn.inner hu (hR.clm_apply hu)
  have heq : ∀ t ≤ T, inner ℂ (u t) (R t (u t)) = (1 + (e t : ℂ))⁻¹ := by
    intro t ht
    rw [he t ht, inner_smul_right, inner_self_eq_norm_sq_to_K, hn t ht]
    simp
  have hne : ∀ t ∈ Set.Iic T, inner ℂ (u t) (R t (u t)) ≠ 0 := by
    intro t ht
    rw [heq t ht]
    have : (1 + (e t : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < 1 + e t := by linarith [hp t ht]
      exact_mod_cast this.ne'
    exact inv_ne_zero this
  have hcont : ContinuousOn (fun t => ((inner ℂ (u t) (R t (u t)))⁻¹ - 1).re) (Set.Iic T) :=
    Complex.continuous_re.comp_continuousOn ((hf.inv₀ hne).sub continuousOn_const)
  refine hcont.congr fun t ht => ?_
  show e t = ((inner ℂ (u t) (R t (u t)))⁻¹ - 1).re
  rw [heq t ht]
  simp

-- B4-0013-321
-- NEW (name proposed)
theorem LLFPB4_B5_selection_local_block_interval
    (A B : ℝ≥0) (lam : ℝ≥0 → ℕ → ℝ)
    (hcont : ∀ j : ℕ, ContinuousOn (fun t => lam t j) (Set.Icc A B))
    (hmono : ∀ j : ℕ, MonotoneOn (fun t => lam t j) (Set.Icc A B))
    (hinf : Filter.Tendsto (lam A) Filter.atTop Filter.atTop)
    (e : ℝ≥0 → ℝ) (hecont : ContinuousOn e (Set.Icc A B))
    (hselect : ∀ t : ℝ≥0, A ≤ t → t ≤ B → ∃ j : ℕ, e t = lam t j)
    (s : ℝ≥0) (hsA : A ≤ s) (hsB : s ≤ B) :
    ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ≥0, A ≤ t → t ≤ B → dist t s < δ →
        ∃ j : ℕ, j < K ∧ lam s j = e s ∧ e t = lam t j := by
  classical
  have hAB : A ≤ B := hsA.trans hsB
  have hse : ContinuousWithinAt e (Set.Icc A B) s := hecont s ⟨hsA, hsB⟩
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℕ, ∀ j ≥ K1, e s + 1 < lam A j :=
    Filter.eventually_atTop.1 (hinf.eventually_gt_atTop (e s + 1))
  have h1 : ∀ᶠ t in nhdsWithin s (Set.Icc A B), e t < e s + 1 :=
    hse.eventually_lt_const (by linarith)
  have h2 : ∀ᶠ t in nhdsWithin s (Set.Icc A B),
      ∀ j ∈ Finset.range K1, lam s j ≠ e s → lam t j ≠ e t := by
    rw [Filter.eventually_all_finset]
    intro j _
    by_cases hj : lam s j = e s
    · exact Filter.Eventually.of_forall fun t h => absurd hj h
    · have ht : Filter.Tendsto (fun t => lam t j - e t) (nhdsWithin s (Set.Icc A B))
          (nhds (lam s j - e s)) := (hcont j s ⟨hsA, hsB⟩).sub hse
      have := ht.eventually_ne (sub_ne_zero.2 hj)
      filter_upwards [this] with t ht' _
      exact sub_ne_zero.1 ht'
  obtain ⟨δ, hδ, hP⟩ := LLFPB5_aux_E5P7_delta (h1.and h2)
  refine ⟨K1, δ, hδ, fun t htA htB hd => ?_⟩
  have htS : t ∈ Set.Icc A B := ⟨htA, htB⟩
  obtain ⟨het, hjt⟩ := hP t htS hd
  obtain ⟨j, hj⟩ := hselect t htA htB
  have hjK : j < K1 := by
    by_contra hge
    have hge' : K1 ≤ j := not_lt.1 hge
    have h3 : lam A j ≤ lam t j := hmono j ⟨le_rfl, hAB⟩ htS htA
    have h4 := hK1 j hge'
    linarith
  refine ⟨j, hjK, ?_, hj⟩
  by_contra hne
  exact hjt j (Finset.mem_range.2 hjK) hne hj.symm

-- Iic T corollary, since NNReal has least element zero.
-- NEW (name proposed)
theorem LLFPB4_B5_selection_local_block
    (T : ℝ≥0) (lam : ℝ≥0 → ℕ → ℝ)
    (hcont : ∀ j : ℕ, ContinuousOn (fun t => lam t j) (Set.Iic T))
    (hmono : ∀ j : ℕ, MonotoneOn (fun t => lam t j) (Set.Iic T))
    (hinf : Filter.Tendsto (lam 0) Filter.atTop Filter.atTop)
    (e : ℝ≥0 → ℝ) (hecont : ContinuousOn e (Set.Iic T))
    (hselect : ∀ t : ℝ≥0, t ≤ T → ∃ j : ℕ, e t = lam t j)
    (s : ℝ≥0) (hs : s ≤ T) :
    ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ≥0, t ≤ T → dist t s < δ →
        ∃ j : ℕ, j < K ∧ lam s j = e s ∧ e t = lam t j := by
  have hI : Set.Icc (0 : ℝ≥0) T = Set.Iic T := by
    ext x; simp
  obtain ⟨K, δ, hδ, h⟩ := LLFPB4_B5_selection_local_block_interval 0 T lam
    (fun j => by rw [hI]; exact hcont j) (fun j => by rw [hI]; exact hmono j) hinf e
    (by rw [hI]; exact hecont) (fun t _ htT => hselect t htT) s (by simp) hs
  exact ⟨K, δ, hδ, fun t htT hd => h t (by simp) htT hd⟩

-- B4-0013-322
-- NEW (name proposed)
theorem LLFPB4_B5_continuous_selection_monotone_interval
    (A B : ℝ≥0) (lam : ℝ≥0 → ℕ → ℝ)
    (hcont : ∀ j : ℕ, ContinuousOn (fun t => lam t j) (Set.Icc A B))
    (hmono : ∀ j : ℕ, MonotoneOn (fun t => lam t j) (Set.Icc A B))
    (hinf : Filter.Tendsto (lam A) Filter.atTop Filter.atTop)
    (e : ℝ≥0 → ℝ) (hecont : ContinuousOn e (Set.Icc A B))
    (hselect : ∀ t : ℝ≥0, A ≤ t → t ≤ B → ∃ j : ℕ, e t = lam t j) :
    MonotoneOn e (Set.Icc A B) := by
  classical
  have hloc : ∀ s ∈ Set.Icc A B, ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Icc A B, s ≤ t → dist t s < δ → e s ≤ e t := by
    intro s hs
    obtain ⟨K, δ, hδ, h⟩ := LLFPB4_B5_selection_local_block_interval A B lam hcont hmono hinf e
      hecont hselect s hs.1 hs.2
    refine ⟨δ, hδ, fun t ht hst hd => ?_⟩
    obtain ⟨j, _, hj1, hj2⟩ := h t ht.1 ht.2 hd
    rw [hj2, ← hj1]
    exact hmono j hs ht hst
  intro a ha b hb hab
  have hcl : IsClosed ({t | e a ≤ e t} ∩ Set.Icc a b) := by
    have := (hecont.mono (Set.Icc_subset_Icc ha.1 hb.2)).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_Ici (a := e a))
    simpa [Set.inter_comm, Set.preimage] using this
  have hsub : Set.Icc a b ⊆ {t | e a ≤ e t} := by
    refine hcl.Icc_subset_of_forall_mem_nhdsWithin (show a ∈ {t | e a ≤ e t} from le_refl (e a)) fun x hx => ?_
    have hxI : x ∈ Set.Icc A B := ⟨ha.1.trans hx.2.1, hx.2.2.le.trans hb.2⟩
    obtain ⟨δ, hδ, hδ'⟩ := hloc x hxI
    have hxb : (x : ℝ) < b := by exact_mod_cast hx.2.2
    rw [Metric.mem_nhdsWithin_iff]
    refine ⟨min δ ((b : ℝ) - x), lt_min hδ (by linarith), ?_⟩
    rintro t ⟨ht1, ht2⟩
    have htx : x < t := ht2
    rw [Metric.mem_ball, NNReal.dist_eq, abs_lt] at ht1
    have hlt1 : ((t : ℝ) - x) < min δ ((b : ℝ) - x) := by linarith [ht1.2]
    have htb : t ≤ b := by
      have : (t : ℝ) ≤ b := by
        have := lt_of_lt_of_le hlt1 (min_le_right _ _)
        linarith
      exact_mod_cast this
    have htI : t ∈ Set.Icc A B := ⟨hxI.1.trans htx.le, htb.trans hb.2⟩
    have hd : dist t x < δ := by
      rw [NNReal.dist_eq, abs_lt]
      constructor <;> linarith [lt_of_lt_of_le hlt1 (min_le_left _ _), (by exact_mod_cast htx : (x : ℝ) < t)]
    exact (hx.1.trans (hδ' t htI htx.le hd) : e a ≤ e t)
  exact hsub ⟨hab, le_rfl⟩

-- Iic T corollary; no global extension of e is assumed.
-- NEW (name proposed)
theorem LLFPB4_B5_continuous_selection_monotone
    (T : ℝ≥0) (lam : ℝ≥0 → ℕ → ℝ)
    (hcont : ∀ j : ℕ, ContinuousOn (fun t => lam t j) (Set.Iic T))
    (hmono : ∀ j : ℕ, MonotoneOn (fun t => lam t j) (Set.Iic T))
    (hinf : Filter.Tendsto (lam 0) Filter.atTop Filter.atTop)
    (e : ℝ≥0 → ℝ) (hecont : ContinuousOn e (Set.Iic T))
    (hselect : ∀ t : ℝ≥0, t ≤ T → ∃ j : ℕ, e t = lam t j) :
    MonotoneOn e (Set.Iic T) := by
  have hI : Set.Icc (0 : ℝ≥0) T = Set.Iic T := by
    ext x; simp
  have := LLFPB4_B5_continuous_selection_monotone_interval 0 T lam
    (fun j => by rw [hI]; exact hcont j) (fun j => by rw [hI]; exact hmono j) hinf e
    (by rw [hI]; exact hecont) (fun t _ htT => hselect t htT)
  rw [hI] at this
  exact this

end LiebLiniger.FixedPeriod.Quantum
