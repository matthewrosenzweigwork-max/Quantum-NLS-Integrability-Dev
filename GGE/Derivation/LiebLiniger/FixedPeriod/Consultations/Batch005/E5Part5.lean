/-
Batch005 E5 (completeness) statement skeleton, Part 5 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-372, 0013-374, 0013-377, 0013-378, 0013-373, 0013-323.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P5_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part4

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-372
theorem LLFPB4_B5_collectively_precompact
    {X : Type*} [TopologicalSpace X] (S : Set X) (hS : IsCompact S)
    (R : X → H →L[ℂ] H) (hR : ContinuousOn R S)
    (hc : ∀ t ∈ S, IsCompactOperator (R t))
    (C : ℝ) (hC : 0 ≤ C) :
    IsCompact (closure {y : H | ∃ t ∈ S, ∃ x : H,
      ‖x‖ ≤ C ∧ y = R t x}) := by
  classical
  set A := {y : H | ∃ t ∈ S, ∃ x : H, ‖x‖ ≤ C ∧ y = R t x} with hA
  have htb : TotallyBounded A := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    have hC' : 0 < C + 1 := by linarith
    have hε' : 0 < ε / (2 * (C + 1)) := by positivity
    -- cover S by finitely many neighbourhoods on which R is within ε/(2(C+1)) of its value
    have hnbhd : ∀ s ∈ S, {t | ‖R t - R s‖ < ε / (2 * (C + 1))} ∈ nhdsWithin s S := by
      intro s hs
      have := (hR s hs).eventually (Metric.ball_mem_nhds (R s) hε')
      filter_upwards [this] with t ht
      simpa [dist_eq_norm] using ht
    obtain ⟨T, hTS, hcover⟩ := hS.elim_nhdsWithin_subcover (fun s => {t | ‖R t - R s‖ < ε / (2 * (C + 1))}) hnbhd
    -- finite ε/2-nets of the images of the closed ball under the finitely many R s
    have hnet : ∀ s ∈ T, ∃ F : Set H, F.Finite ∧
        (R s) '' Metric.closedBall 0 C ⊆ ⋃ y ∈ F, Metric.ball y (ε / 2) := by
      intro s hs
      have hcomp := (hc s (hTS s hs)).isCompact_closure_image_closedBall C
      obtain ⟨F, hFfin, hF⟩ := Metric.totallyBounded_iff.1 hcomp.totallyBounded (ε / 2) (by positivity)
      exact ⟨F, hFfin, subset_trans subset_closure hF⟩
    choose! F hFfin hF using hnet
    refine ⟨⋃ s ∈ T, F s, ?_, ?_⟩
    · exact Set.Finite.biUnion T.finite_toSet fun s hs => hFfin s hs
    · rintro _ ⟨t, ht, x, hx, rfl⟩
      obtain ⟨s, hsT, hts⟩ := Set.mem_iUnion₂.1 (hcover ht)
      have h1 : ‖R t x - R s x‖ < ε / 2 := by
        have hts' : ‖R t - R s‖ < ε / (2 * (C + 1)) := hts
        calc ‖R t x - R s x‖ = ‖(R t - R s) x‖ := rfl
          _ ≤ ‖R t - R s‖ * ‖x‖ := (R t - R s).le_opNorm x
          _ ≤ ‖R t - R s‖ * C := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
          _ ≤ ε / (2 * (C + 1)) * C := mul_le_mul_of_nonneg_right hts'.le hC
          _ < ε / 2 := by
              rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
              nlinarith
      have hmem : R s x ∈ (R s) '' Metric.closedBall 0 C :=
        ⟨x, by simpa using hx, rfl⟩
      obtain ⟨y, hyF, hy⟩ := Set.mem_iUnion₂.1 (hF s hsT hmem)
      refine Set.mem_iUnion₂.2 ⟨y, Set.mem_iUnion₂.2 ⟨s, hsT, hyF⟩, ?_⟩
      rw [Metric.mem_ball] at hy ⊢
      calc dist (R t x) y ≤ dist (R t x) (R s x) + dist (R s x) y := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
            rw [dist_eq_norm]
            exact add_lt_add h1 hy
        _ = ε := by ring
  exact isCompact_iff_totallyBounded_isComplete.2 ⟨htb.closure, isClosed_closure.isComplete⟩

-- B4-0013-374
-- NEW (names proposed)
theorem LLFPB4_B5_eigen_coefficient_identity
    {ι : Type*} (R : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    (μ : ι → ℝ) (he : ∀ j : ι, R (b j) = (μ j : ℂ) • b j)
    (v : H) (c : ℂ) (hv : R v = c • v) :
    ∀ j : ι, (c - (μ j : ℂ)) * b.repr v j = 0 := by
  intro j
  have h1 := LLFPB5_aux_E5P4_repr_apply R b μ he v j
  rw [hv, map_smul] at h1
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
  linear_combination h1

theorem LLFPB4_B5_nonzero_eigenvalue_from_basis
    {ι : Type*} (R : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    (μ : ι → ℝ) (he : ∀ j : ι, R (b j) = (μ j : ℂ) • b j)
    (v : H) (hv0 : v ≠ 0) (c : ℂ) (hv : R v = c • v) :
    ∃ j : ι, c = (μ j : ℂ) := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ j, b.repr v j = 0 := by
    intro j
    have h := LLFPB4_B5_eigen_coefficient_identity R b μ he v c hv j
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) (hcon j)
    · exact h
  have : b.repr v = 0 := lp.ext (funext hall)
  exact hv0 (by simpa using this)

-- B4-0013-377
theorem LLFPB4_B5_reindex_orthonormal {ι κ : Type*}
    (b : HilbertBasis ι ℂ H) (e : κ ≃ ι) :
    Orthonormal ℂ (fun k => b (e k)) := by
  exact b.orthonormal.comp _ e.injective

theorem LLFPB4_B5_reindex_dense {ι κ : Type*}
    (b : HilbertBasis ι ℂ H) (e : κ ≃ ι) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (fun k => b (e k)))).topologicalClosure := by
  have : Set.range (fun k => b (e k)) = Set.range b := e.surjective.range_comp b
  rw [this]
  exact b.dense_span.ge

noncomputable def LLFPB4_B5_reindexBasis {ι κ : Type*}
    (b : HilbertBasis ι ℂ H) (e : κ ≃ ι) : HilbertBasis κ ℂ H :=
  HilbertBasis.mk (LLFPB4_B5_reindex_orthonormal b e)
    (LLFPB4_B5_reindex_dense b e)

theorem LLFPB4_B5_reindexBasis_apply {ι κ : Type*}
    (b : HilbertBasis ι ℂ H) (e : κ ≃ ι) (k : κ) :
    LLFPB4_B5_reindexBasis b e k = b (e k) := by
  unfold LLFPB4_B5_reindexBasis
  rw [HilbertBasis.coe_mk]

-- B4-0013-378
-- NEW (name proposed)
theorem LLFPB4_B5_positive_eigenspace_basis_block
    (R : H →L[ℂ] H) (hc : IsCompactOperator R)
    (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ)
    (he : ∀ j : ℕ, R (b j) = (μ j : ℂ) • b j)
    (r : ℝ) (hr : 0 < r) :
    Set.Finite {j : ℕ | μ j = r} ∧
      Module.End.eigenspace R.toLinearMap (r : ℂ) =
        Submodule.span ℂ (b '' {j : ℕ | μ j = r}) ∧
      Module.finrank ℂ (Module.End.eigenspace R.toLinearMap (r : ℂ)) =
        Set.ncard {j : ℕ | μ j = r} := by
  classical
  set S : Set ℕ := {j | μ j = r} with hS
  have hfin : S.Finite := by
    refine (LLFPB4_B5_finite_above_positive_threshold R hc (fun j => b j) b.orthonormal μ he r hr).subset ?_
    intro j hj
    exact le_of_eq hj.symm
  have hspan : Module.End.eigenspace R.toLinearMap (r : ℂ) = Submodule.span ℂ (b '' S) := by
    apply le_antisymm
    · intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv
      have hv' : R v = (r : ℂ) • v := hv
      have hcoef := LLFPB4_B5_eigen_coefficient_identity R b μ he v (r : ℂ) hv'
      have hz : ∀ j ∉ hfin.toFinset, b.repr v j • b j = 0 := by
        intro j hj
        have hjS : μ j ≠ r := by
          intro h
          exact hj (hfin.mem_toFinset.2 h)
        have : b.repr v j = 0 := by
          rcases mul_eq_zero.1 (hcoef j) with h | h
          · exact absurd (by exact_mod_cast (sub_eq_zero.1 h).symm) hjS
          · exact h
        rw [this, zero_smul]
      have hsum : HasSum (fun j => b.repr v j • b j) (∑ j ∈ hfin.toFinset, b.repr v j • b j) :=
        hasSum_sum_of_ne_finset_zero hz
      have hv2 : v = ∑ j ∈ hfin.toFinset, b.repr v j • b j := (b.hasSum_repr v).unique hsum
      rw [hv2]
      exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, hfin.mem_toFinset.1 hj, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      show R (b j) = (r : ℂ) • b j
      have hjr : μ j = r := hj
      rw [he j, hjr]
  refine ⟨hfin, hspan, ?_⟩
  rw [hspan]
  have : Fintype S := hfin.fintype
  have hli : LinearIndependent ℂ (fun s : S => b s) :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have himg : Submodule.span ℂ (b '' S) = Submodule.span ℂ (Set.range (fun s : S => b s)) := by
    rw [Set.image_eq_range]
  rw [himg, finrank_span_eq_card hli, Set.ncard_eq_toFinset_card', Set.toFinset_card]

-- B4-0013-373
-- NEW (name proposed)
theorem LLFPB4_B5_nondense_family_missing_eigenvector
    {ι : Type*} (R : H →L[ℂ] H) (hc : IsCompactOperator R)
    (hs : R.IsSymmetric) (hnorm : ‖R‖ ≤ 1)
    (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ)
    (hμ : ∀ j : ℕ, 0 < μ j)
    (hb : ∀ j : ℕ, R (b j) = (μ j : ℂ) • b j)
    (u : ι → H) (hu : Orthonormal ℂ u) (ν : ι → ℝ)
    (he : ∀ a : ι, R (u a) = (ν a : ℂ) • u a)
    (hndense : ¬ Dense (Submodule.span ℂ (Set.range u) : Set H)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∃ v : H, ‖v‖ = 1 ∧ R v = (r : ℂ) • v ∧
        ∀ a : ι, inner ℂ (u a) v = 0 := by
  classical
  have hex : ∃ j0, b j0 ∉ (Submodule.span ℂ (Set.range u)).topologicalClosure := by
    by_contra hall
    push Not at hall
    apply hndense
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    apply top_unique
    rw [← b.dense_span]
    exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hall j))
      (Submodule.isClosed_topologicalClosure _)
  obtain ⟨j0, hj0⟩ := hex
  have hr : 0 < μ j0 := hμ j0
  have hr1 : μ j0 ≤ 1 := by
    have h1 : ‖R (b j0)‖ ≤ ‖R‖ * ‖b j0‖ := R.le_opNorm _
    rw [hb j0, norm_smul, b.orthonormal.1 j0, Complex.norm_real, Real.norm_of_nonneg hr.le] at h1
    linarith
  have hfin : {a | ν a = μ j0}.Finite :=
    (LLFPB4_B5_finite_above_positive_threshold R hc u hu ν he (μ j0) hr).subset
      (fun a ha => le_of_eq ha.symm)
  set x : H := b j0 - ∑ a ∈ hfin.toFinset, inner ℂ (u a) (b j0) • u a with hx
  have hxu : ∀ a, inner ℂ (u a) x = 0 := by
    intro a
    by_cases haF : a ∈ hfin.toFinset
    · rw [hx, inner_sub_right, hu.inner_right_sum (fun a => inner ℂ (u a) (b j0)) haF, sub_self]
    · have hν : ν a ≠ μ j0 := fun h => haF (hfin.mem_toFinset.2 h)
      rw [hx, inner_sub_right, inner_sum]
      have h0 : ∑ c ∈ hfin.toFinset, inner ℂ (u a) (inner ℂ (u c) (b j0) • u c) = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        rw [inner_smul_right, hu.2 (fun h => haF (by rw [h]; exact hc)), mul_zero]
      rw [h0, sub_zero]
      have hsym : inner ℂ (R (u a)) (b j0) = inner ℂ (u a) (R (b j0)) := hs (u a) (b j0)
      rw [he a, hb j0, inner_smul_left, inner_smul_right] at hsym
      have hconj : (starRingEnd ℂ) (ν a : ℂ) = (ν a : ℂ) := Complex.conj_ofReal _
      rw [hconj] at hsym
      have hmul : ((ν a : ℂ) - (μ j0 : ℂ)) * inner ℂ (u a) (b j0) = 0 := by
        linear_combination hsym
      rcases mul_eq_zero.1 hmul with h | h
      · exact absurd (by exact_mod_cast sub_eq_zero.1 h) hν
      · exact h
  have hRx : R x = (μ j0 : ℂ) • x := by
    rw [hx, map_sub, map_sum, hb j0, smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have hνa : ν a = μ j0 := hfin.mem_toFinset.1 ha
    rw [map_smul, he a, hνa, smul_comm]
  have hx0 : x ≠ 0 := by
    intro h0
    apply hj0
    have hb0 : b j0 = ∑ a ∈ hfin.toFinset, inner ℂ (u a) (b j0) • u a := by
      rw [hx] at h0; exact sub_eq_zero.1 h0
    rw [hb0]
    exact Submodule.le_topologicalClosure _
      (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  refine ⟨μ j0, hr, hr1, ((‖x‖ : ℝ) : ℂ)⁻¹ • x, ?_, ?_, fun a => ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hn
  · rw [map_smul, hRx, smul_comm]
  · rw [inner_smul_right, hxu a, mul_zero]

-- B4-0013-323
-- NEW (name proposed)
theorem LLFPB4_B5_finite_initial_energy_labels
    {ι : Type*} (R : H →L[ℂ] H) (hc : IsCompactOperator R)
    (u : ι → H) (hu : Orthonormal ℂ u)
    (e : ι → ℝ) (he_nonneg : ∀ a : ι, 0 ≤ e a)
    (he : ∀ a : ι, R (u a) = ((1 + (e a : ℂ))⁻¹) • u a)
    (E : ℝ) (hE : 0 ≤ E) :
    Set.Finite {a : ι | e a ≤ E} := by
  have hpos : 0 < (1 + E)⁻¹ := by positivity
  have hf := LLFPB4_B5_finite_above_positive_threshold R hc u hu (fun a => (1 + e a)⁻¹)
    (fun a => by rw [he a]; push_cast; rfl) _ hpos
  refine hf.subset fun a ha => ?_
  have ha' : e a ≤ E := ha
  have h1 : 0 < 1 + e a := by linarith [he_nonneg a]
  exact inv_anti₀ h1 (by linarith)

end LiebLiniger.FixedPeriod.Quantum
