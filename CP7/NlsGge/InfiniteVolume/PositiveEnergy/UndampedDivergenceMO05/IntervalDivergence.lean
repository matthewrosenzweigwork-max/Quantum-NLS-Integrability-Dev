import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceMO05.GaussianStep
import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceMO05.Transfer

/-!
# MO-05 helper (hard-chain): per-interval divergence and the countable intersection

`proof:MO-05`, last paragraph.  Everything is CONDITIONAL on the explicit hypotheses
`H15 : MO15ScalarTailStatement` and `H17 : MO17AbsoluteTraceStatement` (see GaussianStep.lean);
the final theorem `absolute_coefficient_interval_divergence_of_MO15_MO17` has exactly the approved
MO-05 conclusion and becomes the production theorem once MO-15 / MO-17 are certified.

Auxiliary circle: for an interval `(a, b)` the patch is `U = (-R, R)`, `R = |a| + |b| + 2`, and the circle
is the DEF-GAUSSIAN-CLASS canonical circle `canonicalPatchPeriod U ≥ 2`.  Since the cell is centred at
`0` while MO-15/MO-17 work on `[0, T]`, the Gevrey bump is placed in a subinterval avoiding `0`;
a negative subinterval is moved to `(T/2, T)` and brought back by periodicity of the energy.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO05

open NlsGge.Specification NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume
open NlsGge.InfiniteVolume.Analysis NlsGge.Hierarchy.Positive

theorem absoluteEnergy_periodic {L : ℝ} (u : SmoothPeriodic L) (β : ℕ → ℝ) (J₀ : ℕ) :
    Function.Periodic (absoluteEnergy β 0 J₀ u.val) L := by
  intro x
  simp only [absoluteEnergy, density_periodic u.2 _ x]

theorem setLIntegral_Ioo_shift {E : ℝ → ℝ≥0∞} {T : ℝ} (hE : Function.Periodic E T) (a b : ℝ) :
    ∫⁻ x in Ioo (a + T) (b + T), E x = ∫⁻ x in Ioo a b, E x := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_add_right_eq_self _ T]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Ioo a b
  · have hx' : x + T ∈ Ioo (a + T) (b + T) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [indicator_of_mem hx', indicator_of_mem hx, hE x]
  · have hx' : x + T ∉ Ioo (a + T) (b + T) := fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem hx', indicator_of_notMem hx]

/-- A nonzero Gevrey bump in `(a', b')` with values in `[0,1]` whose square is Gevrey. -/
theorem exists_bump (σ : ℝ) (hσ : 1 < σ) {a' b' : ℝ} (hab : a' < b') :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Function.support χ ⊆ Ioo a' b' ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ χ ((a' + b') / 2) = 1 ∧
      ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C (fun x => χ x ^ 2) := by
  have hm : (a' + b') / 2 ∈ Ioo a' b' := ⟨by linarith, by linarith⟩
  obtain ⟨χ, hχ, -, hts, h01, h1, C, hC, hG⟩ := (compact_gevrey_cutoffs.2 σ hσ).1
    {(a' + b') / 2} (Ioo a' b') Bornology.isBounded_singleton
    (by rw [closure_singleton, interior_Ioo]; exact singleton_subset_iff.mpr hm)
  rw [interior_Ioo] at hts
  obtain ⟨-, C', hC', hG'⟩ := IsGevrey.mul hσ.le ⟨hχ, C, hC, hG⟩ ⟨hχ, C, hC, hG⟩
  refine ⟨χ, hχ, (subset_tsupport χ).trans hts, h01, h1 _ rfl, C', hC', ?_⟩
  simpa only [sq] using hG'

/-- Per-interval Gaussian divergence on a circle `T ≥ 1` whose cell contains `a < b`. -/
theorem gaussian_interval_divergence
    (H15 : MO15ScalarTailStatement) (H17 : MO17AbsoluteTraceStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ < p / 2)
    (T : ℝ) (hT1 : 1 ≤ T) (hT : 0 < T) (a₀ b₀ : ℝ) (hab : a₀ < b₀)
    (ha : -(T / 2) < a₀) (hb' : b₀ < T / 2) (J₀ : ℕ) :
    ∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc T hT,
      ∫⁻ x in Ioo a₀ b₀, absoluteEnergy β 0 J₀ u.val x = ⊤ := by
  by_cases hpos : 0 < b₀
  · set c := max a₀ 0 with hc
    have hcb : c < b₀ := max_lt hab hpos
    have hc0 : 0 ≤ c := le_max_right _ _
    have hac : a₀ ≤ c := le_max_left _ _
    obtain ⟨χ, hχ, hsupp, h01, h1, hG⟩ :=
      exists_bump σ hσ1 (a' := (2 * c + b₀) / 3) (b' := (c + 2 * b₀) / 3) (by linarith)
    have hsuppT : Function.support χ ⊆ Ioo 0 T := hsupp.trans
      (Ioo_subset_Ioo (by linarith) (by linarith))
    have hne : χ ≠ 0 := fun h => by simp [h] at h1
    have hstep := gaussian_localized_absolute_divergence H15 H17 p b hp hb sc hsc β hβ T hT1 hT χ hχ
      hsuppT hne σ hσ1 hσ2 hG J₀
    filter_upwards [hstep] with u hu
    refine setLIntegral_eq_top_of_weighted measurableSet_Ioo (C := 1)
      (fun x => pow_le_one₀ (h01 x).1 (h01 x).2) ?_ hu
    intro x hx
    have : χ x ≠ 0 := fun h => hx (by simp [h])
    have := hsupp this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · rw [not_lt] at hpos
    obtain ⟨χ, hχ, hsupp, h01, h1, C, hC, hG⟩ :=
      exists_bump σ hσ1 (a' := (2 * a₀ + b₀) / 3) (b' := (a₀ + 2 * b₀) / 3) (by linarith)
    set χT : ℝ → ℝ := fun x => χ (x - T) with hχT
    have hχTs : ContDiff ℝ ∞ χT := hχ.comp (contDiff_id.sub contDiff_const)
    have hsuppT' : Function.support χT ⊆ Ioo ((2 * a₀ + b₀) / 3 + T) ((a₀ + 2 * b₀) / 3 + T) := by
      intro x hx
      have := hsupp hx
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hsuppT : Function.support χT ⊆ Ioo 0 T :=
      hsuppT'.trans (Ioo_subset_Ioo (by linarith) (by linarith))
    have hne : χT ≠ 0 := by
      intro h
      have := congrFun h (((2 * a₀ + b₀) / 3 + (a₀ + 2 * b₀) / 3) / 2 + T)
      simp only [hχT, add_sub_cancel_right, Pi.zero_apply] at this
      rw [h1] at this; exact one_ne_zero this
    have hGT : GevreyBound σ C (fun x => χT x ^ 2) := by
      intro n x
      have := iteratedDeriv_comp_sub_const (n := n) (f := fun y => χ y ^ 2) (s := T)
      simp only [hχT]
      rw [congrFun this x]
      exact hG n (x - T)
    have hstep := gaussian_localized_absolute_divergence H15 H17 p b hp hb sc hsc β hβ T hT1 hT χT
      hχTs hsuppT hne σ hσ1 hσ2 ⟨C, hC, hGT⟩ J₀
    filter_upwards [hstep] with u hu
    have hshift := setLIntegral_eq_top_of_weighted (I := Ioo (a₀ + T) (b₀ + T))
      measurableSet_Ioo (C := 1)
      (fun x => pow_le_one₀ (h01 (x - T)).1 (h01 (x - T)).2) ?_ hu
    · rwa [setLIntegral_Ioo_shift (absoluteEnergy_periodic u β J₀)] at hshift
    · intro x hx
      have : χT x ≠ 0 := fun h => hx (by simp only [hχT] at h; simp [h])
      have := hsuppT' this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Per-interval transfer to `P`. -/
theorem ae_interval_divergence
    (H15 : MO15ScalarTailStatement) (H17 : MO17AbsoluteTraceStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ < p / 2)
    (P : Measure SmoothLocal) (hP : LocallyGaussianAC p b hp hb sc hsc P)
    (a₀ b₀ : ℝ) (hab : a₀ < b₀) (J₀ : ℕ) :
    ∀ᵐ v ∂P, ∫⁻ x in Ioo a₀ b₀, absoluteEnergy β 0 J₀ v x = ⊤ := by
  set R : ℝ := |a₀| + |b₀| + 2 with hR
  let U : TopologicalSpace.Opens ℝ := ⟨Ioo (-R) R, isOpen_Ioo⟩
  have hU : Bornology.IsBounded (U : Set ℝ) := Metric.isBounded_Ioo _ _
  obtain ⟨ψ, hψ, -, htsψ, -, hψ1, -⟩ := (compact_gevrey_cutoffs.2 σ hσ1).1
    (Ioo (-(R - 1)) (R - 1)) (Ioo (-R) R) (Metric.isBounded_Ioo _ _)
    (by rw [closure_Ioo (by linarith [abs_nonneg a₀, abs_nonneg b₀]), interior_Ioo]
        exact Icc_subset_Ioo (by linarith) (by linarith))
  rw [interior_Ioo] at htsψ
  have hψU : tsupport ψ ⊆ U := htsψ
  have hOU : Ioo (-(R - 1)) (R - 1) ⊆ (U : Set ℝ) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hIO : Ioo a₀ b₀ ⊆ Ioo (-(R - 1)) (R - 1) := by
    apply Ioo_subset_Ioo
    · have := neg_abs_le a₀; linarith [abs_nonneg b₀]
    · have := le_abs_self b₀; linarith [abs_nonneg a₀]
  set G : Set SmoothLocal := {v | ∫⁻ x in Ioo a₀ b₀, absoluteEnergy β 0 J₀ v x = ⊤} with hGdef
  have hGm : MeasurableSet G :=
    measurable_setIntegral_absoluteEnergy β J₀ _ (measurableSet_singleton ⊤)
  have hloc : ∀ v : SmoothLocal,
      v ∈ G ↔ cutoffExt ψ hψ hψU (SmoothField.restrict (le_top : U ≤ ⊤) v) ∈ G := by
    intro v
    simp only [hGdef, Set.mem_ofPred_eq]
    rw [intervalEnergy_local hψ hψU isOpen_Ioo hOU hψ1 measurableSet_Ioo hIO β J₀ v]
  -- the canonical circle
  set T := canonicalPatchPeriod U with hTdef
  have hT : 0 < T := canonicalPatchPeriod_pos U
  have hT1 : 1 ≤ T := by
    have h : 0 ≤ sSup ((fun y : ℝ => |y|) '' (U : Set ℝ)) :=
      Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact abs_nonneg y)
    simp only [hTdef, canonicalPatchPeriod]; linarith
  have hcell := patchInCell_canonicalPatchPeriod U hU
  have hmem : ∀ y, |y| < R → -(T / 2) < y ∧ y < T / 2 := by
    intro y hy
    have hyU : y ∈ (U : Set ℝ) := ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    exact hcell (subset_closure hyU)
  have ha := (hmem a₀ (by linarith [abs_nonneg b₀])).1
  have hb' := (hmem b₀ (by linarith [abs_nonneg a₀])).2
  have hgauss := gaussian_interval_divergence H15 H17 p b hp hb sc hsc β hβ σ hσ1 hσ2 T hT1 hT
    a₀ b₀ hab ha hb' J₀
  exact ae_mem_of_locallyGaussianAC p b hp hb sc hsc P hP U hU ψ hψ hψU G hGm hloc hgauss

/-- MO-05, CONDITIONAL on the approved MO-15 (1) and MO-17 statements as explicit hypotheses.
-/
theorem absolute_coefficient_interval_divergence_of_MO15_MO17
    (H15 : MO15ScalarTailStatement) (H17 : MO17AbsoluteTraceStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (hP : LocallyGaussianAC p b hp hb sc hsc P) :
    ∃ E : Set SmoothLocal, MeasurableSet E ∧ P E = 1 ∧
      ∀ u ∈ E, ∀ I : Set ℝ, I.OrdConnected → 0 < volume I →
        ∀ J₀ : ℕ, ∫⁻ x in I, absoluteEnergy β 0 J₀ u x = ⊤ := by
  obtain ⟨σ, hσ1, hσ2⟩ := compact_gevrey_cutoffs.1 p hp
  set E : Set SmoothLocal := {v | ∀ q : ℚ × ℚ, ∀ J₀ : ℕ, q.1 < q.2 →
    ∫⁻ x in Ioo (q.1 : ℝ) (q.2 : ℝ), absoluteEnergy β 0 J₀ v x = ⊤} with hEdef
  have hEm : MeasurableSet E := by
    simp only [hEdef, Set.setOf_forall]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun J₀ => ?_
    exact MeasurableSet.iInter fun _ =>
      measurable_setIntegral_absoluteEnergy β J₀ _ (measurableSet_singleton ⊤)
  have hae : ∀ᵐ v ∂P, v ∈ E := by
    simp only [hEdef, Set.mem_ofPred_eq]
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro J₀
    by_cases hq : q.1 < q.2
    · filter_upwards [ae_interval_divergence H15 H17 p b hp hb sc hsc β hβ σ hσ1 hσ2 P hP
        (q.1 : ℝ) (q.2 : ℝ) (by exact_mod_cast hq) J₀] with v hv
      exact fun _ => hv
    · exact Eventually.of_forall fun v h => absurd h hq
  refine ⟨E, hEm, ?_, ?_⟩
  · rw [← prob_compl_eq_zero_iff hEm]
    exact ae_iff.mp hae
  · intro u hu I hI hpos J₀
    exact lintegral_eq_top_of_rat_Ioo (fun a b hab => hu (a, b) J₀ hab) I hI hpos

end NlsGge.InfiniteVolume.PositiveEnergy.MO05
