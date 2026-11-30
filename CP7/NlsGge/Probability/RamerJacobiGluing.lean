import NlsGge.Probability.RamerJacobiDivergence
import NlsGge.Ramer.DivergenceIdentificationGlobal

/-!
# Gluing measurable local projection limits

Only the generic finite-measure cover lemma is reused from the older Ramer
implementation. No coordinate-Hilbert/C² Ramer theorem is applied. The local
L² data here must be constructed by H-C¹ localization before this gluing step
can prove existence at the approved Jacobi regularity.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Probability.RamerJacobiGluing

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- A countable measurable cover with a.e.-compatible real representatives
has a single measurable representative. All null-set replacements are explicit. -/
theorem exists_measurable_gluing (U : ℕ → Set Ω)
    (hU : ∀ k, MeasurableSet (U k)) (hcov : ∀ x, ∃ k, x ∈ U k)
    (d : ℕ → Ω → ℝ) (hd : ∀ k, AEStronglyMeasurable (d k) μ)
    (hoverlap : ∀ i j, d i =ᵐ[μ.restrict (U i ∩ U j)] d j) :
    ∃ g : Ω → ℝ, Measurable g ∧ ∀ k, g =ᵐ[μ.restrict (U k)] d k := by
  classical
  let v : ℕ → Ω → ℝ := fun k => (hd k).mk (d k)
  let g : Ω → ℝ := fun x => v (Nat.find (hcov x)) x
  have hgm : Measurable g := Measurable.find (p := fun k x => x ∈ U k)
    (fun k => (hd k).stronglyMeasurable_mk.measurable) hU hcov
  have hall : ∀ᵐ x ∂μ, ∀ i j, x ∈ U i ∩ U j → d i x = d j x := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    exact (ae_restrict_iff' ((hU i).inter (hU j))).mp (hoverlap i j)
  have hrep : ∀ᵐ x ∂μ, ∀ k, d k x = v k x :=
    ae_all_iff.mpr (fun k => (hd k).ae_eq_mk)
  refine ⟨g, hgm, fun k => ?_⟩
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_of_ae hrep,
    ae_restrict_mem (hU k)] with x hx hxr hxU
  exact (hxr (Nat.find (hcov x))).symm.trans
    (hx _ k ⟨Nat.find_spec (hcov x), hxU⟩)

/-- Restriction preserves an L² seminorm limit without introducing a new
σ-algebra or changing the representative. -/
theorem tendsto_eLpNorm_restrict_of_subset
    {a : ℕ → Ω → ℝ} {d : Ω → ℝ} {U V : Set Ω} (hUV : U ⊆ V)
    (h : Tendsto (fun n => eLpNorm (a n - d) 2 (μ.restrict V)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (a n - d) 2 (μ.restrict U)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.of_forall fun n => eLpNorm_mono_measure (a n - d)
      (Measure.restrict_mono hUV le_rfl))

/-- Overlap agreement is deduced from the local convergence of the SAME
sequence; it is not an assumption of the subsequent gluing theorem. -/
theorem local_l2_limits_ae_eq (U : ℕ → Set Ω) (a : ℕ → Ω → ℝ) (d : ℕ → Ω → ℝ)
    (h : ∀ k, Tendsto (fun n => eLpNorm (a n - d k) 2 (μ.restrict (U k))) atTop (𝓝 0))
    (i j : ℕ) : d i =ᵐ[μ.restrict (U i ∩ U j)] d j := by
  have hi := tendsto_eLpNorm_restrict_of_subset μ (Set.inter_subset_left (s := U i) (t := U j)) (h i)
  have hj := tendsto_eLpNorm_restrict_of_subset μ (Set.inter_subset_right (s := U i) (t := U j)) (h j)
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hi)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hj)

/-- Local L² limits glue on a countable cover to convergence in measure,
without a global L² assumption on either the sequence or its limit. -/
theorem exists_glued_tendstoInMeasure [IsFiniteMeasure μ]
    (U : ℕ → Set Ω) (hU : ∀ k, MeasurableSet (U k))
    (hcov : ∀ x, ∃ k, x ∈ U k) (a : ℕ → Ω → ℝ) (d : ℕ → Ω → ℝ)
    (hd : ∀ k, AEStronglyMeasurable (d k) μ)
    (h : ∀ k, Tendsto (fun n => eLpNorm (a n - d k) 2 (μ.restrict (U k))) atTop (𝓝 0)) :
    ∃ g : Ω → ℝ, Measurable g ∧ (∀ k, g =ᵐ[μ.restrict (U k)] d k) ∧
      TendstoInMeasure μ a atTop g := by
  obtain ⟨g, hgm, hgd⟩ := exists_measurable_gluing μ U hU hcov d hd
    (local_l2_limits_ae_eq μ U a d h)
  refine ⟨g, hgm, hgd, ?_⟩
  apply NlsGge.Ramer.tendstoInMeasure_of_indicator_cover U hU hcov a g
  intro k
  have heq (n : ℕ) :
      eLpNorm ((U k).indicator (fun x => a n x - g x)) 2 μ =
        eLpNorm (a n - d k) 2 (μ.restrict (U k)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hU k)]
    apply eLpNorm_congr_ae
    filter_upwards [hgd k] with x hx
    simp only [Pi.sub_apply, hx]
  exact (h k).congr' (Filter.Eventually.of_forall fun n => (heq n).symm)

/-- Global convergence in measure implies convergence in measure on every
restriction. This is a measure inequality, not an assertion about topology. -/
theorem tendstoInMeasure_restrict {a : ℕ → Ω → ℝ} {d : Ω → ℝ}
    (h : TendstoInMeasure μ a atTop d) (V : Set Ω) :
    TendstoInMeasure (μ.restrict V) a atTop d := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hε)
    (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.of_forall fun n => Measure.restrict_le_self _)

/-- The glued representative satisfies both approved source subsequence
clauses on EVERY restricted set. The local L² convergences still need the
actual cutoff construction; this theorem supplies only the measure gluing. -/
theorem exists_glued_projectionLimit [IsFiniteMeasure μ]
    (U : ℕ → Set Ω) (hU : ∀ k, MeasurableSet (U k))
    (hcov : ∀ x, ∃ k, x ∈ U k) (a : ℕ → Ω → ℝ)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (d : ℕ → Ω → ℝ) (hd : ∀ k, AEStronglyMeasurable (d k) μ)
    (h : ∀ k, Tendsto (fun n => eLpNorm (a n - d k) 2 (μ.restrict (U k))) atTop (𝓝 0)) :
    ∃ g : Ω → ℝ, Measurable g ∧ (∀ k, g =ᵐ[μ.restrict (U k)] d k) ∧
      ∀ V : Set Ω, RamerJacobiProbe.ProjectionLimit μ a V g := by
  obtain ⟨g, hgm, hgd, ht⟩ := exists_glued_tendstoInMeasure μ U hU hcov a d hd h
  exact ⟨g, hgm, hgd, fun V => RamerJacobiProbe.ProjectionLimit.of_tendstoInMeasure μ
    (fun n => (ha n).restrict) (tendstoInMeasure_restrict μ ht V)⟩


/-- An already glued representative is the limit in measure of ANY sequence
having the same local L² limits. This will retain the same representative
when the dual CM basis changes. -/
theorem tendstoInMeasure_of_local_ae_l2 [IsFiniteMeasure μ]
    (U : ℕ → Set Ω) (hU : ∀ k, MeasurableSet (U k))
    (hcov : ∀ x, ∃ k, x ∈ U k) (a : ℕ → Ω → ℝ)
    (d : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hgd : ∀ k, g =ᵐ[μ.restrict (U k)] d k)
    (h : ∀ k, Tendsto (fun n => eLpNorm (a n - d k) 2 (μ.restrict (U k))) atTop (𝓝 0)) :
    TendstoInMeasure μ a atTop g := by
  apply NlsGge.Ramer.tendstoInMeasure_of_indicator_cover U hU hcov a g
  intro k
  have heq (n : ℕ) : eLpNorm ((U k).indicator (fun x => a n x - g x)) 2 μ =
      eLpNorm (a n - d k) 2 (μ.restrict (U k)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hU k)]
    apply eLpNorm_congr_ae
    filter_upwards [hgd k] with x hx
    simp only [Pi.sub_apply, hx]
  exact (h k).congr' (Filter.Eventually.of_forall fun n => (heq n).symm)

/-- A family of local projection sequences has ONE measurable glued
representative when all sequences have the same local L² limits. The index
may be all actual dual CM bases, with no countability assumption on that
family. Only the open localization cover is countable. -/
theorem exists_glued_all_projectionLimits [IsFiniteMeasure μ]
    {B : Type*} [Nonempty B]
    (U : ℕ → Set Ω) (hU : ∀ k, MeasurableSet (U k))
    (hcov : ∀ x, ∃ k, x ∈ U k) (a : B → ℕ → Ω → ℝ)
    (ha : ∀ b n, AEStronglyMeasurable (a b n) μ)
    (d : ℕ → Ω → ℝ) (hd : ∀ k, AEStronglyMeasurable (d k) μ)
    (h : ∀ b k, Tendsto (fun n => eLpNorm (a b n - d k) 2 (μ.restrict (U k))) atTop (𝓝 0)) :
    ∃ g : Ω → ℝ, Measurable g ∧ (∀ k, g =ᵐ[μ.restrict (U k)] d k) ∧
      ∀ (b : B) (V : Set Ω), RamerJacobiProbe.ProjectionLimit μ (a b) V g := by
  classical
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨g, hgm, hgd⟩ := exists_measurable_gluing μ U hU hcov d hd
    (local_l2_limits_ae_eq μ U (a b) d (h b))
  refine ⟨g, hgm, hgd, fun c V => ?_⟩
  apply RamerJacobiProbe.ProjectionLimit.of_tendstoInMeasure μ (fun n => (ha c n).restrict)
  apply tendstoInMeasure_restrict μ
  exact tendstoInMeasure_of_local_ae_l2 μ U hU hcov (a c) d g hgd (h c)

end NlsGge.Probability.RamerJacobiGluing
