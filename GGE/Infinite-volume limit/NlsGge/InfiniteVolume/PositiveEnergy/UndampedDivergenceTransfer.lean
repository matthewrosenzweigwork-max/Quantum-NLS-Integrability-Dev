import NlsGge.InfiniteVolume.Specification.GaussianClass
import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceRiccati

/-!
# MO-06 helper (signed worker): transfer through `LocallyGaussianAC`

`proof:MO-06`, last sentence of the first paragraph: "One-sided local absolute continuity
transfers it to `P`."  The fixed-point derivative-sum event
`∑_j ω_j |u^{(j)}(x)|² = ∞` is determined by the restriction to the bounded patch
`(x-1, x+1)`; an almost-sure statement for the physical Gaussian on one auxiliary torus
(hypothesis `hG`, to be supplied by MO-17, `physicalGaussian_completed_jet_trace`) therefore
passes to every `P` with `LocallyGaussianAC`.  Depends on DEF-GAUSSIAN-CLASS admission.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Specification NlsGge.Signed NlsGge.Signed.Periodic

/-- The extended weighted derivative square sum at the point `x`. -/
noncomputable def derivSum (p a b : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j f x‖ ^ 2)

theorem iteratedDeriv_restrict_toFun {U : TopologicalSpace.Opens ℝ} {x : ℝ}
    (hx : x ∈ (U : Set ℝ)) (u : SmoothLocal) (j : ℕ) :
    iteratedDeriv j (SmoothField.restrict (le_top : U ≤ ⊤) u).toFun x =
      iteratedDeriv j u.toFun x := by
  have hev : (SmoothField.restrict (le_top : U ≤ ⊤) u).toFun =ᶠ[nhds x] u.toFun :=
    Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hx) (fun y hy => by
      simp [SmoothField.restrict, Set.indicator_of_mem hy])
  exact hev.iteratedDeriv_eq j

theorem measurable_derivSum_patch {U : TopologicalSpace.Opens ℝ} {x : ℝ} (hx : x ∈ (U : Set ℝ))
    (p a b : ℝ) :
    Measurable (fun w : SmoothField U => derivSum p a b w.toFun x) := by
  unfold derivSum
  refine Measurable.tsum fun j => Measurable.const_mul ?_ _
  have hc : Continuous (fun w : SmoothField U => iteratedDeriv j w.toFun x) := by
    have := (continuous_eval_const (⟨x, hx⟩ : (U : Set ℝ))).comp
      (SmoothField.continuous_jet (U := U) j)
    exact this
  exact ((hc.norm.pow 2).measurable).ennreal_ofReal

/-- Transfer of an almost-sure fixed-point statement from the auxiliary-torus Gaussian to `P`. -/
theorem ae_derivSum_top_of_locallyGaussianAC
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (P : Measure SmoothLocal) (hP : LocallyGaussianAC p b hp hb sc hsc P) (x : ℝ)
    (hG : ∀ (T : ℝ) (hT : 0 < T),
      ∀ᵐ u ∂(physicalGaussianLaw p b hp hb sc hsc T hT),
        derivSum p 0 b u.val.toFun x = ⊤) :
    ∀ᵐ v ∂P, derivSum p 0 b v.toFun x = ⊤ := by
  let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (x - 1) (x + 1), isOpen_Ioo⟩
  have hx : x ∈ (U : Set ℝ) := ⟨by linarith, by linarith⟩
  have hbdd : Bornology.IsBounded (U : Set ℝ) := Metric.isBounded_Ioo _ _
  have hT : 0 < canonicalPatchPeriod U := canonicalPatchPeriod_pos U
  set T : ℝ := canonicalPatchPeriod U with hTdef
  have hAC := hP U hbdd
  set A : Set (SmoothField U) := {w | derivSum p 0 b w.toFun x = ⊤} with hA
  have hAm : MeasurableSet A := (measurable_derivSum_patch hx p 0 b) (measurableSet_singleton ⊤)
  have hfm : Measurable (SmoothField.restrict (le_top : U ≤ ⊤) : SmoothLocal → SmoothField U) :=
    (smooth_structure_maps_measurable.1 (le_top : U ≤ ⊤))
  have hμ : LocalGaussianReference p b hp hb sc hsc U T hT Aᶜ = 0 := by
    unfold LocalGaussianReference
    rw [Measure.map_apply (measurable_periodicPatchRestriction U T) hAm.compl]
    have := hG T hT
    rw [ae_iff] at this
    refine measure_mono_null (fun u hu => ?_) this
    simp only [Set.mem_preimage, hA, Set.mem_compl_iff, Set.mem_setOf_eq] at hu ⊢
    intro hS
    apply hu
    simpa only [derivSum, iteratedDeriv_restrict_toFun hx] using hS
  have h0 : patchRestriction P U Aᶜ = 0 := hAC hμ
  unfold patchRestriction at h0
  rw [Measure.map_apply hfm hAm.compl] at h0
  rw [ae_iff]
  refine measure_mono_null (fun v hv => ?_) h0
  simp only [Set.mem_preimage, hA, Set.mem_compl_iff, Set.mem_setOf_eq] at hv ⊢
  intro hS
  apply hv
  simpa only [derivSum, iteratedDeriv_restrict_toFun hx] using hS

end NlsGge.InfiniteVolume.PositiveEnergy
