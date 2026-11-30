import NlsGge.InfiniteVolume.Fields.SmoothTopology
import NlsGge.InfiniteVolume.Probability.BorelInverse

/-!
Source-independent smooth-patch topology facts used by ST-06.  A smooth field
on an arbitrary open set is represented by its continuous derivative jets;
the image is closed because locally uniform limits preserve the derivative
relation.
-/

set_option autoImplicit false
open Filter Topology
open scoped ContDiff

namespace NlsGge.InfiniteVolume

namespace SmoothField

variable (U : TopologicalSpace.Opens ℝ)

/-- The sequence of continuous derivative jets. -/
noncomputable def localJetMap (u : SmoothField U) : ℕ → C((U : Set ℝ), ℂ) := fun k => u.jet k

theorem localJetMap_injective : Function.Injective (localJetMap U) := by
  intro u v huv
  apply SmoothField.ext
  funext x
  by_cases hx : x ∈ (U : Set ℝ)
  · have h := congrArg (fun j => j 0 ⟨x, hx⟩) huv
    simpa [localJetMap, SmoothField.jet] using h
  · rw [u.zero_off x hx, v.zero_off x hx]

theorem hasDerivAt_localJet (u : SmoothField U) (k : ℕ) {x : ℝ}
    (hx : x ∈ (U : Set ℝ)) :
    HasDerivAt (iteratedDeriv k u.toFun) (iteratedDeriv (k + 1) u.toFun x) x := by
  have hd := u.contDiffOn.differentiableOn_iteratedDerivWithin
    (m := k) (by exact_mod_cast WithTop.coe_lt_top k) U.isOpen.uniqueDiffOn
  have heq : iteratedDerivWithin k u.toFun (U : Set ℝ) =ᶠ[𝓝 x]
      iteratedDeriv k u.toFun :=
    Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hx)
      (fun y hy => iteratedDerivWithin_of_isOpen U.isOpen hy)
  have hd' := ((hd x hx).differentiableAt (U.isOpen.mem_nhds hx)).congr_of_eventuallyEq heq.symm
  rw [iteratedDeriv_succ]
  exact hd'.hasDerivAt

theorem isClosed_range_localJetMap :
    IsClosed (Set.range (localJetMap U)) := by
  classical
  letI : LocallyCompactSpace (U : Set ℝ) :=
    U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  apply IsSeqClosed.isClosed
  intro f g hf hfg
  choose u hu using hf
  have hconv (k : ℕ) : Tendsto (fun n => (u n).jet k) atTop (𝓝 (g k)) := by
    have hh := (continuous_apply k).tendsto g |>.comp hfg
    have heq : f = fun n => localJetMap U (u n) := funext fun n => (hu n).symm
    simpa only [heq, localJetMap, Function.comp_def] using hh
  let G : ℕ → ℝ → ℂ := fun k x => if hx : x ∈ (U : Set ℝ) then g k ⟨x, hx⟩ else 0
  have hloc (k : ℕ) : TendstoLocallyUniformlyOn
      (fun n => iteratedDeriv k (u n).toFun) (G k) atTop (U : Set ℝ) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    simpa [G, Function.comp_def, SmoothField.jet] using
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (hconv k))
  have hderiv (k : ℕ) {x : ℝ} (hx : x ∈ (U : Set ℝ)) :
      HasDerivAt (G k) (G (k + 1) x) x :=
    hasDerivAt_of_tendstoLocallyUniformlyOn U.isOpen (hloc (k + 1))
      (Filter.Eventually.of_forall fun n y hy => hasDerivAt_localJet U (u n) k hy)
      (fun y hy => (hloc k).tendsto_at hy) hx
  have hiter (k : ℕ) : Set.EqOn
      (iteratedDerivWithin k (G 0) (U : Set ℝ)) (G k) (U : Set ℝ) := by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro x hx
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hx),
        (hderiv k hx).hasDerivWithinAt.derivWithin (U.isOpen.uniqueDiffWithinAt hx)]
  have hsm : ContDiffOn ℝ ∞ (G 0) (U : Set ℝ) := by
    apply contDiffOn_of_differentiableOn_deriv
    intro k _
    have hd : DifferentiableOn ℝ (G k) (U : Set ℝ) :=
      fun x hx => (hderiv k hx).differentiableAt.differentiableWithinAt
    exact hd.congr (hiter k)
  let w : SmoothField U := ⟨G 0, hsm, fun x hx => by
    exact dite_eq_right_iff.mpr (fun h => (hx h).elim)⟩
  refine ⟨w, ?_⟩
  funext k
  ext x
  change iteratedDeriv k w.toFun x = g k x
  rw [← iteratedDerivWithin_of_isOpen U.isOpen x.property]
  exact (hiter k x.property).trans (by simp [G])

/-- Polishness of the declared derivative-on-compacts topology for every open
domain, including the empty open set. -/
theorem polishSpace_smoothField : PolishSpace (SmoothField U) := by
  letI : LocallyCompactSpace (U : Set ℝ) :=
    U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have he : Topology.IsEmbedding (localJetMap U) :=
    ⟨⟨rfl⟩, localJetMap_injective U⟩
  exact (Topology.IsClosedEmbedding.mk he (isClosed_range_localJetMap U)).polishSpace

end SmoothField

/-- Evaluation on a countable dense subset of an open domain is a continuous
injective map into a countable product of complex lines. -/
def denseEvaluationMap (U : TopologicalSpace.Opens ℝ) (D : Set U)
    (u : SmoothField U) : D → ℂ := fun x => u.toFun x.1

theorem continuous_denseEvaluationMap (U : TopologicalSpace.Opens ℝ)
    (D : Set U) : Continuous (denseEvaluationMap U D) := by
  apply continuous_pi
  intro x
  have he : Continuous (fun u : SmoothField U => (u.jet 0) x) :=
    (continuous_eval_const x.1).comp (SmoothField.continuous_jet 0)
  exact he.congr fun u => by simp [denseEvaluationMap, SmoothField.jet]

theorem injective_denseEvaluationMap (U : TopologicalSpace.Opens ℝ)
    (D : Set U) (hD : Dense D) :
    Function.Injective (denseEvaluationMap U D) := by
  intro u v huv
  apply SmoothField.ext
  funext x
  by_cases hx : x ∈ (U : Set ℝ)
  · have hd : Set.EqOn (u.jet 0) (v.jet 0) D := by
      intro y hy
      have h := congrFun huv ⟨y, hy⟩
      simpa [denseEvaluationMap, SmoothField.jet] using h
    have hfun : ⇑(u.jet 0) = ⇑(v.jet 0) :=
      Continuous.ext_on hD (u.jet 0).continuous (v.jet 0).continuous hd
    have heq : u.jet 0 = v.jet 0 := by
      ext x
      exact congrFun hfun x
    have h := congrArg (fun f : C((U : Set ℝ), ℂ) => f ⟨x, hx⟩) heq
    simpa [SmoothField.jet] using h
  · rw [u.zero_off x hx, v.zero_off x hx]

theorem smoothField_borel_generated_by_dense_evaluations
    (U : TopologicalSpace.Opens ℝ) (D : Set U) (hD : D.Countable)
    (hd : Dense D) :
    MeasurableSpace.comap (denseEvaluationMap U D) (borel (D → ℂ)) =
      borel (SmoothField U) := by
  letI : Countable D := hD.to_subtype
  letI : PolishSpace (SmoothField U) := SmoothField.polishSpace_smoothField U
  let he : MeasurableEmbedding (denseEvaluationMap U D) :=
    (continuous_denseEvaluationMap U D).measurable.measurableEmbedding
      (injective_denseEvaluationMap U D hd)
  simpa only [← BorelSpace.measurable_eq (α := D → ℂ),
    ← BorelSpace.measurable_eq (α := SmoothField U)] using he.comap_eq

theorem exists_countable_dense_evaluation_set :
    ∀ U : TopologicalSpace.Opens ℝ,
      ∃ D : Set U, D.Countable ∧ Dense D ∧
        MeasurableSpace.comap (denseEvaluationMap U D) (borel (D → ℂ)) =
          borel (SmoothField U) := by
  intro U
  letI : SecondCountableTopology (U : Set ℝ) := by infer_instance
  obtain ⟨D, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense (U : Set ℝ)
  exact ⟨D, hcount, hdense,
    smoothField_borel_generated_by_dense_evaluations U D hcount hdense⟩

end NlsGge.InfiniteVolume
