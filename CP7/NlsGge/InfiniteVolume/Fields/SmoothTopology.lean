import NlsGge.InfiniteVolume.Fields.Smooth

/-!
# DEF-SMOOTH obligations: structure maps and separability

Companion of the admitted `Fields/Smooth.lean` (not edited).  Proves

* `SecondCountableTopology SmoothLocal` (instance `instSecondCountableSmoothLocal`), by the
  inducing embedding into the countable product of the second countable spaces `C(ℝ, ℂ)`;
* obligation O2: continuity (`smooth_structure_maps_continuous`) and Borel measurability
  (`smooth_structure_maps_measurable`, including joint measurability of translation for the
  product σ-algebra) of `restrict`, `phaseRotate` and `translate`.

The completeness / metrization obligation O1 is in `Fields/SmoothMetric.lean`.
-/

set_option autoImplicit false
open scoped ContDiff Topology

namespace NlsGge.InfiniteVolume

instance instLocallyCompactTop : LocallyCompactSpace (((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
  (Homeomorph.Set.univ ℝ).isOpenEmbedding.locallyCompactSpace

instance instSecondCountableSmoothLocal : SecondCountableTopology SmoothLocal := by
  have h : Topology.IsInducing (fun (u : SmoothLocal) (k : ℕ) => u.jet k) := ⟨rfl⟩
  exact h.secondCountableTopology

namespace SmoothField

variable {U : TopologicalSpace.Opens ℝ}

theorem continuous_jet (k : ℕ) : Continuous (fun u : SmoothField U => u.jet k) := by
  have h : Continuous (fun (u : SmoothField U) (k : ℕ) => u.jet k) := continuous_induced_dom
  exact (continuous_apply k).comp h

theorem continuous_iff_jet {X : Type*} [TopologicalSpace X] (f : X → SmoothField U) :
    Continuous f ↔ ∀ k : ℕ, Continuous (fun x => (f x).jet k) := by
  constructor
  · intro h k; exact (continuous_jet k).comp h
  · intro h
    exact continuous_induced_rng.2 (continuous_pi h)

/-- the inclusion of the subspaces `V ⊆ U` as a continuous map -/
def inclMap {V : TopologicalSpace.Opens ℝ} (h : V ≤ U) : C((V : Set ℝ), (U : Set ℝ)) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

theorem jet_restrict {V : TopologicalSpace.Opens ℝ} (h : V ≤ U) (u : SmoothField U) (k : ℕ) :
    (restrict h u).jet k = (u.jet k).comp (inclMap h) := by
  ext x
  have hx : (x : ℝ) ∈ (V : Set ℝ) := x.2
  have hev : (restrict h u).toFun =ᶠ[nhds (x : ℝ)] u.toFun :=
    Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hx) (fun y hy => by
      simp [restrict, Set.indicator_of_mem hy])
  simp only [jet, ContinuousMap.coe_mk, ContinuousMap.comp_apply, inclMap, Set.inclusion]
  exact hev.iteratedDeriv_eq k

theorem jet_phaseRotate (θ : ℝ) (u : SmoothField U) (k : ℕ) :
    (phaseRotate θ u).jet k = Complex.exp (θ * Complex.I) • u.jet k := by
  ext x
  have hx : (x : ℝ) ∈ (U : Set ℝ) := x.2
  have hc : ContDiffAt ℝ k u.toFun (x : ℝ) :=
    (u.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  simp only [jet, phaseRotate, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
  exact iteratedDeriv_const_mul _ hc

theorem jet_translate (h : ℝ) (u : SmoothLocal) (k : ℕ) (x : ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)) :
    (translate h u).jet k x = u.jet k ⟨(x : ℝ) + h, Set.mem_univ _⟩ := by
  simp only [jet, translate, ContinuousMap.coe_mk]
  have := iteratedDeriv_comp_add_const k u.toFun h
  exact congrFun this (x : ℝ)

theorem continuous_restrict {V : TopologicalSpace.Opens ℝ} (h : V ≤ U) :
    Continuous (restrict h : SmoothField U → SmoothField V) := by
  rw [continuous_iff_jet]
  intro k
  simp_rw [jet_restrict]
  exact (ContinuousMap.continuous_precomp (inclMap h)).comp (continuous_jet k)

theorem continuous_phaseRotate :
    Continuous (fun p : ℝ × SmoothField U => phaseRotate p.1 p.2) := by
  rw [continuous_iff_jet]
  intro k
  simp_rw [jet_phaseRotate]
  have h1 : Continuous (fun p : ℝ × SmoothField U => Complex.exp ((p.1 : ℂ) * Complex.I)) := by
    fun_prop
  exact h1.smul ((continuous_jet k).comp continuous_snd)

theorem continuous_translate :
    Continuous (fun p : ℝ × SmoothLocal => translate p.1 p.2) := by
  rw [continuous_iff_jet]
  intro k
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hev : Continuous (fun q : (ℝ × SmoothLocal) × ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) =>
      (q.1.2.jet k) ⟨(q.2 : ℝ) + q.1.1, Set.mem_univ _⟩) := by
    have h1 : Continuous (fun q : (ℝ × SmoothLocal) × ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) =>
        (q.1.2.jet k, (⟨(q.2 : ℝ) + q.1.1, Set.mem_univ _⟩ :
          ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)))) := by
      refine Continuous.prodMk ((continuous_jet k).comp (continuous_snd.comp continuous_fst)) ?_
      exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).add
        (continuous_fst.comp continuous_fst)) _
    exact continuous_eval.comp h1
  refine hev.congr (fun q => ?_)
  simp only [Function.uncurry]
  exact (jet_translate q.1.1 q.1.2 k q.2).symm

end SmoothField

open SmoothField

theorem smooth_structure_maps_continuous :
    (∀ {U V : TopologicalSpace.Opens ℝ} (h : V ≤ U), Continuous (restrict h)) ∧
    (∀ {U : TopologicalSpace.Opens ℝ},
      Continuous (fun p : ℝ × SmoothField U => phaseRotate p.1 p.2)) ∧
    (Continuous (fun p : ℝ × SmoothLocal => SmoothField.translate p.1 p.2)) :=
  ⟨fun h => continuous_restrict h, continuous_phaseRotate, continuous_translate⟩

theorem smooth_structure_maps_measurable :
    (∀ {U V : TopologicalSpace.Opens ℝ} (h : V ≤ U), Measurable (restrict h)) ∧
    (∀ θ : ℝ, ∀ {U : TopologicalSpace.Opens ℝ}, Measurable (phaseRotate (U := U) θ)) ∧
    (∀ h : ℝ, Measurable (SmoothField.translate h)) ∧
    Measurable (fun p : ℝ × SmoothLocal => SmoothField.translate p.1 p.2) := by
  obtain ⟨hr, hp, ht⟩ := smooth_structure_maps_continuous
  refine ⟨fun h => (hr h).measurable, fun θ U => ?_, fun h => ?_, ht.measurable⟩
  · exact (hp.comp (Continuous.prodMk continuous_const continuous_id)).measurable
  · exact (ht.comp (Continuous.prodMk continuous_const continuous_id)).measurable

end NlsGge.InfiniteVolume
