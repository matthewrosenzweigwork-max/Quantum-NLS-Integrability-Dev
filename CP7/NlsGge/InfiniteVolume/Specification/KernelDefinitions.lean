import NlsGge.InfiniteVolume.Specification.Exterior
import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.Probability.Disintegration
import NlsGge.Probability.TotalVariationDefinitions
import NlsGge.Probability.CameronMartin
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Hierarchy.Positive.Densities

/-!
# DEF-LOCAL-KERNEL: literal scalar and normalization helpers (DRAFT / PARTIAL)


These helpers do not construct the source GaussianCollarKernel. The actual
smooth Gaussian prerequisite is not installed. The round-11 continuation below
constructs standard-Borel smooth patches and literal compatibility/cutoff/domain
infrastructure, pending independent review and the physical realization bridges.
No arbitrary reference law, compatibility map or support/version set is
substituted for that missing construction. The generic measure helpers below
are formulas only, not a claimed Gaussian or probability-kernel realization.
-/

set_option autoImplicit false
noncomputable section

attribute [local instance] Classical.propDecidable

namespace NlsGge.Specification

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Hierarchy.Positive
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The j-th nonlinear charge remainder, with its actual full charge. -/
def relativeNonlinearTerm (s : ℕ → ℝ) (T : ℝ) (u : ℝ → ℂ) (j : ℕ) : ℝ :=
  s j * (periodCharge j T u - ∫ x in (0 : ℝ)..T, ‖iteratedDeriv j u x‖ ^ 2)

/-- Convergence domain for the real nonlinear series. FP-10 must establish this
on the source weighted domain; this predicate does not assert that theorem. -/
def HasRelativeScalar (s : ℕ → ℝ) (T : ℝ) (u : ℝ → ℂ) : Prop :=
  Summable (relativeNonlinearTerm s T u)

/-- Relative fixed-period scalar on its proved-convergence domain, for the
source's fixed `S = W + a₀ + a₂r²`. The compensation is negative here, so its
contribution to exp(-V) has positive sign. No totalized divergent sum is used. -/
def relativeScalarOnDomain (β : ℕ → ℝ) (a₀ a₂ T : ℝ) (u : ℝ → ℂ)
    (_hsum : HasRelativeScalar (physicalCorrection β a₀ a₂) T u) : ℝ :=
  (∑' j : ℕ, relativeNonlinearTerm (physicalCorrection β a₀ a₂) T u j) -
    a₀ * periodCharge 0 T u - a₂ * periodCharge 1 T u

section NormalizationFormulas

variable {C V : Type*} [MeasurableSpace C] [MeasurableSpace V]

/-- Positive scalar likelihood attached to an already constructed local potential. -/
def collarWeight (Φ : C → V → ℝ) (c : C) (v : V) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-Φ c v))

/-- The normalizer before any finiteness assertion or real conversion. -/
def collarNormalizer (q : Kernel C V) (Φ : C → V → ℝ) (c : C) : ℝ≥0∞ :=
  ∫⁻ v, collarWeight Φ c v ∂q c

/-- Literal good-set formula: full admissible fiber, positive finite normalization,
and the countably fixed support/version events. Borelness and full Gaussian
measure of this set are obligations, not constructor hypotheses. -/
def goodCollarSet (q : Kernel C V) (Φ : C → V → ℝ)
    (admissible : Set (C × V)) (versions : ℕ → Set C) : Set C :=
  {c | q c {v | (c, v) ∈ admissible} = 1 ∧
    0 < collarNormalizer q Φ c ∧ collarNormalizer q Φ c < ⊤ ∧
    ∀ n : ℕ, c ∈ versions n}

/-- Normalized interior measure on the good set and the specified zero-interior
point mass elsewhere. This is a measure-valued formula; the source Borel Markov
kernel still requires the actual local potential, good sets and measurability.
No positive/finite normalizer proof is assumed as a parameter. -/
def normalizedCollarMeasure (q : Kernel C V) (Φ : C → V → ℝ)
    (admissible : Set (C × V)) (versions : ℕ → Set C) (zeroInterior : V) (c : C) :
    Measure V :=
  if c ∈ goodCollarSet q Φ admissible versions then
    (collarNormalizer q Φ c)⁻¹ • (q c).withDensity (collarWeight Φ c)
  else Measure.dirac zeroInterior

end NormalizationFormulas

/-! ## Gaussian-independent patch, concatenation, cutoff and scalar-domain infrastructure

Source: `04_specification_uniqueness.tex:81–101,354–366`.
These supporting results use the actual admitted smooth patch carrier and prove
all their displayed generic prerequisites. The compact-cell encoding below is
not asserted to be a global periodic field. The physical circle realization,
FP-10 convergence bridge, actual Gaussian disintegration and SP-01 normalization
remain open. The full source GaussianCollarKernel is not defined in this file.
-/

open Set Filter
open scoped ContDiff Topology

variable (U : TopologicalSpace.Opens ℝ)

/-- The existing smooth patch carrier embeds by its sequence of continuous jets. -/
def patchJets (u : SmoothField U) (k : ℕ) : C((U : Set ℝ), ℂ) := u.jet k

lemma patchJets_injective : Function.Injective (patchJets U) := by
  intro u v h
  apply SmoothField.ext
  funext x
  by_cases hx : x ∈ (U : Set ℝ)
  · have hh := congrArg (fun g => g 0 ⟨x, hx⟩) h
    simpa [patchJets, SmoothField.jet] using hh
  · rw [u.zero_off x hx, v.zero_off x hx]

lemma hasDerivAt_patchJet (u : SmoothField U) (k : ℕ) {x : ℝ} (hx : x ∈ (U : Set ℝ)) :
    HasDerivAt (iteratedDeriv k u.toFun) (iteratedDeriv (k + 1) u.toFun x) x := by
  have hd := u.contDiffOn.differentiableOn_iteratedDerivWithin
    (m := k) (by exact_mod_cast WithTop.coe_lt_top k) U.isOpen.uniqueDiffOn
  have heq : iteratedDerivWithin k u.toFun (U : Set ℝ) =ᶠ[𝓝 x] iteratedDeriv k u.toFun :=
    Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hx)
      (fun y hy => iteratedDerivWithin_of_isOpen U.isOpen hy)
  have hd' := ((hd x hx).differentiableAt (U.isOpen.mem_nhds hx)).congr_of_eventuallyEq heq.symm
  rw [iteratedDeriv_succ]
  exact hd'.hasDerivAt

lemma isClosed_range_patchJets : IsClosed (Set.range (patchJets U)) := by
  let : LocallyCompactSpace (U : Set ℝ) := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  classical
  apply IsSeqClosed.isClosed
  intro f g hf hfg
  choose u hu using hf
  have hconv (k : ℕ) : Tendsto (fun n => (u n).jet k) atTop (𝓝 (g k)) := by
    have hh := (continuous_apply k).tendsto g |>.comp hfg
    have heq : f = fun n => patchJets U (u n) := funext fun n => (hu n).symm
    simpa only [heq, patchJets, Function.comp_def] using hh
  let G : ℕ → ℝ → ℂ := fun k x => if hx : x ∈ (U : Set ℝ) then g k ⟨x, hx⟩ else 0
  have hloc (k : ℕ) : TendstoLocallyUniformlyOn
      (fun n => iteratedDeriv k (u n).toFun) (G k) atTop (U : Set ℝ) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    simpa [G, Function.comp_def, SmoothField.jet] using
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (hconv k))
  have hderiv (k : ℕ) {x : ℝ} (hx : x ∈ (U : Set ℝ)) :
      HasDerivAt (G k) (G (k + 1) x) x :=
    hasDerivAt_of_tendstoLocallyUniformlyOn U.isOpen (hloc (k + 1))
      (Filter.Eventually.of_forall fun n y hy => hasDerivAt_patchJet U (u n) k hy)
      (fun y hy => (hloc k).tendsto_at hy) hx
  have hiter (k : ℕ) : Set.EqOn (iteratedDerivWithin k (G 0) (U : Set ℝ)) (G k) U := by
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

instance instPolishSmoothPatch : PolishSpace (SmoothField U) := by
  let : LocallyCompactSpace (U : Set ℝ) := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have he : Topology.IsEmbedding (patchJets U) := ⟨⟨rfl⟩, patchJets_injective U⟩
  exact (Topology.IsClosedEmbedding.mk he (isClosed_range_patchJets U)).polishSpace

instance instStandardBorelSmoothPatch : StandardBorelSpace (SmoothField U) := inferInstance


/-- Pair of restrictions, with the first factor reserved for observed exterior data. -/
def patchRestrictionPair {U V Z : TopologicalSpace.Opens ℝ} (hV : V ≤ U) (hZ : Z ≤ U)
    (u : SmoothField U) : SmoothField V × SmoothField Z :=
  (SmoothField.restrict hV u, SmoothField.restrict hZ u)

lemma continuous_patchRestrictionPair {U V Z : TopologicalSpace.Opens ℝ}
    (hV : V ≤ U) (hZ : Z ≤ U) : Continuous (patchRestrictionPair hV hZ) :=
  (SmoothField.continuous_restrict hV).prodMk (SmoothField.continuous_restrict hZ)

lemma patchRestrictionPair_injective {U V Z : TopologicalSpace.Opens ℝ}
    (hV : V ≤ U) (hZ : Z ≤ U) (hdense : (U : Set ℝ) ⊆ closure ((V : Set ℝ) ∪ Z)) :
    Function.Injective (patchRestrictionPair hV hZ) := by
  intro u v huv
  have heq : Set.EqOn u.toFun v.toFun ((V : Set ℝ) ∪ Z) := by
    intro x hx
    rcases hx with hx | hx
    · have h := congrArg (fun q => q.1.toFun x) huv
      simpa [patchRestrictionPair, SmoothField.restrict, Set.indicator_of_mem hx] using h
    · have h := congrArg (fun q => q.2.toFun x) huv
      simpa [patchRestrictionPair, SmoothField.restrict, Set.indicator_of_mem hx] using h
  have heqU := heq.of_subset_closure u.contDiffOn.continuousOn v.contDiffOn.continuousOn
    (Set.union_subset hV hZ) hdense
  apply SmoothField.ext
  funext x
  by_cases hx : x ∈ (U : Set ℝ)
  · exact heqU hx
  · rw [u.zero_off x hx, v.zero_off x hx]

/-- Compatibility is exactly the image of restriction of a genuine smooth patch. -/
def patchCompatibility {U V Z : TopologicalSpace.Opens ℝ} (hV : V ≤ U) (hZ : Z ≤ U) :
    Set (SmoothField V × SmoothField Z) := Set.range (patchRestrictionPair hV hZ)

lemma measurableEmbedding_patchRestrictionPair {U V Z : TopologicalSpace.Opens ℝ}
    (hV : V ≤ U) (hZ : Z ≤ U) (hdense : (U : Set ℝ) ⊆ closure ((V : Set ℝ) ∪ Z)) :
    MeasurableEmbedding (patchRestrictionPair hV hZ) :=
  (continuous_patchRestrictionPair hV hZ).measurable.measurableEmbedding
    (patchRestrictionPair_injective hV hZ hdense)

lemma measurableSet_patchCompatibility {U V Z : TopologicalSpace.Opens ℝ}
    (hV : V ≤ U) (hZ : Z ≤ U) (hdense : (U : Set ℝ) ⊆ closure ((V : Set ℝ) ∪ Z)) :
    MeasurableSet (patchCompatibility hV hZ) :=
  (measurableEmbedding_patchRestrictionPair hV hZ hdense).measurableSet_range

/-- The source concatenation, defined only on compatible pairs, with both inverse laws. -/
def patchConcatenationEquiv {U V Z : TopologicalSpace.Opens ℝ}
    (hV : V ≤ U) (hZ : Z ≤ U) (hdense : (U : Set ℝ) ⊆ closure ((V : Set ℝ) ∪ Z)) :
    SmoothField U ≃ᵐ patchCompatibility hV hZ :=
  (measurableEmbedding_patchRestrictionPair hV hZ hdense).equivRange

lemma patchRestrictionPair_concatenation {U V Z : TopologicalSpace.Opens ℝ}
    (hV : V ≤ U) (hZ : Z ≤ U) (hdense : (U : Set ℝ) ⊆ closure ((V : Set ℝ) ∪ Z))
    (cv : patchCompatibility hV hZ) :
    patchRestrictionPair hV hZ ((patchConcatenationEquiv hV hZ hdense).symm cv) = cv.val := by
  have h := congrArg Subtype.val ((patchConcatenationEquiv hV hZ hdense).apply_symm_apply cv)
  have hv := congrArg Subtype.val
    ((measurableEmbedding_patchRestrictionPair hV hZ hdense).equivRange_apply
      ((patchConcatenationEquiv hV hZ hdense).symm cv))
  exact hv.symm.trans h

namespace CollaredRegion

def interiorPatch (r : CollaredRegion) : TopologicalSpace.Opens ℝ :=
  ⟨r.interior, isOpen_iUnion fun _c => isOpen_iUnion fun _ => isOpen_Ioo⟩

def collarPatch (r : CollaredRegion) : TopologicalSpace.Opens ℝ :=
  ⟨r.collars, isOpen_iUnion fun _c => isOpen_iUnion fun _ => isOpen_Ioo.union isOpen_Ioo⟩

def paddedPatch (r : CollaredRegion) : TopologicalSpace.Opens ℝ :=
  ⟨r.padded, isOpen_iUnion fun _c => isOpen_iUnion fun _ => isOpen_Ioo⟩

def exteriorPatch (r : CollaredRegion) : TopologicalSpace.Opens ℝ :=
  ⟨(closure r.interior)ᶜ, isClosed_closure.isOpen_compl⟩

lemma interior_subset_padded (r : CollaredRegion) : r.interiorPatch ≤ r.paddedPatch := by
  intro x hx
  obtain ⟨c, hc, hx⟩ := Set.mem_iUnion₂.mp hx
  apply Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
  have hl : (0 : ℝ) < c.leftWidth := by exact_mod_cast c.leftWidth_pos
  have hr : (0 : ℝ) < c.rightWidth := by exact_mod_cast c.rightWidth_pos
  simp only [RationalCollaredInterval.interior, Set.mem_Ioo] at hx
  simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith [hx.1, hx.2]

lemma collars_subset_padded (r : CollaredRegion) : r.collarPatch ≤ r.paddedPatch := by
  intro x hx
  obtain ⟨c, hc, hx⟩ := Set.mem_iUnion₂.mp hx
  apply Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
  have hlr : (c.left : ℝ) < c.right := by exact_mod_cast c.left_lt_right
  have hl : (0 : ℝ) < c.leftWidth := by exact_mod_cast c.leftWidth_pos
  have hr : (0 : ℝ) < c.rightWidth := by exact_mod_cast c.rightWidth_pos
  simp only [RationalCollaredInterval.collars, Set.mem_union, Set.mem_Ioo,
    Rat.cast_sub, Rat.cast_add] at hx
  simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add]
  rcases hx with hx | hx <;> constructor <;> linarith [hx.1, hx.2]

lemma padded_subset_closure_collars_union_interior (r : CollaredRegion) :
    r.padded ⊆ closure (r.collars ∪ r.interior) := by
  intro x hx
  obtain ⟨c, hc, hx⟩ := Set.mem_iUnion₂.mp hx
  have hlr : (c.left : ℝ) < c.right := by exact_mod_cast c.left_lt_right
  have hl : (0 : ℝ) < c.leftWidth := by exact_mod_cast c.leftWidth_pos
  have hr : (0 : ℝ) < c.rightWidth := by exact_mod_cast c.rightWidth_pos
  have hcomponent : x ∈ closure (c.collars ∪ c.interior) := by
    simp only [RationalCollaredInterval.collars, RationalCollaredInterval.interior,
      Rat.cast_sub, Rat.cast_add]
    rw [closure_union, closure_union,
      closure_Ioo (show (c.left : ℝ) - c.leftWidth ≠ c.left by linarith),
      closure_Ioo (show (c.right : ℝ) ≠ c.right + c.rightWidth by linarith),
      closure_Ioo hlr.ne]
    simp only [Set.mem_union, Set.mem_Icc]
    simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add] at hx
    rcases le_total x (c.left : ℝ) with h | h
    · exact Or.inl (Or.inl ⟨hx.1.le, h⟩)
    · rcases le_total x (c.right : ℝ) with h' | h'
      · exact Or.inr ⟨h, h'⟩
      · exact Or.inl (Or.inr ⟨h', hx.2.le⟩)
  exact closure_mono (Set.union_subset_union
    (fun _ hy => Set.mem_iUnion₂.mpr ⟨c, hc, hy⟩)
    (fun _ hy => Set.mem_iUnion₂.mpr ⟨c, hc, hy⟩)) hcomponent

/-- Actual collar/interior compatibility image, with all endpoints recovered. -/
def collarCompatibility (r : CollaredRegion) :
    Set (SmoothField r.collarPatch × SmoothField r.interiorPatch) :=
  patchCompatibility r.collars_subset_padded r.interior_subset_padded

lemma measurableSet_collarCompatibility (r : CollaredRegion) :
    MeasurableSet r.collarCompatibility :=
  measurableSet_patchCompatibility _ _ r.padded_subset_closure_collars_union_interior

def collarConcatenationEquiv (r : CollaredRegion) :
    SmoothField r.paddedPatch ≃ᵐ r.collarCompatibility :=
  patchConcatenationEquiv _ _ r.padded_subset_closure_collars_union_interior

lemma exterior_interior_dense (r : CollaredRegion) :
    (Set.univ : Set ℝ) ⊆ closure ((r.exteriorPatch : Set ℝ) ∪ r.interiorPatch) := by
  intro x _
  by_cases hx : x ∈ closure r.interior
  · exact closure_mono Set.subset_union_right hx
  · exact subset_closure (Or.inl hx)

/-- Actual whole-exterior/interior compatibility image. -/
def fullCompatibility (r : CollaredRegion) :
    Set (SmoothField r.exteriorPatch × SmoothField r.interiorPatch) :=
  patchCompatibility (U := ⊤) le_top le_top

lemma measurableSet_fullCompatibility (r : CollaredRegion) :
    MeasurableSet r.fullCompatibility :=
  measurableSet_patchCompatibility _ _ r.exterior_interior_dense

def fullConcatenationEquiv (r : CollaredRegion) :
    SmoothLocal ≃ᵐ r.fullCompatibility :=
  patchConcatenationEquiv _ _ r.exterior_interior_dense

end CollaredRegion


/-- Point evaluations are Borel even for the zero extension of an open patch. -/
lemma measurable_patch_eval (x : ℝ) : Measurable (fun u : SmoothField U => u.toFun x) := by
  by_cases hx : x ∈ (U : Set ℝ)
  · simpa [SmoothField.jet, Function.comp_def] using
      ((continuous_eval_const (⟨x, hx⟩ : (U : Set ℝ))).comp
        (SmoothField.continuous_jet 0)).measurable
  · have he : (fun u : SmoothField U => u.toFun x) = fun _ => 0 :=
      funext fun u => u.zero_off x hx
    rw [he]
    exact measurable_const

/-- Measurability into the existing smooth patch space can be checked on values:
Lusin--Souslin is applied to its injective zeroth-jet map. -/
lemma measurable_into_smoothPatch_iff {X : Type*} [MeasurableSpace X] (f : X → SmoothField U) :
    Measurable f ↔ ∀ x ∈ (U : Set ℝ), Measurable (fun a => (f a).toFun x) := by
  let : LocallyCompactSpace (U : Set ℝ) := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hi : Function.Injective (SmoothField.jet (U := U) 0) := by
    intro u v huv
    apply SmoothField.ext
    funext x
    by_cases hx : x ∈ (U : Set ℝ)
    · have h := congrArg (fun g => g ⟨x, hx⟩) huv
      simpa [SmoothField.jet, Function.comp_def] using h
    · rw [u.zero_off x hx, v.zero_off x hx]
  have he := (SmoothField.continuous_jet (U := U) 0).measurable.measurableEmbedding hi
  constructor
  · intro hf x _
    exact (measurable_patch_eval U x).comp hf
  · intro hf
    apply he.measurable_comp_iff.mp
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    simpa [SmoothField.jet, Function.comp_def] using hf x x.property

/-- Multiplication by a smooth cutoff supported in U, with the source zero extension.
No arbitrary extension of the patch field is chosen. -/
def cutoffPatchField (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζU : tsupport ζ ⊆ (U : Set ℝ)) (u : SmoothField U) : SmoothLocal :=
  SmoothField.ofContDiff (fun x => (ζ x : ℂ) * u.toFun x) (by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ (U : Set ℝ)
    · exact ((Complex.ofRealCLM.contDiff.comp hζ).contDiffAt).mul
        (u.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx))
    · have hz : ζ =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hζU h))
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hz.mono fun y hy => by simp [hy]))

lemma measurable_cutoffPatchField (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζU : tsupport ζ ⊆ (U : Set ℝ)) : Measurable (cutoffPatchField U ζ hζ hζU) := by
  apply (measurable_into_smoothPatch_iff ⊤ _).mpr
  intro x _
  exact measurable_const.mul (measurable_patch_eval U x)

/-- Move the chosen auxiliary cell to [0,T] before taking its Fourier coefficients. -/
def cutoffCellField (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζU : tsupport ζ ⊆ (U : Set ℝ)) (origin : ℝ) (u : SmoothField U) : SmoothLocal :=
  SmoothField.translate origin (cutoffPatchField U ζ hζ hζU u)

lemma measurable_cutoffCellField (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζU : tsupport ζ ⊆ (U : Set ℝ)) (origin : ℝ) :
    Measurable (cutoffCellField U ζ hζ hζU origin) := by
  apply (measurable_into_smoothPatch_iff ⊤ _).mpr
  intro x _
  exact measurable_const.mul (measurable_patch_eval U (x + origin))

lemma continuous_smoothEvaluation :
    Continuous (fun p : SmoothLocal × ℝ => p.1.toFun p.2) := by
  have h := continuous_eval.comp
    (((SmoothField.continuous_jet (U := ⊤) 0).comp continuous_fst).prodMk
      (continuous_snd.subtype_mk fun _ => Set.mem_univ _))
  simpa [SmoothField.jet, Function.comp_def] using h

lemma measurable_periodicFourierCoeff (T : ℝ) (n : ℤ) :
    Measurable (fun u : SmoothLocal => periodicFourierCoeff T u.toFun n) := by
  have h : StronglyMeasurable (fun p : SmoothLocal × ℝ =>
      p.1.toFun p.2 * Complex.exp (-(Complex.I * (freq T n : ℝ) * (p.2 : ℝ)))) := by
    apply Continuous.stronglyMeasurable
    exact continuous_smoothEvaluation.mul (by fun_prop)
  unfold periodicFourierCoeff
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact measurable_const.mul
    ((h.integral_prod_right (ν := MeasureTheory.volume.restrict (Set.uIoc 0 T))).measurable.const_smul _)

lemma measurable_periodicWeightedNormSq (w : PositiveWeight) (T : ℝ) :
    Measurable (fun u : SmoothLocal => periodicWeightedNormSq w T u.toFun) := by
  apply Measurable.tsum
  intro n
  exact measurable_const.mul ((measurable_periodicFourierCoeff T n).nnnorm.coe_nnreal_ennreal.pow_const 2)

/-- Exact finite weighted-norm membership test, without an assumed scalar convergence theorem. -/
def cutoffWeightedDomain (w : PositiveWeight) (T : ℝ) (ζ : ℝ → ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hζU : tsupport ζ ⊆ (U : Set ℝ)) (origin : ℝ) :
    Set (SmoothField U) :=
  {u | periodicWeightedNormSq w T (cutoffCellField U ζ hζ hζU origin u).toFun < ⊤}

lemma measurableSet_cutoffWeightedDomain (w : PositiveWeight) (T : ℝ) (ζ : ℝ → ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hζU : tsupport ζ ⊆ (U : Set ℝ)) (origin : ℝ) :
    MeasurableSet (cutoffWeightedDomain U w T ζ hζ hζU origin) :=
  measurableSet_lt ((measurable_periodicWeightedNormSq w T).comp
    (measurable_cutoffCellField U ζ hζ hζU origin)) measurable_const


namespace CollaredRegion

lemma closure_interior_eq (r : CollaredRegion) :
    closure r.interior = ⋃ c ∈ r.components, Set.Icc (c.left : ℝ) c.right := by
  rw [interior, Finset.closure_biUnion]
  congr 1
  funext c
  congr 1
  funext _
  exact closure_Ioo (show (c.left : ℝ) ≠ c.right by exact_mod_cast c.left_lt_right.ne)

lemma isCompact_closure_interior (r : CollaredRegion) : IsCompact (closure r.interior) := by
  rw [r.closure_interior_eq]
  exact r.components.isCompact_biUnion fun _ _ => isCompact_Icc

lemma closure_interior_subset_padded (r : CollaredRegion) : closure r.interior ⊆ r.padded := by
  rw [r.closure_interior_eq]
  intro x hx
  obtain ⟨c, hc, hx⟩ := Set.mem_iUnion₂.mp hx
  apply Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
  have hl : (0 : ℝ) < c.leftWidth := by exact_mod_cast c.leftWidth_pos
  have hr : (0 : ℝ) < c.rightWidth := by exact_mod_cast c.rightWidth_pos
  simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith [hx.1, hx.2]

/-- A literal source cutoff choice. Existence is proved below, rather than assumed. -/
structure CutoffData (r : CollaredRegion) (σ : ℝ) where
  toFun : ℝ → ℝ
  gevrey : NlsGge.InfiniteVolume.Analysis.IsGevrey σ toFun
  compact : HasCompactSupport toFun
  support_subset : tsupport toFun ⊆ r.padded
  range : ∀ x, 0 ≤ toFun x ∧ toFun x ≤ 1
  one_near : ∀ x ∈ closure r.interior, toFun =ᶠ[𝓝 x] 1

lemma nonempty_cutoffData (r : CollaredRegion) {σ : ℝ} (hσ : 1 < σ) :
    Nonempty (r.CutoffData σ) := by
  obtain ⟨δ, hδ, hδU⟩ := r.isCompact_closure_interior.exists_cthickening_subset_open
    r.paddedPatch.isOpen r.closure_interior_subset_padded
  obtain ⟨f, hf⟩ := NlsGge.InfiniteVolume.Analysis.exists_flat σ hσ
  obtain ⟨ζ, hsm, hcs, hsupp, hrange, hone, hbound⟩ := hf.exists_cutoff hσ.le
    (r.isCompact_closure_interior.cthickening (r := δ)) r.paddedPatch.isOpen hδU
  refine ⟨⟨ζ, ⟨hsm, hbound⟩, hcs, hsupp, hrange, fun x hx => ?_⟩⟩
  filter_upwards [Metric.isOpen_thickening.mem_nhds
    (Metric.self_subset_thickening hδ (closure r.interior) hx)] with y hy
  exact hone y (Metric.thickening_subset_cthickening δ (closure r.interior) hy)

/-- A containing auxiliary circle cell, chosen before laws or samples. -/
structure AuxiliaryCellData (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ) where
  origin : ℝ
  period : ℝ
  period_ge_one : 1 ≤ period
  support_in_cell : tsupport χ.toFun ⊆ Set.Ioo origin (origin + period)

lemma nonempty_auxiliaryCellData (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ) :
    Nonempty (r.AuxiliaryCellData χ) := by
  obtain ⟨R, hR, hbound⟩ := χ.compact.isBounded.exists_pos_norm_le
  refine ⟨⟨-(R + 1), 2 * (R + 1), by linarith, fun x hx => ?_⟩⟩
  have hb := hbound x hx
  rw [Real.norm_eq_abs, abs_le] at hb
  constructor <;> linarith [hb.1, hb.2]

/-- The compatible-pair cutoff and cell shift. Its domain is the actual Borel image. -/
def compatibleCutoffField (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (origin : ℝ) (cv : r.collarCompatibility) : SmoothLocal :=
  cutoffCellField r.paddedPatch χ.toFun χ.gevrey.1 χ.support_subset origin
    (r.collarConcatenationEquiv.symm cv)

lemma measurable_compatibleCutoffField (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (origin : ℝ) : Measurable (r.compatibleCutoffField χ origin) :=
  (measurable_cutoffCellField r.paddedPatch χ.toFun χ.gevrey.1 χ.support_subset origin).comp
    r.collarConcatenationEquiv.symm.measurable

/-- Literal source admissibility test on the compatible-pair carrier.
The scalar convergence bridge is FP-10, not a further condition in this set. -/
def compatibleWeightedDomain (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (origin T : ℝ) (w : PositiveWeight) : Set r.collarCompatibility :=
  {cv | periodicWeightedNormSq w T (r.compatibleCutoffField χ origin cv).toFun < ⊤}

lemma measurableSet_compatibleWeightedDomain (r : CollaredRegion) {σ : ℝ}
    (χ : r.CutoffData σ) (origin T : ℝ) (w : PositiveWeight) :
    MeasurableSet (r.compatibleWeightedDomain χ origin T w) :=
  measurableSet_lt ((measurable_periodicWeightedNormSq w T).comp
    (r.measurable_compatibleCutoffField χ origin)) measurable_const

/-- The cell representative vanishes in neighborhoods of both cell endpoints.
This records its zero-extension encoding; it is not asserted globally periodic. -/
lemma tsupport_compatibleCutoffField_subset (r : CollaredRegion) {σ : ℝ}
    (χ : r.CutoffData σ) (cell : r.AuxiliaryCellData χ) (cv : r.collarCompatibility) :
    tsupport (r.compatibleCutoffField χ cell.origin cv).toFun ⊆ Set.Ioo 0 cell.period := by
  have hs : Function.support (r.compatibleCutoffField χ cell.origin cv).toFun ⊆
      {x | x + cell.origin ∈ tsupport χ.toFun} := by
    intro x hx
    have hz : χ.toFun (x + cell.origin) ≠ 0 := by
      intro hz
      apply hx
      simp [compatibleCutoffField, cutoffCellField, cutoffPatchField,
        SmoothField.translate, SmoothField.ofContDiff, hz]
    exact subset_closure hz
  have hc : IsClosed {x | x + cell.origin ∈ tsupport χ.toFun} :=
    (isClosed_tsupport χ.toFun).preimage (continuous_id.add continuous_const)
  intro x hx
  have hm := cell.support_in_cell (closure_minimal hs hc hx)
  constructor <;> linarith [hm.1, hm.2]

/-- The full Borel compatible-and-finite-norm set in the collar/interior product. -/
def admissibleCollarPairs (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) :
    Set (SmoothField r.collarPatch × SmoothField r.interiorPatch) :=
  Subtype.val '' r.compatibleWeightedDomain χ cell.origin cell.period w

lemma measurableSet_admissibleCollarPairs (r : CollaredRegion) {σ : ℝ}
    (χ : r.CutoffData σ) (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) :
    MeasurableSet (r.admissibleCollarPairs χ cell w) :=
  r.measurableSet_collarCompatibility.subtype_image
    (r.measurableSet_compatibleWeightedDomain χ cell.origin cell.period w)

end CollaredRegion

lemma continuous_smoothDerivativeEvaluation (k : ℕ) :
    Continuous (fun p : SmoothLocal × ℝ => iteratedDeriv k p.1.toFun p.2) := by
  have h := continuous_eval.comp
    (((SmoothField.continuous_jet (U := ⊤) k).comp continuous_fst).prodMk
      (continuous_snd.subtype_mk fun _ => Set.mem_univ _))
  exact h

lemma measurable_periodCharge (T : ℝ) (j : ℕ) :
    Measurable (fun u : SmoothLocal => NlsGge.Hierarchy.Positive.periodCharge j T u.toFun) := by
  have heq : (fun u : SmoothLocal => NlsGge.Hierarchy.Positive.periodCharge j T u.toFun) =
      fun u => ∫ x in (0 : ℝ)..T,
        MvPolynomial.eval (NlsGge.Hierarchy.Positive.reImJet j u.toFun x)
          (NlsGge.Hierarchy.Positive.rhoPoly j) := by
    funext u
    apply intervalIntegral.integral_congr
    intro x _
    exact NlsGge.Hierarchy.Positive.density_eq_eval_rhoPoly
      (contDiffOn_univ.mp u.contDiffOn) j x
  rw [heq]
  exact NlsGge.Hierarchy.Positive.measurable_poly_integral j
    (NlsGge.Hierarchy.Positive.rhoPoly j) (by simp)

lemma measurable_relativeNonlinearTerm (s : ℕ → ℝ) (T : ℝ) (j : ℕ) :
    Measurable (fun u : SmoothLocal => relativeNonlinearTerm s T u.toFun j) := by
  have hq : Measurable (fun u : SmoothLocal =>
      ∫ x in (0 : ℝ)..T, ‖iteratedDeriv j u.toFun x‖ ^ 2) := by
    have hm : StronglyMeasurable (fun p : SmoothLocal × ℝ => ‖iteratedDeriv j p.1.toFun p.2‖ ^ 2) :=
      ((continuous_smoothDerivativeEvaluation j).norm.pow 2).stronglyMeasurable
    simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    exact (hm.integral_prod_right' (ν := volume.restrict (Set.uIoc 0 T))).measurable.const_smul
      (if (0 : ℝ) ≤ T then (1 : ℝ) else -1)
  exact measurable_const.mul ((measurable_periodCharge T j).sub hq)

/-- Absolute scalar convergence is a Borel domain test; this does not establish it
on the weighted source domain. -/
lemma measurableSet_hasRelativeScalar (s : ℕ → ℝ) (T : ℝ) :
    MeasurableSet {u : SmoothLocal | HasRelativeScalar s T u.toFun} := by
  have hm : Measurable (fun u : SmoothLocal => ∑' j : ℕ, ‖relativeNonlinearTerm s T u.toFun j‖ₑ) :=
    Measurable.tsum fun j => (measurable_relativeNonlinearTerm s T j).enorm
  have heq : {u : SmoothLocal | HasRelativeScalar s T u.toFun} =
      {u | (∑' j : ℕ, ‖relativeNonlinearTerm s T u.toFun j‖ₑ) ≠ ⊤} := by
    ext u
    change Summable (relativeNonlinearTerm s T u.toFun) ↔ _
    exact ((tsum_enorm_ne_top_iff_summable_norm (f := relativeNonlinearTerm s T u.toFun)).trans
      (summable_norm_iff (f := relativeNonlinearTerm s T u.toFun))).symm
  rw [heq]
  exact (measurableSet_eq_fun hm measurable_const).compl

lemma measurable_relativeScalarOnDomain (β : ℕ → ℝ) (a₀ a₂ T : ℝ) :
    Measurable (fun u : {u : SmoothLocal //
      HasRelativeScalar (NlsGge.Signed.physicalCorrection β a₀ a₂) T u.toFun} =>
      relativeScalarOnDomain β a₀ a₂ T u.val.toFun u.property) := by
  apply Measurable.sub
  · apply Measurable.sub
    · exact (Measurable.tsum fun j => measurable_relativeNonlinearTerm
        (NlsGge.Signed.physicalCorrection β a₀ a₂) T j).comp measurable_subtype_coe
    · exact measurable_const.mul ((measurable_periodCharge T 0).comp measurable_subtype_coe)
  · exact measurable_const.mul ((measurable_periodCharge T 1).comp measurable_subtype_coe)


namespace CollaredRegion

/-- Internal intersection with the actual scalar convergence test. FP-10 must
prove that every weighted-admissible pair belongs; this is not a redefinition
of the physical admissible set and supplies no physical local potential. -/
def scalarConvergenceDomain (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) (β : ℕ → ℝ) (a₀ a₂ : ℝ) :
    Set r.collarCompatibility :=
  r.compatibleWeightedDomain χ cell.origin cell.period w ∩
    (r.compatibleCutoffField χ cell.origin) ⁻¹'
      {u : SmoothLocal | HasRelativeScalar (NlsGge.Signed.physicalCorrection β a₀ a₂)
        cell.period u.toFun}

lemma measurableSet_scalarConvergenceDomain (r : CollaredRegion) {σ : ℝ}
    (χ : r.CutoffData σ) (cell : r.AuxiliaryCellData χ) (w : PositiveWeight)
    (β : ℕ → ℝ) (a₀ a₂ : ℝ) :
    MeasurableSet (r.scalarConvergenceDomain χ cell w β a₀ a₂) :=
  (r.measurableSet_compatibleWeightedDomain χ cell.origin cell.period w).inter
    ((measurableSet_hasRelativeScalar (NlsGge.Signed.physicalCorrection β a₀ a₂) cell.period).preimage
      (r.measurable_compatibleCutoffField χ cell.origin))

/-- The finite scalar on the internal, explicitly proved-convergence domain. -/
def scalarOnConvergenceDomain (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (cv : r.scalarConvergenceDomain χ cell w β a₀ a₂) : ℝ :=
  relativeScalarOnDomain β a₀ a₂ cell.period
    (r.compatibleCutoffField χ cell.origin cv.val).toFun cv.property.2


end CollaredRegion

end NlsGge.Specification
