import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceMO05.Basic
import NlsGge.InfiniteVolume.Specification.GaussianClass

/-!
# MO-05 helper (hard-chain): transfer of LOCAL events through `LocallyGaussianAC`

`proof:MO-05`: "The event ... is Borel and depends only on the smooth restriction to this patch ...
One-sided local absolute continuity transfers the Gaussian probability-one assertion to `P`."

General cutoff-extension version.  For a smooth `ψ` with `tsupport ψ ⊆ U`, `cutoffExt ψ : SmoothField U →
SmoothLocal`, `w ↦ ψ·w`, is CONTINUOUS (hence Borel).  A Borel event `G ⊆ SmoothLocal` that is
`U`-local in the sense `v ∈ G ↔ cutoffExt ψ (v|_U) ∈ G` is then the restriction-preimage of the Borel
set `(cutoffExt ψ)⁻¹ G ⊆ SmoothField U`, so `LocallyGaussianAC` (canonical circle of `U`) transfers
a Gaussian almost-sure statement for `G` to `P` (`ae_mem_of_locallyGaussianAC`).

Signed's MO-06 transfer (`ae_derivSum_top_of_locallyGaussianAC`, fixed-point jet events) is the special
case `G = {v | derivSum … v x = ⊤}` with locality from `iteratedDeriv_restrict_toFun` (no cutoff is
needed there since jets at one point are already continuous on `SmoothField U`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO05

open NlsGge.Specification NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume
open NlsGge.Hierarchy.Positive

/-! ## Locality of the densities -/

theorem gradedVector_eqOn {f g : ℝ → ℂ} {O : Set ℝ} (hO : IsOpen O) (hfg : EqOn f g O) (j : ℕ) :
    ∀ m, EqOn (gradedVector f j m) (gradedVector g j m) O := by
  induction j with
  | zero =>
    intro m x hx
    simp only [gradedVector_zero, oneBasedSeed, hfg hx]
  | succ j ih =>
    intro m x hx
    have hd : ∀ m', deriv (gradedVector f j m') x = deriv (gradedVector g j m') x := fun m' =>
      (Filter.eventuallyEq_of_mem (hO.mem_nhds hx) (ih m')).deriv_eq
    rw [gradedVector_succ, gradedVector_succ]
    simp only [oneBasedOperator, hfg hx, hd m, ih (m - 1) hx, ih (m + 1) hx]

theorem density_eqOn {f g : ℝ → ℂ} {O : Set ℝ} (hO : IsOpen O) (hfg : EqOn f g O) (j : ℕ) :
    EqOn (density j f) (density j g) O := by
  intro x hx
  simp only [density, gradedComponent, gradedVector_eqOn hO hfg j _ hx]

theorem absoluteEnergy_eqOn {u v : SmoothLocal} {O : Set ℝ} (hO : IsOpen O)
    (huv : EqOn u.toFun v.toFun O) (β : ℕ → ℝ) (a : ℝ) (J₀ : ℕ) :
    EqOn (absoluteEnergy β a J₀ u) (absoluteEnergy β a J₀ v) O := by
  intro x hx
  simp only [absoluteEnergy, density_eqOn hO huv _ hx]

/-! ## The cutoff extension -/

variable {U : TopologicalSpace.Opens ℝ}

/-- `ψ·w` as a complex function on the line. -/
noncomputable def cutoffFun (ψ : ℝ → ℝ) (w : SmoothField U) (x : ℝ) : ℂ := (ψ x : ℂ) * w.toFun x

theorem cutoffFun_eventuallyEq_zero {ψ : ℝ → ℝ} (w : SmoothField U) {x : ℝ}
    (hx : x ∉ tsupport ψ) : cutoffFun ψ w =ᶠ[𝓝 x] fun _ => 0 := by
  have h := (notMem_tsupport_iff_eventuallyEq).mp hx
  filter_upwards [h] with y hy
  simp [cutoffFun, hy]

theorem cutoffFun_contDiffAt {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (w : SmoothField U) {x : ℝ}
    (hx : x ∈ (U : Set ℝ)) : ContDiffAt ℝ ∞ (cutoffFun ψ w) x :=
  ((Complex.ofRealCLM.contDiff.comp hψ).contDiffAt).mul
    (w.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx))

theorem cutoffFun_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U)
    (w : SmoothField U) : ContDiff ℝ ∞ (cutoffFun ψ w) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ (U : Set ℝ)
  · exact cutoffFun_contDiffAt hψ w hx
  · exact contDiffAt_const.congr_of_eventuallyEq
      (cutoffFun_eventuallyEq_zero w fun h => hx (hψU h))

/-- The extension `w ↦ ψ·w` from `C^∞(U)` to `C^∞(ℝ)`. -/
noncomputable def cutoffExt (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U)
    (w : SmoothField U) : SmoothLocal :=
  SmoothField.ofContDiff (cutoffFun ψ w) (cutoffFun_contDiff hψ hψU w)

/-- Leibniz form of the jets of `ψ·w` inside `U`. -/
theorem iteratedDeriv_cutoffFun {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (w : SmoothField U) {x : ℝ}
    (hx : x ∈ (U : Set ℝ)) (k : ℕ) :
    iteratedDeriv k (cutoffFun ψ w) x = ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℂ) * iteratedDeriv i (fun y => (ψ y : ℂ)) x *
        iteratedDeriv (k - i) w.toFun x := by
  have h1 : ContDiffAt ℝ k (fun y => (ψ y : ℂ)) x :=
    ((Complex.ofRealCLM.contDiff.comp hψ).contDiffAt).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffAt ℝ k w.toFun x :=
    (w.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have := iteratedDeriv_mul h1 h2
  exact this

theorem continuous_iteratedDeriv_cutoffFun {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψU : tsupport ψ ⊆ U) (k : ℕ) :
    Continuous (fun q : SmoothField U × ℝ => iteratedDeriv k (cutoffFun ψ q.1) q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨w₀, x₀⟩
  by_cases hx₀ : x₀ ∈ (U : Set ℝ)
  · -- inside `U`: the Leibniz expression, continuous on the open set `{q | q.2 ∈ U}`
    set N : Set (SmoothField U × ℝ) := {q | q.2 ∈ (U : Set ℝ)} with hN
    have hNo : IsOpen N := U.isOpen.preimage continuous_snd
    let G : SmoothField U × ℝ → ℂ := fun q => ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℂ) * iteratedDeriv i (fun y => (ψ y : ℂ)) q.2 *
        iteratedDeriv (k - i) q.1.toFun q.2
    have hGon : ContinuousOn G N := by
      rw [continuousOn_iff_continuous_restrict]
      refine continuous_finset_sum _ fun i _ => ?_
      have hψi : Continuous (iteratedDeriv i (fun y => (ψ y : ℂ))) :=
        (Complex.ofRealCLM.contDiff.comp hψ).continuous_iteratedDeriv i
          (by exact_mod_cast le_top)
      have hjet : Continuous (fun q : N => iteratedDeriv (k - i) q.1.1.toFun q.1.2) := by
        haveI : LocallyCompactSpace (U : Set ℝ) := U.isOpen.locallyCompactSpace
        have : Continuous (fun q : N => (q.1.1.jet (k - i)) ⟨q.1.2, q.2⟩) :=
          continuous_eval.comp (Continuous.prodMk
            ((SmoothField.continuous_jet (k - i)).comp (continuous_fst.comp continuous_subtype_val))
            (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
        exact this
      exact (continuous_const.mul (hψi.comp (continuous_snd.comp continuous_subtype_val))).mul hjet
    have hG : ContinuousAt G (w₀, x₀) := hGon.continuousAt (hNo.mem_nhds hx₀)
    refine hG.congr ?_
    filter_upwards [hNo.mem_nhds hx₀] with q hq
    exact (iteratedDeriv_cutoffFun hψ q.1 hq k).symm
  · -- outside `U`: locally zero
    have hx₀' : x₀ ∉ tsupport ψ := fun h => hx₀ (hψU h)
    have hO : IsOpen {q : SmoothField U × ℝ | q.2 ∉ tsupport ψ} :=
      (isClosed_tsupport ψ).isOpen_compl.preimage continuous_snd
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hO.mem_nhds hx₀'] with q hq
    have := (cutoffFun_eventuallyEq_zero q.1 hq).iteratedDeriv_eq k
    rw [this]
    simp

theorem continuous_cutoffExt {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U) :
    Continuous (cutoffExt ψ hψ hψU) := by
  rw [SmoothField.continuous_iff_jet]
  intro k
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact (continuous_iteratedDeriv_cutoffFun hψ hψU k).comp
    (Continuous.prodMk continuous_fst (continuous_subtype_val.comp continuous_snd))

/-- On an open set where `ψ = 1`, the extension of the restriction is the original field. -/
theorem cutoffExt_restrict_eqOn {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U)
    {O : Set ℝ} (hOU : O ⊆ U) (hψ1 : ∀ x ∈ O, ψ x = 1) (v : SmoothLocal) :
    EqOn (cutoffExt ψ hψ hψU (SmoothField.restrict (le_top : U ≤ ⊤) v)).toFun v.toFun O := by
  intro x hx
  simp [cutoffExt, SmoothField.ofContDiff, cutoffFun, SmoothField.restrict, hψ1 x hx,
    Set.indicator_of_mem (hOU hx)]

/-! ## The transfer -/

/-- Transfer of a `U`-local Borel event from the canonical-circle Gaussian to every `P` with
`LocallyGaussianAC`. -/
theorem ae_mem_of_locallyGaussianAC
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (P : Measure SmoothLocal) (hP : LocallyGaussianAC p b hp hb sc hsc P)
    (U : TopologicalSpace.Opens ℝ) (hU : Bornology.IsBounded (U : Set ℝ))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U)
    (G : Set SmoothLocal) (hGm : MeasurableSet G)
    (hloc : ∀ v : SmoothLocal,
      v ∈ G ↔ cutoffExt ψ hψ hψU (SmoothField.restrict (le_top : U ≤ ⊤) v) ∈ G)
    (hgauss : ∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc (canonicalPatchPeriod U)
        (canonicalPatchPeriod_pos U), u.val ∈ G) :
    ∀ᵐ v ∂P, v ∈ G := by
  set A : Set (SmoothField U) := cutoffExt ψ hψ hψU ⁻¹' G with hA
  have hAm : MeasurableSet A := (continuous_cutoffExt hψ hψU).measurable hGm
  have hfm : Measurable (SmoothField.restrict (le_top : U ≤ ⊤) : SmoothLocal → SmoothField U) :=
    smooth_structure_maps_measurable.1 (le_top : U ≤ ⊤)
  have hμ : LocalGaussianReference p b hp hb sc hsc U (canonicalPatchPeriod U)
      (canonicalPatchPeriod_pos U) Aᶜ = 0 := by
    unfold LocalGaussianReference
    rw [Measure.map_apply (measurable_periodicPatchRestriction U _) hAm.compl]
    rw [ae_iff] at hgauss
    refine measure_mono_null (fun u hu => ?_) hgauss
    simp only [Set.mem_preimage, hA, Set.mem_compl_iff, Set.mem_ofPred_eq] at hu ⊢
    exact fun h => hu ((hloc u.val).mp h)
  have h0 : patchRestriction P U Aᶜ = 0 := hP U hU hμ
  unfold patchRestriction at h0
  rw [Measure.map_apply hfm hAm.compl] at h0
  rw [ae_iff]
  refine measure_mono_null (fun v hv => ?_) h0
  simp only [Set.mem_preimage, hA, Set.mem_compl_iff, Set.mem_ofPred_eq] at hv ⊢
  exact fun h => hv ((hloc v).mpr h)

/-- Locality of the interval-energy event: it only sees the field on an open `O ⊇ I` where `ψ = 1`. -/
theorem intervalEnergy_local {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U)
    {O : Set ℝ} (hO : IsOpen O) (hOU : O ⊆ U) (hψ1 : ∀ x ∈ O, ψ x = 1)
    {I : Set ℝ} (hI : MeasurableSet I) (hIO : I ⊆ O) (β : ℕ → ℝ) (J₀ : ℕ) (v : SmoothLocal) :
    ∫⁻ x in I, absoluteEnergy β 0 J₀
        (cutoffExt ψ hψ hψU (SmoothField.restrict (le_top : U ≤ ⊤) v)) x =
      ∫⁻ x in I, absoluteEnergy β 0 J₀ v x :=
  setLIntegral_congr_fun hI fun x hx =>
    absoluteEnergy_eqOn hO (cutoffExt_restrict_eqOn hψ hψU hOU hψ1 v) β 0 J₀ (hIO hx)

end NlsGge.InfiniteVolume.PositiveEnergy.MO05
