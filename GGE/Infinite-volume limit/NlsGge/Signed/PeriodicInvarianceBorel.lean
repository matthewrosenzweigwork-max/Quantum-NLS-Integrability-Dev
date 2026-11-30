import NlsGge.Signed.PeriodicInvarianceDefinitions
import NlsGge.Signed.Retained.PeriodicNlsFlow

/-! Borel maps on the actual smooth periodic carrier. The physical Sobolev
trace theorem is reused directly; no FP-07 or FP-01 theorem is assumed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume
open scoped ContDiff
namespace NlsGge.Signed.Periodic.Invariance
open CP7FP08Probe ReferenceIndependence

/-- Every physical H^m embedding is measurable, including all m>=1 of FP-08. -/
theorem measurable_sobolev_embedding (L : ℝ) (hL : 0 < L) (m : ℕ) :
    @Measurable (SmoothPeriodic L) (PeriodicSobolev L m) inferInstance (borel _)
      (physicalSobolevEmbedding L hL m) :=
  measurable_physicalSobolevEmbedding L hL m

/-- Measurability transfers through the actual smooth/Sobolev measurable embedding. -/
theorem measurable_of_sobolev_model (L : ℝ) (hL : 0 < L) (m : ℕ)
    (T : SmoothPeriodic L → SmoothPeriodic L)
    (F : PeriodicSobolev L m → PeriodicSobolev L m) (hF : Continuous F)
    (hcompat : ∀ u, F (physicalSobolevEmbedding L hL m u) =
      physicalSobolevEmbedding L hL m (T u)) : Measurable T := by
  let : MeasurableSpace (PeriodicSobolev L m) := borel _
  let : BorelSpace (PeriodicSobolev L m) := ⟨rfl⟩
  apply (measurableEmbedding_physicalSobolevEmbedding L hL m).measurable_comp_iff.mp
  have he : physicalSobolevEmbedding L hL m ∘ T =
      F ∘ physicalSobolevEmbedding L hL m := funext fun u => (hcompat u).symm
  rw [he]
  exact hF.measurable.comp (measurable_physicalSobolevEmbedding L hL m)

/-- Fixed-time measurability of the constructed actual physical-period NLS flow. -/
theorem measurable_physicalFlow (L : ℝ) (hL : 0 < L) (t : ℝ) :
    Measurable (NlsFlow.physicalFlow L hL t) := by
  obtain ⟨F, hF, hcompat⟩ := NlsFlow.physical_sobolev_clause L hL 1 le_rfl
  exact measurable_of_sobolev_model L hL 1 _ (F t) (hF t) (hcompat t)

private theorem measurable_smooth_map_of_jets (L : ℝ)
    (T : SmoothPeriodic L → SmoothPeriodic L)
    (hjets : ∀ (k : ℕ) (x : ℝ), Measurable (fun u => iteratedDeriv k (T u).val.toFun x)) :
    Measurable T := by
  let : LocallyCompactSpace (((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
    (⊤ : TopologicalSpace.Opens ℝ).isOpen.locallyCompactSpace
  apply Measurable.subtype_mk
  change @Measurable (SmoothPeriodic L) SmoothLocal _ (borel _) (fun u => (T u).val)
  rw [show borel SmoothLocal =
      (borel (ℕ → C(((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ), ℂ))).comap
        (fun u : SmoothLocal => fun k : ℕ => u.jet k) from borel_comap]
  apply measurable_comap_iff.mpr
  rw [← BorelSpace.measurable_eq (α := ℕ → C(((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ), ℂ))]
  apply Measurable.of_eval
  intro k
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact hjets k x.val

private theorem continuous_smooth_jet_eval (L : ℝ) (k : ℕ) (x : ℝ) :
    Continuous (fun u : SmoothPeriodic L => iteratedDeriv k u.val.toFun x) := by
  have he := (continuous_eval_const (⟨x, Set.mem_univ x⟩ :
    ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))).comp
    ((SmoothField.continuous_jet (U := ⊤) k).comp
      (continuous_subtype_val : Continuous (fun u : SmoothPeriodic L => u.val)))
  exact he

/-- Translation acts measurably on all smooth fields, before any pushforward is used. -/
theorem measurable_periodTranslate (L y : ℝ) : Measurable (periodTranslate L y) := by
  apply measurable_smooth_map_of_jets
  intro k x
  change Measurable (fun u : SmoothPeriodic L => iteratedDeriv k (fun z => u.val.toFun (z + y)) x)
  simp_rw [iteratedDeriv_comp_add_const]
  exact (continuous_smooth_jet_eval L k (x + y)).measurable

/-- Constant phase rotation is measurable in the original smooth Borel structure. -/
theorem measurable_phaseRotate (L α : ℝ) : Measurable (phaseRotate L α) := by
  apply measurable_smooth_map_of_jets
  intro k x
  change Measurable (fun u : SmoothPeriodic L => iteratedDeriv k
    (fun z => Complex.exp ((α : ℂ) * Complex.I) * u.val.toFun z) x)
  simp_rw [iteratedDeriv_const_mul_field]
  exact measurable_const.mul (continuous_smooth_jet_eval L k x).measurable
end NlsGge.Signed.Periodic.Invariance
