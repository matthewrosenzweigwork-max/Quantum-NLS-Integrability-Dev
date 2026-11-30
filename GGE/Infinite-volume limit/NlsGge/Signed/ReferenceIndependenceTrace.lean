import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.ReferenceIndependenceBorel
import NlsGge.InfiniteVolume.Fields.LocalSpacesSmoothPolish

/-!
# The physical smooth/Sobolev Borel trace for FP-07

The map is the existing physical orthonormal Fourier embedding, for every
positive period and every natural Sobolev index. Its measurable inverse on
its image follows from the Polish smooth carrier and Fourier uniqueness.
This uses Lusin–Souslin, an alternative to explicitly describing the image
by all countable Sobolev norm conditions. Independent source review of this
route is required before accepting FP-07.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume

namespace NlsGge.Signed.Periodic.ReferenceIndependence

/-- Periodicity is a closed condition in the actual smooth topology. -/
theorem isClosed_periodic_smooth (L : ℝ) :
    IsClosed {u : SmoothLocal | Function.Periodic u.toFun L} := by
  have he (x : ℝ) : Continuous (fun u : SmoothLocal => u.toFun x) := by
    have h := (continuous_eval_const (⟨x, Set.mem_univ x⟩ :
      ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))).comp
      (SmoothField.continuous_jet (U := ⊤) 0)
    simpa only [Function.comp_def, SmoothField.jet, ContinuousMap.coe_mk, iteratedDeriv_zero] using h
  simp only [Function.Periodic, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq (he (x + L)) (he x)

/-- The inherited topology on smooth periodic fields is Polish. -/
theorem polishSpace_smoothPeriodic (L : ℝ) : PolishSpace (SmoothPeriodic L) := by
  let : PolishSpace SmoothLocal := SmoothField.polishSpace_smoothField ⊤
  exact (isClosed_periodic_smooth L).polishSpace

/-- The physical Fourier embedding is measurable into the norm Borel space.
The source and target sigma-algebras are given explicitly. -/
theorem measurable_physicalSobolevEmbedding (L : ℝ) (hL : 0 < L) (m : ℕ) :
    @Measurable (SmoothPeriodic L) (PeriodicSobolev L m) inferInstance (borel _)
      (physicalSobolevEmbedding L hL m) := by
  let : MeasurableSpace (PeriodicSobolev L m) := borel _
  let : BorelSpace (PeriodicSobolev L m) := ⟨rfl⟩
  let C : PeriodicSobolev L m → ℤ → ℂ := fun v =>
    (show NlsGge.Pilot.WeightedHilbert (physicalSobolevWeight L m) from v).val
  have hC : Continuous C := by
    apply continuous_pi
    intro n
    have heq : (fun v => C v n) =
        NlsGge.Pilot.rawCoordinateCLM (physicalSobolevWeight L m) n :=
      funext fun v => (NlsGge.Pilot.rawCoordinateCLM_apply _ n v).symm
    rw [heq]
    exact ContinuousLinearMap.continuous _
  have hCi : Function.Injective C := fun x y h => Subtype.ext h
  have hCm : MeasurableEmbedding C := hC.measurableEmbedding hCi
  exact hCm.measurable_comp_iff.mp (measurable_smoothFourierCoefficients L)

/-- Smooth fields form a measurable subspace of every physical Sobolev space. -/
theorem measurableEmbedding_physicalSobolevEmbedding (L : ℝ) (hL : 0 < L) (m : ℕ) :
    @MeasurableEmbedding (SmoothPeriodic L) (PeriodicSobolev L m)
      inferInstance (borel _) (physicalSobolevEmbedding L hL m) := by
  let : PolishSpace (SmoothPeriodic L) := polishSpace_smoothPeriodic L
  let : MeasurableSpace (PeriodicSobolev L m) := borel _
  let : BorelSpace (PeriodicSobolev L m) := ⟨rfl⟩
  apply (measurable_physicalSobolevEmbedding L hL m).measurableEmbedding
  intro u v h
  apply smoothFourierCoefficients_injective L hL
  exact congrArg (fun x : PeriodicSobolev L m =>
    (show NlsGge.Pilot.WeightedHilbert (physicalSobolevWeight L m) from x).val) h

/-- Exact physical trace identity, including the H¹ instance used in FP-07. -/
theorem physicalSobolev_borel_trace (L : ℝ) (hL : 0 < L) (m : ℕ) :
    MeasurableSpace.comap (physicalSobolevEmbedding L hL m) (borel (PeriodicSobolev L m)) =
      borel (SmoothPeriodic L) := by
  let : MeasurableSpace (PeriodicSobolev L m) := borel _
  let : BorelSpace (PeriodicSobolev L m) := ⟨rfl⟩
  simpa only [BorelSpace.measurable_eq] using
    (measurableEmbedding_physicalSobolevEmbedding L hL m).comap_eq

/-- The smooth subset itself is Borel in the actual physical Sobolev space. -/
theorem physicalSobolev_smooth_image_borel (L : ℝ) (hL : 0 < L) (m : ℕ) :
    @MeasurableSet (PeriodicSobolev L m) (borel _)
      (Set.range (physicalSobolevEmbedding L hL m)) := by
  let : MeasurableSpace (PeriodicSobolev L m) := borel _
  exact (measurableEmbedding_physicalSobolevEmbedding L hL m).measurableSet_range

/-- A common full sequence of H¹ test expectations determines at most one
finite law on smooth periodic fields. Existence is not a premise or conclusion. -/
theorem measure_eq_of_physicalH1_test_limits (L : ℝ) (hL : 0 < L)
    {μ ν : Measure (SmoothPeriodic L)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : ℕ → BoundedContinuousFunction (PeriodicSobolev L 1) ℝ → ℝ)
    (hμ : ∀ G, Tendsto (fun n => a n G) atTop
      (𝓝 (∫ u, G (physicalSobolevEmbedding L hL 1 u) ∂μ)))
    (hν : ∀ G, Tendsto (fun n => a n G) atTop
      (𝓝 (∫ u, G (physicalSobolevEmbedding L hL 1 u) ∂ν))) : μ = ν := by
  let : MeasurableSpace (PeriodicSobolev L 1) := borel _
  let : BorelSpace (PeriodicSobolev L 1) := ⟨rfl⟩
  exact measure_eq_of_common_test_limits (physicalSobolevEmbedding L hL 1)
    (measurable_physicalSobolevEmbedding L hL 1)
    (measurableEmbedding_physicalSobolevEmbedding L hL 1).comap_eq a hμ hν

end NlsGge.Signed.Periodic.ReferenceIndependence
