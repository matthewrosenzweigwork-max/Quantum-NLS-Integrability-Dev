import NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceReduction
import NlsGge.InfiniteVolume.Nls.PathLawIdentification
import NlsGge.InfiniteVolume.Nls.CanonicalSupport

/-! Supporting NS-05 image/support/identification reductions. These do not
prove NS-09 tightness or the NS-14 bounds for actual periodic clusters.
The stationary finite-energy inputs below are precisely NS-08's premises;
their realization from the two authorized conditional inputs remains OPEN. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls

/-- The image of the genuine domain under the SAME Borel inverse is exactly
the Borel averaged path class. This is a set identity, not a support theorem. -/
theorem trajectory_image_canonicalDomain
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1) :
    trajectory p a b '' canonicalDomain p a b = borelPathClass p a b := by
  obtain ⟨-, -, -, -, hv, hu⟩ :=
    borel_domain_and_trajectory_inverse_noMass p a b hp hb ha₀ ha₁
  apply Set.Subset.antisymm
  · rintro u ⟨v, hvD, rfl⟩
    exact (hv v hvD).1
  · intro u huP
    exact ⟨evaluate 0 u, ⟨u, huP, rfl⟩, hu u huP⟩

/-- Full mass on Ψ(D) follows from the existing stationary first-moment
criterion, applied to the limit law itself. No weak closure is asserted. -/
theorem trajectory_image_full_of_stationary_energy_moment
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (P : ProbabilityMeasure SmoothNlsPath)
    (hsolution : ∀ᵐ u ∂(P : Measure SmoothNlsPath), IsSolution u)
    (hshift : MeasurePreserving (pathShift 0 1 0)
      (P : Measure SmoothNlsPath) (P : Measure SmoothNlsPath))
    (hcell : ∀ τ₀ τ₁ : ℝ, τ₀ ≤ τ₁ →
      (∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc (0 : ℝ) 1,
        PositiveEnergy.energy p a b (evaluate t u) x) ∂(P : Measure SmoothNlsPath)) < ⊤) :
    MeasurableSet (trajectory p a b '' canonicalDomain p a b) ∧
    (P : Measure SmoothNlsPath) (trajectory p a b '' canonicalDomain p a b) = 1 := by
  rw [trajectory_image_canonicalDomain p a b hp hb ha₀ ha₁]
  exact ⟨(measurableSet_canonicalPathClass_and_shift_invariant p a b hp hb ha₀ ha₁).1,
    ae_canonicalPathClass_of_stationary_energy_moment p a b hp hb ha₀ ha₁
      P hsolution hshift hcell⟩

/-- Identification after limiting class support: NS-13 and the exact
ST-02 initial-marginal reduction use the SAME weak cluster and μ.
-/
theorem periodic_cluster_identification_of_ST02_of_class
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (β : ℕ → ℝ) (μ : ProbabilityMeasure SmoothLocal)
    (hST02 :
      (∀ L : {L : ℝ // 0 < L},
        ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
          IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))) ∧
      (∀ μ' : ProbabilityMeasure SmoothLocal,
        (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
          (∀ L : {L : ℝ // 0 < L},
            IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
          ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
            Tendsto (fun L : {L : ℝ // 0 < L} =>
              ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ))
    (ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (hν : ∀ L : {L : ℝ // 0 < L},
      IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val)))
    (Lseq : ℕ → {L : ℝ // 0 < L}) (hLseq : Tendsto Lseq atTop atTop)
    (P : ProbabilityMeasure SmoothNlsPath)
    (hweak : ∀ F : BoundedContinuousFunction SmoothNlsPath ℝ,
      Tendsto (fun n => ∫ u : SmoothNlsPath, F u
        ∂((ν (Lseq n) : Measure (SmoothPeriodic (Lseq n).val)).map
          (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
            hFlow (Lseq n).val (Lseq n).property).2.choose)) atTop
        (𝓝 (∫ u : SmoothNlsPath, F u ∂(P : Measure SmoothNlsPath))))
    (hPclass : (P : Measure SmoothNlsPath) (borelPathClass p a b) = 1) :
    (μ : Measure SmoothLocal) (canonicalDomain p a b) = 1 ∧
    (P : Measure SmoothNlsPath) = (μ : Measure SmoothLocal).map (trajectory p a b) := by
  have hinit := periodic_cluster_initial_of_ST02 hFlow β μ hST02 ν hν Lseq hLseq P hweak
  have hid := pathLaw_eq_trajectory_map_initial p a b hp hb ha₀ ha₁
    (P : Measure SmoothNlsPath) P.2 hPclass
  rw [hinit] at hid
  exact hid.2

end NlsGge.InfiniteVolume.Nls
