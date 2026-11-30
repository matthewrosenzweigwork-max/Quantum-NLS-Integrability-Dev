import NlsGge.InfiniteVolume.Nls.PeriodicCanonicalMoments
import NlsGge.InfiniteVolume.Nls.PeriodicMixedPolynomials
import NlsGge.InfiniteVolume.Nls.PeriodicTightness

/-! Canonical mixed moments from the exact approved inputs. Polynomial
identities are consumed only on the full solution event of the SAME laws. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe
open NlsGge.Hierarchy.Positive
namespace NlsGge.InfiniteVolume.Nls

/-- A polynomial identity holding on the solution locus transfers the
proved polynomial moment bound to the actual observable. -/
theorem uniform_even_moments_of_solution_poly
    {ι : Type*} (P : ι → ProbabilityMeasure SmoothNlsPath)
    (hsol : ∀ i : ι, (P i : Measure SmoothNlsPath) {u | IsSolution u} = 1)
    (hspatial : ∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : ι, ∀ t x : ℝ,
        (∫⁻ u, ENNReal.ofReal (‖spatialJet m u (t, x)‖ ^ (2 * q))
          ∂(P i : Measure SmoothNlsPath)) ≤ ENNReal.ofReal C)
    (F Ψ : SmoothNlsPath → ℝ × ℝ → ℂ) (hΨ : IsJetPoly Ψ)
    (heq : ∀ u : SmoothNlsPath, IsSolution u → ∀ z : ℝ × ℝ, F u z = Ψ u z) :
    ∀ q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ι, ∀ t x : ℝ,
      (∫⁻ u, ENNReal.ofReal (‖F u (t, x)‖ ^ (2 * q))
        ∂(P i : Measure SmoothNlsPath)) ≤ ENNReal.ofReal C := by
  intro q hq
  obtain ⟨C, hC, hbound⟩ := hΨ.uniform_even_moments P hspatial q hq
  refine ⟨C, hC, fun i t x => ?_⟩
  have hae : ∀ᵐ u ∂(P i : Measure SmoothNlsPath), IsSolution u :=
    (mem_ae_iff_prob_eq_one isClosed_isSolution.measurableSet).mpr (hsol i)
  have he : (∫⁻ u, ENNReal.ofReal (‖F u (t, x)‖ ^ (2 * q)) ∂(P i : Measure SmoothNlsPath)) =
      ∫⁻ u, ENNReal.ofReal (‖Ψ u (t, x)‖ ^ (2 * q)) ∂(P i : Measure SmoothNlsPath) := by
    apply lintegral_congr_ae
    filter_upwards [hae] with u hu
    rw [heq u hu]
  rw [he]
  exact hbound i t x

section ExactCanonicalMixedMoments
variable (hFP08 :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)), IsProbabilityMeasure μ →
      IsFourierCanonicalLimit β L hL μ →
    ∀ S : ℝ → SmoothPeriodic L → SmoothPeriodic L,
      (∀ u, S 0 u = u) →
      (∀ u : SmoothPeriodic L,
        Continuous (fun q : ℝ × ℝ => (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => deriv (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => iteratedDeriv 2 (S q.1 u).val.toFun q.2)) →
      (∀ (u : SmoothPeriodic L) (t x : ℝ),
        HasDerivAt (fun s => (S s u).val.toFun x)
          (-Complex.I * (-iteratedDeriv 2 (S t u).val.toFun x +
            2 * ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (S t u).val.toFun x)) t) →
      (∀ m : ℕ, 1 ≤ m → @Measurable (SmoothPeriodic L) (PeriodicSobolev L m) _
        (borel (PeriodicSobolev L m)) (physicalSobolevEmbedding L hL m)) ∧
      (∀ t : ℝ, Measurable (S t) ∧ μ.map (S t) = μ) ∧
      (∀ y : ℝ, Measurable (CP7FP08Probe.periodTranslate L y) ∧
        μ.map (CP7FP08Probe.periodTranslate L y) = μ) ∧
      (∀ α : ℝ, Measurable (phaseRotate L α) ∧ μ.map (phaseRotate L α) = μ))


variable (hMO14 : (∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        (∫ x in (0 : ℝ)..L, ‖iteratedDeriv m u x‖ ^ (2 * q)) ≤
          C * periodCharge (q * (m + 1) - 1) L u) ∧
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∀ μ : (L : ℝ) → 0 < L → Measure (SmoothPeriodic L),
        (∀ (L : ℝ) (hL : 0 < L), IsProbabilityMeasure (μ L hL)) →
        (∀ (L : ℝ) (hL : 0 < L), IsFourierCanonicalLimit β L hL (μ L hL)) →
      ∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ x : ℝ,
          Integrable (fun u : SmoothPeriodic L => ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) (μ L hL) ∧
          (∫ u : SmoothPeriodic L, ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q) ∂μ L hL) ≤ C))

include hFP08 hMO14

/-- The source mixed derivative moment conclusion, derived from MO-14,
FP-08 and the SAME periodic flow. No mixed moment or product estimate is assumed. -/
theorem periodic_mixed_moments_of_MO14_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (hν : ∀ L : {L : ℝ // 0 < L},
      IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) :
    ∀ r m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
      ∀ L : {L : ℝ // 0 < L}, 1 ≤ L.val → ∀ t x : ℝ,
        let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
          hFlow L.val L.property).2.choose
        (∫⁻ u, ENNReal.ofReal (‖iteratedDeriv r
          (fun s => iteratedDeriv m (fun y => u.toFun (s, y)) x) t‖ ^ (2 * q))
          ∂((ν L : Measure (SmoothPeriodic L.val)).map T)) ≤ ENNReal.ofReal C := by
  let P : {L : {r : ℝ // 0 < r} // 1 ≤ L.val} → ProbabilityMeasure SmoothNlsPath :=
    fun L => (ν L.val).map (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
      hFlow L.val.val L.val.property).2.choose
  have hsol (L : {L : {r : ℝ // 0 < r} // 1 ≤ L.val}) :
      (P L : Measure SmoothNlsPath) {u | IsSolution u} = 1 :=
    periodic_trajectory_solution_full hFlow L.val.val L.val.property (ν L.val)
  have hspatial : ∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
      ∀ L, ∀ t x : ℝ, (∫⁻ u, ENNReal.ofReal (‖spatialJet m u (t, x)‖ ^ (2 * q))
        ∂(P L : Measure SmoothNlsPath)) ≤ ENNReal.ofReal C := by
    intro m q hq
    obtain ⟨C, hC, hbound⟩ := periodic_spatial_moments_of_MO14_FP08
      hFP08 hMO14 hFlow p b hp hb β hβ ν hν m q hq
    exact ⟨C, hC, fun L => hbound L.val L.property⟩
  intro r m q hq
  obtain ⟨Ψ, hΨ, he⟩ := mixed_derivative_eq_spatial_poly r m
  obtain ⟨C, hC, hbound⟩ := uniform_even_moments_of_solution_poly P hsol hspatial
    (fun u z => iteratedDeriv r (fun s => iteratedDeriv m (fun y => u.toFun (s, y)) z.2) z.1)
    Ψ hΨ (fun u hu z => he u hu z.1 z.2) q hq
  refine ⟨C + 1, by linarith only [hC], fun L hL t x => ?_⟩
  exact (hbound ⟨L, hL⟩ t x).trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)))

/-- Every coordinate word of the SAME smooth topology has uniform second
moments, including every order-zero and permuted word. -/
theorem periodic_coordinate_square_moments_of_MO14_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (hν : ∀ L : {L : ℝ // 0 < L},
      IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) :
    ∀ α : SmoothNlsPath.JetIndex, ∃ C : ℝ, 0 ≤ C ∧
      ∀ L : {L : ℝ // 0 < L}, 1 ≤ L.val → ∀ t x : ℝ,
        let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
          hFlow L.val L.property).2.choose
        (∫⁻ u, ENNReal.ofReal (‖u.mixedPartial α (t, x)‖ ^ 2)
          ∂((ν L : Measure (SmoothPeriodic L.val)).map T)) ≤ ENNReal.ofReal C := by
  let P : {L : {r : ℝ // 0 < r} // 1 ≤ L.val} → ProbabilityMeasure SmoothNlsPath :=
    fun L => (ν L.val).map (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
      hFlow L.val.val L.val.property).2.choose
  have hsol (L : {L : {r : ℝ // 0 < r} // 1 ≤ L.val}) :
      (P L : Measure SmoothNlsPath) {u | IsSolution u} = 1 :=
    periodic_trajectory_solution_full hFlow L.val.val L.val.property (ν L.val)
  have hspatial : ∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
      ∀ L, ∀ t x : ℝ, (∫⁻ u, ENNReal.ofReal (‖spatialJet m u (t, x)‖ ^ (2 * q))
        ∂(P L : Measure SmoothNlsPath)) ≤ ENNReal.ofReal C := by
    intro m q hq
    obtain ⟨C, hC, hbound⟩ := periodic_spatial_moments_of_MO14_FP08
      hFP08 hMO14 hFlow p b hp hb β hβ ν hν m q hq
    exact ⟨C, hC, fun L => hbound L.val L.property⟩
  intro α
  obtain ⟨Ψ, hΨ, he⟩ := mixedPartial_eq_spatial_poly α
  obtain ⟨C, hC, hbound⟩ := uniform_even_moments_of_solution_poly P hsol hspatial
    (fun u z => u.mixedPartial α z) Ψ hΨ he 1 le_rfl
  exact ⟨C, hC, fun L hL t x => hbound ⟨L, hL⟩ t x⟩

end ExactCanonicalMixedMoments
end NlsGge.InfiniteVolume.Nls
