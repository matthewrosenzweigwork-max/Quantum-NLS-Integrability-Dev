import NlsGge.Signed.ScalarLikelihoodFP09Weighted
import NlsGge.Signed.ScalarLikelihoodFP09Quadratic

/-!
# Almost sure finite-likelihood limits on the actual weighted Gaussian domain

This proves the pointwise and almost sure limits of the finite lifted densities.
It supplies no L¹ existence theorem and makes no use of FP-01. The scalar sum is
formed only on the weighted carrier after its absolute convergence is proved.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed

namespace NlsGge.Signed.Periodic.CP7FP09Probe

/-- Absolute convergence of the complete physical energy on the shared Fourier chart. -/
def FourierEnergySummable (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) : Prop :=
  ∀ z : FourierChart.Modes N → ℂ,
    Summable (fun j : ℕ => |β j * periodCharge j L (FourierChart.fourierChart L hL N z).val.toFun|)

/-- The complete finite-plane energy, with its convergence witness supplied first. -/
def fourierEnergy (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (_hE : FourierEnergySummable β L hL N) (z : FourierChart.Modes N → ℂ) : ℝ :=
  ∑' j : ℕ, β j * periodCharge j L (FourierChart.fourierChart L hL N z).val.toFun

/-- The exact finite lifted density on the full smooth-field space. -/
def liftedFourierDensity (β σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L hL N) (u : SmoothPeriodic L) : ℝ :=
  Real.exp (-fourierEnergy β L hL N hE (fun n => smoothFourierCoefficients L u n) +
    ∑ n ∈ FourierChart.Modes N, evenSeries σ (freq L n) * ‖smoothFourierCoefficients L u n‖ ^ 2)

/-- The projected field in the finite density is precisely the orthonormal Fourier projection. -/
theorem projectedField_toFun (L : ℝ) (hL : 0 < L) (N : ℕ) (u : SmoothPeriodic L) (x : ℝ) :
    (FourierChart.fourierChart L hL N (fun n => smoothFourierCoefficients L u n)).val.toFun x =
      ∑ n : FourierChart.Modes N, fourierTerm L (periodicFourierCoeff L u.val.toFun n) n x := by
  rw [FourierChart.fourierChart_toFun, smoothFourierCoefficients_eq_periodicFourierCoeff]

end NlsGge.Signed.Periodic.CP7FP09Probe

namespace NlsGge.Signed.Periodic.ScalarLikelihood
open NlsGge.InfiniteVolume.PositiveEnergy CP7FP09Probe

/-- Every derivative-square integral is a continuous function of the actual
weighted coefficient vector, for every positive physical period. -/
theorem continuous_weighted_quadratic {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (s : ℝ) (L : ℝ) (hL : 0 < L) (j : ℕ) :
    Continuous (fun c : WeightedCircle (convexSobolevWeight hp hσ s) L =>
      ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2) := by
  have heq : (fun c : WeightedCircle (convexSobolevWeight hp hσ s) L =>
      ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2) =
      fun c => integralCLM (fun _ => (1 : ℝ)) continuous_const hL
        (jetCLM hp hb hσ s hL j false c ^ 2 + jetCLM hp hb hσ s hL j true c ^ 2) := by
    funext c
    rw [integralCLM_apply]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hL.le] at hx
    beta_reduce
    rw [Set.projIcc_of_mem _ hx]
    simp only [one_mul, ContinuousMap.add_apply, ContinuousMap.pow_apply,
      jetCLM_apply, reIm, Bool.false_eq_true, ite_false, ite_true,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [convexFieldOfCoeffs, pow_two]
  rw [heq]
  exact (integralCLM (fun _ => (1 : ℝ)) continuous_const hL).continuous.comp
    (((jetCLM hp hb hσ s hL j false).continuous.pow 2).add
      ((jetCLM hp hb hσ s hL j true).continuous.pow 2))

/-- The full fixed charge is continuous on this same carrier. The polynomial
remainder and its quadratic part are evaluated on the same physical field. -/
theorem continuous_weighted_charge {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (s : ℝ) (L : ℝ) (hL : 0 < L) (j : ℕ) :
    Continuous (fun c : WeightedCircle (convexSobolevWeight hp hσ s) L =>
      periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ))) := by
  have heq : (fun c : WeightedCircle (convexSobolevWeight hp hσ s) L =>
      periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ))) =
      fun c => weightedRemainder hp hb hσ s hL j (fun _ => (1 : ℝ)) c +
        ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2 := by
    funext c
    change _ = localizedRemainder j (fun _ => (1 : ℝ)) L
      (fourierSeriesTsum L (c : ℤ → ℂ)) + _
    rw [← ScalarTails.scalarRemainder_eq_localized (fourierSeriesTsum_contDiff hp hb hσ s hL c) j L]
    exact (sub_add_cancel _ _).symm
  rw [heq]
  exact (weightedRemainder_contDiff hp hb hσ s hL (fun _ => (1 : ℝ)) continuous_const j).continuous.add
    (continuous_weighted_quadratic hp hb σ hσ s L hL j)

/-- The weighted projection and the shared physical Fourier chart realize
exactly the same field. No change of normalization or Fourier sign occurs. -/
theorem projection_realization_eq_chart {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (s : ℝ) (L : ℝ) (hL : 0 < L)
    (c : WeightedCircle (convexSobolevWeight hp hσ s) L) (N : ℕ) :
    smoothFromCoefficients hp hb hσ s hL
        (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c) =
      FourierChart.fourierChart L hL N (fun n => (c : ℤ → ℂ) n) := by
  have hc : NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c =
      FourierChart.coordsToCircle (convexSobolevWeight hp hσ s) L N
        (fun n => (c : ℤ → ℂ) n) := by
    apply Subtype.ext
    funext n
    rw [NlsGge.Pilot.weightedProjection_apply, FourierChart.coordsToCircle_apply]
    by_cases hn : n ∈ FourierChart.Modes N
    · simp only [NlsGge.Pilot.symmetricModes, FiniteGap.extZeroFun, hn, ite_true, dite_true]
    · simp only [NlsGge.Pilot.symmetricModes, FiniteGap.extZeroFun, hn, ite_false, dite_false]
  rw [hc]
  exact FourierChart.smoothFromCoefficients_coordsToCircle hp hb hσ s hL N _

/-- Every sample of the physical Gaussian has, almost surely, an actual
weighted representative with exactly the same smooth realization. -/
theorem ae_weighted_representative (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs : 1 / 2 < s) :
    ∀ᵐ u ∂physicalGaussianLaw p b hp hb σ hσ L hL,
      ∃ c : WeightedCircle (convexSobolevWeight (lt_trans two_pos hp) hσ s) L,
        smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL c = u := by
  let : Fact (∀ r : ℝ, 0 < evenSeries σ r) :=
    ⟨IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hσ⟩
  have hr := NlsGge.Probability.ae_cmPhysicalCoefficients_range (evenSeries σ) L hL s hs
  change ∀ᵐ z ∂fourierCoordinateLaw (evenSeries σ) L,
    z ∈ Set.range (NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s) at hr
  have hm := (physicalGaussianLaw_characterization p b hp hb σ hσ L hL).2.1
  rw [← hm] at hr
  filter_upwards [ae_of_ae_map (measurable_smoothFourierCoefficients L).aemeasurable hr] with u hu
  obtain ⟨c, hc⟩ := hu
  let d : WeightedCircle (convexSobolevWeight (lt_trans two_pos hp) hσ s) L := c
  refine ⟨d, smoothFourierCoefficients_injective L hL ?_⟩
  exact (smoothFromCoefficients_fourier (lt_trans two_pos hp) hb hσ s hL d).trans hc

/-- The complete finite Fourier energies are absolutely summable, and the
finite lifted likelihoods converge at every weighted representative. No L¹
existence or convergence assumption is used. -/
theorem weighted_likelihood_projection_limit {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) (a₀ a₂ : ℝ)
    (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p) :
    let σ := physicalCorrection β a₀ a₂
    let w := convexSobolevWeight (lt_trans two_pos hp) hσ s
    ∃ hV : ∀ c : WeightedCircle w L,
        Summable (fun j : ℕ => |σ j * remainderOn w L j c|),
      (∀ (c : WeightedCircle w L) (j : ℕ),
        IntervalIntegrable (fun x => ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2)
          volume 0 L) ∧
      Continuous (scalarOnDomain w L σ hV) ∧
      ∃ hE : ∀ N : ℕ, FourierEnergySummable β L hL N,
        ∀ c : WeightedCircle w L,
          Tendsto (fun N : ℕ => liftedFourierDensity β σ L hL N (hE N)
            (smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL c)) atTop
            (𝓝 (Real.exp (-scalarOnDomain w L σ hV c +
              a₀ * periodCharge 0 L (fourierSeriesTsum L (c : ℤ → ℂ)) +
              a₂ * periodCharge 1 L (fourierSeriesTsum L (c : ℤ → ℂ))))) := by
  dsimp only
  let hp₀ : 0 < p := lt_trans two_pos hp
  let σ := physicalCorrection β a₀ a₂
  obtain ⟨hV, hint, hcont⟩ := weighted_scalar_domain hp hb σ hσ L hL s hs₁ hs₂
  obtain ⟨B, κ, R, hβw⟩ := hβ
  let hE : ∀ N : ℕ, FourierEnergySummable β L hL N := fun N z =>
    fourierChart_charge_absSummable hp hb β hβw.2.2.2.1 L hL N z
  refine ⟨hV, hint, hcont, hE, ?_⟩
  intro c
  have hproj := NlsGge.Pilot.weightedProjection_tendsto _ c
  have hscalar := hcont.continuousAt.tendsto.comp hproj
  have hcharge (j : ℕ) :=
    (continuous_weighted_charge hp₀ hb σ hσ s L hL j).continuousAt.tendsto.comp hproj
  have hlim := tendsto_exp_compensated a₀ a₂ hscalar (hcharge 0) (hcharge 1)
  apply hlim.congr
  intro N
  have heq := (fourierChart_likelihood_eq_remainder hp hb β
    ⟨B, κ, R, hβw⟩ a₀ a₂ hσ L hL N (fun n => (c : ℤ → ℂ) n)).2
  rw [← projection_realization_eq_chart hp₀ hb σ hσ s L hL c N] at heq
  dsimp only [liftedFourierDensity, fourierEnergy]
  rw [smoothFromCoefficients_fourier, ← Finset.sum_coe_sort]
  rw [← projection_realization_eq_chart hp₀ hb σ hσ s L hL c N]
  exact heq.symm

/-- Almost sure convergence of the actual finite lifted densities to the
finite compensated scalar on an actual representative. This theorem neither
asserts nor assumes that the limit is integrable. -/
theorem ae_likelihood_projection_limit {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) (a₀ a₂ : ℝ)
    (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p) :
    let σ := physicalCorrection β a₀ a₂
    let w := convexSobolevWeight (lt_trans two_pos hp) hσ s
    let γ := physicalGaussianLaw p b hp hb σ hσ L hL
    ∃ hV : ∀ c : WeightedCircle w L,
        Summable (fun j : ℕ => |σ j * remainderOn w L j c|),
      (∀ (c : WeightedCircle w L) (j : ℕ),
        IntervalIntegrable (fun x => ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2)
          volume 0 L) ∧
      Continuous (scalarOnDomain w L σ hV) ∧
      ∃ hE : ∀ N : ℕ, FourierEnergySummable β L hL N,
        ∀ᵐ u ∂γ, ∃ c : WeightedCircle w L,
          smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL c = u ∧
          Tendsto (fun N : ℕ => liftedFourierDensity β σ L hL N (hE N) u) atTop
            (𝓝 (Real.exp (-scalarOnDomain w L σ hV c +
              a₀ * periodCharge 0 L u.val.toFun + a₂ * periodCharge 1 L u.val.toFun))) := by
  dsimp only
  obtain ⟨hV, hint, hcont, hE, hlim⟩ :=
    weighted_likelihood_projection_limit hp hb β hβ a₀ a₂ hσ L hL s hs₁ hs₂
  refine ⟨hV, hint, hcont, hE, ?_⟩
  filter_upwards [ae_weighted_representative p b hp hb (physicalCorrection β a₀ a₂) hσ L hL s hs₁]
    with u hu
  obtain ⟨c, rfl⟩ := hu
  exact ⟨c, rfl, hlim c⟩

end NlsGge.Signed.Periodic.ScalarLikelihood
