import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftEvaluation
import NlsGge.InfiniteVolume.Fields.SmoothTopology

/-!
Smooth conditional means for the actual periodic Gaussian in ST-07.
The Hilbert conditional expectation has finite weighted norm at every sample;
Fourier synthesis therefore gives a smooth periodic version. Point evaluation
commutes with conditional expectation as a continuous real linear map.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic NlsGge.Probability

/-- Same-coefficient smooth synthesis on the real Gaussian Hilbert carrier. -/
def hilbertSmooth {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : NlsGge.Signed.IsConvexReference p b sc)
    [Fact (∀ r, 0 < NlsGge.Signed.evenSeries sc r)]
    (s : ℝ) {L : ℝ} (hL : 0 < L)
    (z : GaussianHilbert (NlsGge.Signed.evenSeries sc) L s) : SmoothPeriodic L :=
  smoothFromCoefficients hp hb hsc s hL
    (show WeightedCircle (convexSobolevWeight hp hsc s) L from z)

theorem hilbertSmooth_fourier {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : NlsGge.Signed.IsConvexReference p b sc)
    [Fact (∀ r, 0 < NlsGge.Signed.evenSeries sc r)]
    (s : ℝ) {L : ℝ} (hL : 0 < L)
    (z : GaussianHilbert (NlsGge.Signed.evenSeries sc) L s) :
    smoothFourierCoefficients L (hilbertSmooth hp hb hsc s hL z) =
      cmPhysicalCoefficients (NlsGge.Signed.evenSeries sc) L s z :=
  smoothFromCoefficients_fourier hp hb hsc s hL _

/-- Fourier recovery identifies synthesis with the original smooth sample. -/
theorem hilbertSmooth_eq_of_fourier {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : NlsGge.Signed.IsConvexReference p b sc)
    [Fact (∀ r, 0 < NlsGge.Signed.evenSeries sc r)]
    (s : ℝ) {L : ℝ} (hL : 0 < L)
    (z : GaussianHilbert (NlsGge.Signed.evenSeries sc) L s) (u : SmoothPeriodic L)
    (hz : cmPhysicalCoefficients (NlsGge.Signed.evenSeries sc) L s z =
      smoothFourierCoefficients L u) : hilbertSmooth hp hb hsc s hL z = u :=
  smoothFourierCoefficients_injective L hL ((hilbertSmooth_fourier hp hb hsc s hL z).trans hz)

theorem measurable_hilbertSmooth {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : NlsGge.Signed.IsConvexReference p b sc)
    [Fact (∀ r, 0 < NlsGge.Signed.evenSeries sc r)]
    (s : ℝ) {L : ℝ} (hL : 0 < L) :
    Measurable (hilbertSmooth hp hb hsc s hL) :=
  measurable_smoothFromCoefficients hp hb hsc s hL

/-- Synthesis agrees with the continuous point evaluation at every vector. -/
theorem hilbertSmooth_eval {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : NlsGge.Signed.IsConvexReference p b sc)
    [Fact (∀ r, 0 < NlsGge.Signed.evenSeries sc r)]
    (s : ℝ) {L : ℝ} (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / NlsGge.Signed.evenSeries sc (physicalFrequency L n)))
    (x : ℝ) (z : GaussianHilbert (NlsGge.Signed.evenSeries sc) L s) :
    (hilbertSmooth hp hb hsc s hL z).val.toFun x =
      Lift.pointEvalC (NlsGge.Signed.evenSeries sc) L s hL hsum x z := by
  rw [← (Lift.pointEvalC_hasSum (NlsGge.Signed.evenSeries sc) L s hL hsum x z).tsum_eq]
  change (∑' n : ℤ, cmPhysicalCoefficients (NlsGge.Signed.evenSeries sc) L s z n *
    ((Real.sqrt L : ℂ)⁻¹ * Complex.exp (Complex.I * (freq L n : ℂ) * (x : ℂ)))) = _
  apply tsum_congr
  intro n
  have he : Lift.evalCoeff L x n = (Real.sqrt L : ℂ)⁻¹ *
      Complex.exp (Complex.I * (freq L n : ℂ) * (x : ℂ)) := by
    unfold Lift.evalCoeff physicalFrequency freq
    push_cast
    congr 2
    ring
  rw [he, mul_comm]

/-- The Borel smooth-restriction sigma-algebra, with the ambient space kept explicit. -/
@[instance_reducible] def smoothRestrictionSigma (L : ℝ) (O : TopologicalSpace.Opens ℝ) :
    MeasurableSpace (SmoothPeriodic L) :=
  MeasurableSpace.comap
    (fun u : SmoothPeriodic L => SmoothField.restrict (show O ≤ ⊤ from le_top) u.val)
    (borel (SmoothField O))

theorem smoothRestrictionSigma_le (L : ℝ) (O : TopologicalSpace.Opens ℝ) :
    smoothRestrictionSigma L O ≤ (inferInstance : MeasurableSpace (SmoothPeriodic L)) := by
  exact ((SmoothField.continuous_restrict (show O ≤ ⊤ from le_top)).comp
    continuous_subtype_val).measurable.comap_le

/-- Smooth synthesis of the Hilbert conditional expectation. There is no
exceptional-value branch: every Hilbert vector synthesizes a smooth field. -/
def smoothConditionalMean {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : NlsGge.Signed.IsConvexReference p b sc)
    [Fact (∀ r, 0 < NlsGge.Signed.evenSeries sc r)]
    (s : ℝ) {L : ℝ} (hL : 0 < L) (γ : Measure (SmoothPeriodic L))
    (K : SmoothPeriodic L → GaussianHilbert (NlsGge.Signed.evenSeries sc) L s)
    (O : TopologicalSpace.Opens ℝ) : SmoothPeriodic L → SmoothPeriodic L :=
  hilbertSmooth hp hb hsc s hL ∘ γ[K | smoothRestrictionSigma L O]

theorem measurable_smoothConditionalMean {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : NlsGge.Signed.IsConvexReference p b sc)
    [Fact (∀ r, 0 < NlsGge.Signed.evenSeries sc r)]
    (s : ℝ) {L : ℝ} (hL : 0 < L) (γ : Measure (SmoothPeriodic L))
    (K : SmoothPeriodic L → GaussianHilbert (NlsGge.Signed.evenSeries sc) L s)
    (O : TopologicalSpace.Opens ℝ) :
    Measurable[smoothRestrictionSigma L O, borel (SmoothPeriodic L)]
      (smoothConditionalMean hp hb hsc s hL γ K O) := by
  rw [← BorelSpace.measurable_eq (α := SmoothPeriodic L)]
  exact (measurable_hilbertSmooth hp hb hsc s hL).comp
    stronglyMeasurable_condExp.measurable

theorem smoothConditionalMean_fourier {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : NlsGge.Signed.IsConvexReference p b sc)
    [Fact (∀ r, 0 < NlsGge.Signed.evenSeries sc r)]
    (s : ℝ) {L : ℝ} (hL : 0 < L) (γ : Measure (SmoothPeriodic L))
    (K : SmoothPeriodic L → GaussianHilbert (NlsGge.Signed.evenSeries sc) L s)
    (O : TopologicalSpace.Opens ℝ) (u : SmoothPeriodic L) :
    smoothFourierCoefficients L (smoothConditionalMean hp hb hsc s hL γ K O u) =
      cmPhysicalCoefficients (NlsGge.Signed.evenSeries sc) L s
        (γ[K | smoothRestrictionSigma L O] u) :=
  hilbertSmooth_fourier hp hb hsc s hL _

/-- The smooth-field-valued, observation-measurable conditional mean in ST-07.
The conditioning sigma-algebra is literally the smooth restriction sigma-algebra.
Gaussianity, independence and the local trace estimates are separate obligations. -/
theorem exists_smooth_conditional_mean
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (O : TopologicalSpace.Opens ℝ) :
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    ∃ M : SmoothPeriodic L → SmoothPeriodic L,
      Measurable[smoothRestrictionSigma L O, borel (SmoothPeriodic L)] M ∧
      ∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ ∧
        (fun u => (M u).val.toFun x) =ᵐ[γ]
          γ[fun u : SmoothPeriodic L => u.val.toFun x | smoothRestrictionSigma L O] := by
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let S := NlsGge.Signed.evenSeries sc
  let : Fact (∀ r, 0 < S r) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos hp₀ hsc⟩
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  obtain ⟨_, hsum, _, _, _, _, Γ, hΓ, _⟩ :=
    gaussian_support p b hp hb sc hsc L hL 1 (by norm_num)
  rcases hΓ with ⟨hprobΓ, _, hrep, hsq, _⟩
  obtain ⟨_, _, K, _, _, hK, _, _, hmap, hsample, _⟩ := hrep
  have : IsProbabilityMeasure Γ := hprobΓ
  have hKI : Integrable K γ := by
    have hI : Integrable id (γ.map K) := by
      rw [hmap]
      exact ((memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hsq).integrable (by norm_num)
    exact hI.comp_measurable hK
  let H : SmoothPeriodic L → GaussianHilbert S L 1 := γ[K | smoothRestrictionSigma L O]
  let M : SmoothPeriodic L → SmoothPeriodic L := smoothConditionalMean hp₀ hb hsc 1 hL γ K O
  refine ⟨M, ?_, ?_⟩
  · exact measurable_smoothConditionalMean hp₀ hb hsc 1 hL γ K O
  intro x
  let ev := Lift.pointEvalC S L 1 hL hsum x
  have heval : (fun u => ev (K u)) =ᵐ[γ] (fun u : SmoothPeriodic L => u.val.toFun x) :=
    Lift.pointEvalC_physical_ae p b hp hb sc hsc L hL 1 hsum K hsample x
  refine ⟨(ev.integrable_comp hKI).congr heval, ?_⟩
  have heq : (fun u => (M u).val.toFun x) = fun u => ev (H u) := by
    funext u
    exact hilbertSmooth_eval hp₀ hb hsc 1 hL hsum x (H u)
  rw [heq]
  exact (ev.comp_condExp_comm hKI).trans (condExp_congr_ae heval)

end NlsGge.Thermodynamic.GaussianLocalization
