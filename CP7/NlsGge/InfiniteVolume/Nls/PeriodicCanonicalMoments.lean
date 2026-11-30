import NlsGge.InfiniteVolume.Nls.PeriodicStationarityConditional
import Mathlib.MeasureTheory.Integral.Prod

/-! Uniform canonical spatial moments and finite differential-polynomial moments.
MO-14 is the COMPLETE approved two-clause statement, not just a requested bound.
FP-08 is the COMPLETE approved invariance statement for the SAME periodic flow. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe
open NlsGge.Hierarchy.Positive
namespace NlsGge.InfiniteVolume.Nls

section ExactSpatialMoments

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

include hFP08

/-- MO-14's canonical clause and SAME-flow time stationarity give all
spatial moments uniformly in L>=1,t,x, including m=0. -/
theorem periodic_spatial_moments_of_MO14_FP08
    (hMO14 : (∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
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
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (hν : ∀ L : {L : ℝ // 0 < L},
      IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) :
    ∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
      ∀ L : {L : ℝ // 0 < L}, 1 ≤ L.val → ∀ t x : ℝ,
        let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
          hFlow L.val L.property).2.choose
        (∫⁻ u, ENNReal.ofReal (‖spatialJet m u (t, x)‖ ^ (2 * q))
          ∂((ν L : Measure (SmoothPeriodic L.val)).map T)) ≤ ENNReal.ofReal C := by
  intro m q hq
  obtain ⟨C, hC, hbound⟩ := hMO14.2 p b hp hb β hβ
    (fun L hL => (ν ⟨L, hL⟩ : Measure (SmoothPeriodic L)))
    (fun _ _ => inferInstance) (fun L hL => hν ⟨L, hL⟩) m q hq
  refine ⟨C, hC, fun L hL t x => ?_⟩
  dsimp only
  rw [periodic_spatialJet_lintegral_of_FP08 hFP08 hFlow p b hp hb β hβ
    L.val L.property (ν L) (hν L) m q t x]
  rw [← ofReal_integral_eq_lintegral_ofReal (hbound L.val L.property hL x).1
    (Filter.Eventually.of_forall fun u => pow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal (hbound L.val L.property hL x).2

end ExactSpatialMoments

/-- The elementary Cauchy--Schwarz/Young bound for two polynomial factors.
It uses the available higher even moments, with no independence assumption. -/
theorem norm_mul_even_pow_le (z w : ℂ) (q : ℕ) :
    ‖z * w‖ ^ (2 * q) ≤ ‖z‖ ^ (2 * (2 * q)) + ‖w‖ ^ (2 * (2 * q)) := by
  rw [norm_mul, mul_pow]
  have hz : 0 ≤ ‖z‖ ^ (2 * q) := pow_nonneg (norm_nonneg _) _
  have hw : 0 ≤ ‖w‖ ^ (2 * q) := pow_nonneg (norm_nonneg _) _
  have hez : ‖z‖ ^ (2 * (2 * q)) = (‖z‖ ^ (2 * q)) ^ 2 := by rw [← pow_mul]; congr 1; omega
  have hew : ‖w‖ ^ (2 * (2 * q)) = (‖w‖ ^ (2 * q)) ^ 2 := by rw [← pow_mul]; congr 1; omega
  rw [hez, hew]
  nlinarith only [sq_nonneg (‖z‖ ^ (2 * q) - ‖w‖ ^ (2 * q)), mul_nonneg hz hw]

/-- Every finite spatial differential polynomial has uniform even moments
under any family having all spatial-jet moments. The induction is on the
literal finite expression, and multiplication consumes higher moments. -/
theorem IsJetPoly.uniform_even_moments
    {ι : Type*} (P : ι → ProbabilityMeasure SmoothNlsPath)
    (hspatial : ∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : ι, ∀ t x : ℝ,
        (∫⁻ u, ENNReal.ofReal (‖spatialJet m u (t, x)‖ ^ (2 * q))
          ∂(P i : Measure SmoothNlsPath)) ≤ ENNReal.ofReal C)
    {Ψ : SmoothNlsPath → ℝ × ℝ → ℂ} (hΨ : IsJetPoly Ψ) :
    ∀ q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ι, ∀ t x : ℝ,
      (∫⁻ u, ENNReal.ofReal (‖Ψ u (t, x)‖ ^ (2 * q))
        ∂(P i : Measure SmoothNlsPath)) ≤ ENNReal.ofReal C := by
  induction hΨ with
  | jet m => exact hspatial m
  | const c =>
    intro q _
    refine ⟨‖c‖ ^ (2 * q), pow_nonneg (norm_nonneg _) _, fun i t x => ?_⟩
    simp only [lintegral_const, measure_univ, mul_one, le_refl]
  | @add f g hf hg ihf ihg =>
    intro q hq
    obtain ⟨A, hA, hAf⟩ := ihf q hq
    obtain ⟨B, hB, hBg⟩ := ihg q hq
    let K : ℝ := 2 ^ (2 * q - 1)
    have hK : 0 ≤ K := pow_nonneg (by norm_num) _
    refine ⟨K * (A + B), mul_nonneg hK (add_nonneg hA hB), fun i t x => ?_⟩
    have hfm : Measurable (fun u => ENNReal.ofReal (‖f u (t, x)‖ ^ (2 * q))) :=
      ((hf.continuous.comp (continuous_id.prodMk continuous_const)).norm.pow _).measurable.ennreal_ofReal
    have hgm : Measurable (fun u => ENNReal.ofReal (‖g u (t, x)‖ ^ (2 * q))) :=
      ((hg.continuous.comp (continuous_id.prodMk continuous_const)).norm.pow _).measurable.ennreal_ofReal
    calc
      _ ≤ ∫⁻ u, ENNReal.ofReal K *
          (ENNReal.ofReal (‖f u (t, x)‖ ^ (2 * q)) +
            ENNReal.ofReal (‖g u (t, x)‖ ^ (2 * q))) ∂(P i : Measure SmoothNlsPath) := by
        apply lintegral_mono
        intro u
        dsimp only
        rw [← ENNReal.ofReal_add (pow_nonneg (norm_nonneg _) _)
          (pow_nonneg (norm_nonneg _) _), ← ENNReal.ofReal_mul hK]
        apply ENNReal.ofReal_le_ofReal
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans
          (add_pow_le (norm_nonneg _) (norm_nonneg _) _)
      _ = ENNReal.ofReal K * ((∫⁻ u, ENNReal.ofReal (‖f u (t, x)‖ ^ (2 * q)) ∂(P i : Measure SmoothNlsPath)) +
          ∫⁻ u, ENNReal.ofReal (‖g u (t, x)‖ ^ (2 * q)) ∂(P i : Measure SmoothNlsPath)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hfm]
      _ ≤ ENNReal.ofReal K * (ENNReal.ofReal A + ENNReal.ofReal B) :=
        mul_le_mul_right (add_le_add (hAf i t x) (hBg i t x)) _
      _ = _ := by rw [← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_mul hK]
  | @mul f g hf hg ihf ihg =>
    intro q hq
    obtain ⟨A, hA, hAf⟩ := ihf (2 * q) (by omega)
    obtain ⟨B, hB, hBg⟩ := ihg (2 * q) (by omega)
    refine ⟨A + B, add_nonneg hA hB, fun i t x => ?_⟩
    calc
      _ ≤ ∫⁻ u, ENNReal.ofReal (‖f u (t, x)‖ ^ (2 * (2 * q))) +
          ENNReal.ofReal (‖g u (t, x)‖ ^ (2 * (2 * q))) ∂(P i : Measure SmoothNlsPath) := by
        apply lintegral_mono
        intro u
        dsimp only
        rw [← ENNReal.ofReal_add (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)]
        exact ENNReal.ofReal_le_ofReal (norm_mul_even_pow_le _ _ q)
      _ = (∫⁻ u, ENNReal.ofReal (‖f u (t, x)‖ ^ (2 * (2 * q))) ∂(P i : Measure SmoothNlsPath)) +
          ∫⁻ u, ENNReal.ofReal (‖g u (t, x)‖ ^ (2 * (2 * q))) ∂(P i : Measure SmoothNlsPath) := by
        apply lintegral_add_left
        exact ((hf.continuous.comp (continuous_id.prodMk continuous_const)).norm.pow _).measurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal A + ENNReal.ofReal B := add_le_add (hAf i t x) (hBg i t x)
      _ = _ := (ENNReal.ofReal_add hA hB).symm
  | @star f hf ih =>
    simpa only [norm_star] using ih

end NlsGge.InfiniteVolume.Nls
