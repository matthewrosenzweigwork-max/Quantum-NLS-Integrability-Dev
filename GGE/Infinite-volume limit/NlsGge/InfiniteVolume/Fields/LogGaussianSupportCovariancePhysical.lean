import NlsGge.InfiniteVolume.Fields.LogGaussianSupportCovariance
import NlsGge.Signed.GaussianSupport

/-! ST-08 conditional covariance block (hard-chain): the local first-moment input `hloc` for the
actual physical Gaussian `physicalGaussianLaw p b hp hb sc hsc L hL`, and the physical
specializations of the exported conditional bounds (only the ST-07 conditional-mean data remain
as hypotheses).

Route: on a compact set the first moment is bounded by length plus the local L² mass; the latter
is at most `N` periods of `∫₀ᴸ |u|²` (periodicity), which equals `Σ_n |û_n|²` (Parseval), whose
expectation is `Σ_n 1/S(ξ_n) < ∞` (certified `gaussian_support`, Sobolev order 0, and the
proper-complex coordinate second moments). -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace NlsGge.Thermodynamic.LogCovariance
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic NlsGge.Thermodynamic.LogGaussianLocalization

/-- Local L² mass of a translated periodic field is at most `N` periods. -/
theorem local_sq_le_periods (L : ℝ) (u : SmoothPeriodic L) (r h : ℝ) (hr : 0 ≤ r) (N : ℕ)
    (hN : 2 * r ≤ N * L) :
    ∫ x in (-r)..r, ‖u.val.toFun (x + h)‖ ^ 2 ≤ N * ∫ x in (0 : ℝ)..L, ‖u.val.toFun x‖ ^ 2 := by
  set f : ℝ → ℝ := fun y => ‖u.val.toFun y‖ ^ 2 with hf
  have hfc : Continuous f := (continuous_field L u).norm.pow 2
  have hper : Function.Periodic f L := fun y => by simp only [hf, u.property y]
  have hint : ∀ t₁ t₂, IntervalIntegrable f MeasureSpace.volume t₁ t₂ := fun t₁ t₂ =>
    hfc.intervalIntegrable t₁ t₂
  change ∫ x in (-r)..r, f (x + h) ≤ N * ∫ x in (0 : ℝ)..L, f x
  rw [intervalIntegral.integral_comp_add_right f h]
  have h1 : ∫ x in (-r + h)..(r + h), f x ≤ ∫ x in (-r + h)..(-r + h + (N : ℤ) • L), f x := by
    refine intervalIntegral.integral_mono_interval le_rfl (by linarith) ?_ ?_ (hint _ _)
    · rw [zsmul_eq_mul]; push_cast; linarith
    · exact Filter.Eventually.of_forall fun x => by positivity
  rw [hper.intervalIntegral_add_zsmul_eq (N : ℤ) (-r + h) hint,
    hper.intervalIntegral_add_eq (-r + h) 0, zero_add, zsmul_eq_mul] at h1
  simpa using h1

/-- First moment on a compact set, sample by sample. -/
theorem local_firstMoment_le (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (K : Set ℝ) (r : ℝ)
    (hKr : K ⊆ Set.Icc (-r) r) (hr : 0 ≤ r) (h : ℝ) (N : ℕ) (hN : 2 * r ≤ N * L) :
    ∫⁻ x in K, ‖u.val.toFun (x + h)‖ₑ ≤ ENNReal.ofReal (2 * r) +
      (N : ℝ≥0∞) * NlsGge.Measure.sequenceEnergy (fun _ => 1) (smoothFourierCoefficients L u) := by
  set g : ℝ → ℂ := fun x => u.val.toFun (x + h) with hg
  have hgc : Continuous g := (continuous_field L u).comp (continuous_id.add continuous_const)
  have hpw : ∀ x, ‖g x‖ₑ ≤ 1 + ENNReal.ofReal (‖g x‖ ^ 2) := by
    intro x
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (‖g x‖ - 1), norm_nonneg (g x)]
  have hIcc : ∫⁻ x in Set.Icc (-r) r, ENNReal.ofReal (‖g x‖ ^ 2) =
      ENNReal.ofReal (∫ x in (-r)..r, ‖g x‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact (ofReal_integral_eq_lintegral_ofReal (f := fun x => ‖g x‖ ^ 2)
      ((hgc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      (Filter.Eventually.of_forall fun _ => by positivity)).symm
  have hpars := smoothFourierCoefficients_parseval L hL u
  have hseq : NlsGge.Measure.sequenceEnergy (fun _ => 1) (smoothFourierCoefficients L u) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..L, ‖u.val.toFun x‖ ^ 2) := by
    rw [← hpars.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hpars.summable]
    unfold NlsGge.Measure.sequenceEnergy
    simp only [one_mul]
  calc ∫⁻ x in K, ‖g x‖ₑ ≤ ∫⁻ x in Set.Icc (-r) r, ‖g x‖ₑ := lintegral_mono_set hKr
    _ ≤ ∫⁻ x in Set.Icc (-r) r, (1 + ENNReal.ofReal (‖g x‖ ^ 2)) := lintegral_mono hpw
    _ = ENNReal.ofReal (2 * r) + ENNReal.ofReal (∫ x in (-r)..r, ‖g x‖ ^ 2) := by
        rw [lintegral_add_left measurable_const, hIcc, setLIntegral_const, one_mul,
          Real.volume_Icc]
        congr 2; ring
    _ ≤ ENNReal.ofReal (2 * r) +
          ENNReal.ofReal (N * ∫ x in (0 : ℝ)..L, ‖u.val.toFun x‖ ^ 2) := by
        gcongr
        exact local_sq_le_periods L u r h hr N hN
    _ = _ := by
        rw [hseq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- `hloc` for the actual physical Gaussian. -/
theorem physicalGaussian_local_firstMoment (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc) (L : ℝ) (hL : 0 < L) :
    ∀ K : Set ℝ, IsCompact K → ∀ h : ℝ,
      ∫⁻ u, (∫⁻ x in K, ‖u.val.toFun (x + h)‖ₑ) ∂physicalGaussianLaw p b hp hb sc hsc L hL < ⊤ := by
  intro K hK h
  set γ := physicalGaussianLaw p b hp hb sc hsc L hL
  obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall 0
  set r := max r₀ 0
  have hKr : K ⊆ Set.Icc (-r) r := by
    intro x hx
    have := hr₀ hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    constructor <;> [linarith [neg_abs_le x, le_max_left r₀ 0]; linarith [le_abs_self x,
      le_max_left r₀ 0]]
  have hr : 0 ≤ r := le_max_right _ _
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * r / L)
  have hN' : 2 * r ≤ N * L := by rwa [div_le_iff₀ hL] at hN
  have hp0 : (0 : ℝ) < p := by linarith
  have hS := NlsGge.Signed.IsConvexReference.evenSeries_pos hp0 hsc
  obtain ⟨_, hsum, -, -, hmap, -⟩ := gaussian_support p b hp hb sc hsc L hL 1 (by norm_num)
  have hsum0 : Summable (fun n : ℤ =>
      (fun _ : ℤ => (1 : ℝ)) n / NlsGge.Signed.evenSeries sc (physicalFrequency L n)) := by
    simpa [physicalSobolevWeight] using hsum 0
  have hfin := NlsGge.Measure.lintegral_sequenceEnergy_ne_top
    (fun n => NlsGge.Signed.evenSeries sc (physicalFrequency L n)) (fun _ => 1)
    (fun n => hS _) (fun _ => zero_le_one) hsum0
  have hE : ∫⁻ u, NlsGge.Measure.sequenceEnergy (fun _ => 1) (smoothFourierCoefficients L u) ∂γ ≠ ⊤ := by
    rw [← lintegral_map (NlsGge.Measure.measurable_sequenceEnergy _)
      (measurable_smoothFourierCoefficients L), hmap]
    exact hfin
  calc ∫⁻ u, (∫⁻ x in K, ‖u.val.toFun (x + h)‖ₑ) ∂γ
      ≤ ∫⁻ u, (ENNReal.ofReal (2 * r) + (N : ℝ≥0∞) *
          NlsGge.Measure.sequenceEnergy (fun _ => 1) (smoothFourierCoefficients L u)) ∂γ :=
        lintegral_mono fun u => local_firstMoment_le L hL u K r hKr hr h N hN'
    _ = ENNReal.ofReal (2 * r) * γ Set.univ + (N : ℝ≥0∞) *
          ∫⁻ u, NlsGge.Measure.sequenceEnergy (fun _ => 1) (smoothFourierCoefficients L u) ∂γ := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _
          (show Measurable fun u => NlsGge.Measure.sequenceEnergy (fun _ => 1)
            (smoothFourierCoefficients L u) from
            (NlsGge.Measure.measurable_sequenceEnergy _).comp
              (measurable_smoothFourierCoefficients L))]
    _ < ⊤ := by
        refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_,
          ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (lt_top_iff_ne_top.mpr hE)⟩
        have : IsProbabilityMeasure γ := (physicalGaussianLaw_characterization p b hp hb sc hsc L hL).1
        simp

/-- Physical specialization (energy): only the ST-07 conditional-mean data remain as hypotheses. -/
theorem physicalGaussian_residual_localizedEnergy_conditional
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc) (L : ℝ) (hL : 0 < L)
    (O : TopologicalSpace.Opens ℝ) (M : SmoothPeriodic L → SmoothPeriodic L)
    (hM : Measurable[observedSigma L O, borel (SmoothPeriodic L)] M)
    (hcond : ∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
      (fun u => (M u).val.toFun x) =ᵐ[physicalGaussianLaw p b hp hb sc hsc L hL]
        (physicalGaussianLaw p b hp hb sc hsc L hL)[fun u : SmoothPeriodic L => u.val.toFun x | observedSigma L O])
    (hind : Indep (MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ))) (observedSigma L O) (physicalGaussianLaw p b hp hb sc hsc L hL))
    {k : ℕ} (χ : Fin k → ℝ → ℝ) (hχ : ∀ i, Continuous (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) (T h : Fin k → ℝ) (w : PositiveWeight)
    (C : ℝ) (hC : 0 ≤ C)
    (hE : (∫⁻ u : SmoothPeriodic L,
      ∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i) u.val.toFun ∂physicalGaussianLaw p b hp hb sc hsc L hL) ≤
        ENNReal.ofReal C) :
    (∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
      (∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i)
        (fun x => u.val.toFun x - (M u).val.toFun x)) < ⊤) ∧
    Integrable (fun v : SmoothPeriodic L =>
      (∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i)
        (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
    (∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
      (physicalGaussianLaw p b hp hb sc hsc L hL)[fun v : SmoothPeriodic L =>
        (∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i)
          (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
            observedSigma L O] u ≤ C) := by
  have : IsProbabilityMeasure (physicalGaussianLaw p b hp hb sc hsc L hL) := (physicalGaussianLaw_characterization p b hp hb sc hsc L hL).1
  exact residual_localizedEnergy_conditional _ O M hM hcond hind
    (physicalGaussian_local_firstMoment p b hp hb sc hsc L hL) χ hχ hχc T h w C hC hE

/-- Physical specialization (tail `1 - P_R`). -/
theorem physicalGaussian_residual_localizedTail_conditional
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc) (L : ℝ) (hL : 0 < L)
    (O : TopologicalSpace.Opens ℝ) (M : SmoothPeriodic L → SmoothPeriodic L)
    (hM : Measurable[observedSigma L O, borel (SmoothPeriodic L)] M)
    (hcond : ∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
      (fun u => (M u).val.toFun x) =ᵐ[physicalGaussianLaw p b hp hb sc hsc L hL]
        (physicalGaussianLaw p b hp hb sc hsc L hL)[fun u : SmoothPeriodic L => u.val.toFun x | observedSigma L O])
    (hind : Indep (MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ))) (observedSigma L O) (physicalGaussianLaw p b hp hb sc hsc L hL))
    {k : ℕ} (χ : Fin k → ℝ → ℝ) (hχ : ∀ i, Continuous (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) (T h : Fin k → ℝ) (w : PositiveWeight)
    (R B : ℝ) (hB : 0 ≤ B)
    (hE : (∫⁻ u : SmoothPeriodic L,
      ∑ i : Fin k, localizedTail w (T i) R (χ i) (h i) u.val.toFun ∂physicalGaussianLaw p b hp hb sc hsc L hL) ≤
        ENNReal.ofReal B) :
    Integrable (fun v : SmoothPeriodic L =>
      (∑ i : Fin k, localizedTail w (T i) R (χ i) (h i)
        (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
    (∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
      (physicalGaussianLaw p b hp hb sc hsc L hL)[fun v : SmoothPeriodic L =>
        (∑ i : Fin k, localizedTail w (T i) R (χ i) (h i)
          (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
            observedSigma L O] u ≤ B) := by
  have : IsProbabilityMeasure (physicalGaussianLaw p b hp hb sc hsc L hL) := (physicalGaussianLaw_characterization p b hp hb sc hsc L hL).1
  exact residual_localizedTail_conditional _ O M hM hcond hind
    (physicalGaussian_local_firstMoment p b hp hb sc hsc L hL) χ hχ hχc T h w R B hB hE

/-- Assembly-ready form of the conditional part of the fifth ST-08 conjunct (fixed `L`, `O`):
from the ST-07 conditional-mean data (existence of `M` with observation measurability, the
conditional-expectation property and independence of the fluctuation) and the unconditional
energy/tail bounds with constant `C` and tail modulus `τ`, produce the SAME `M` with every
conditional clause of thm:ST-08, with the SAME `C` and `τ`. -/
theorem physicalGaussian_conditional_block
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc) (L : ℝ) (hL : 0 < L)
    (O : TopologicalSpace.Opens ℝ)
    {k : ℕ} (χ : Fin k → ℝ → ℝ) (hχ : ∀ i, Continuous (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) (T h : Fin k → ℝ) (w : PositiveWeight)
    (C : ℝ) (hC : 0 ≤ C) (τ : ℝ → ℝ) (hτ : ∀ R : ℝ, 0 ≤ R → 0 ≤ τ R)
    (hE : (∫⁻ u : SmoothPeriodic L,
      ∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i) u.val.toFun ∂physicalGaussianLaw p b hp hb sc hsc L hL) ≤
        ENNReal.ofReal C)
    (hTail : ∀ R : ℝ, 0 ≤ R → (∫⁻ u : SmoothPeriodic L,
      ∑ i : Fin k, localizedTail w (T i) R (χ i) (h i) u.val.toFun ∂physicalGaussianLaw p b hp hb sc hsc L hL) ≤
        ENNReal.ofReal (τ R))
    (hST07 : ∃ M : SmoothPeriodic L → SmoothPeriodic L,
      Measurable[observedSigma L O, borel (SmoothPeriodic L)] M ∧
      (∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
        (fun u => (M u).val.toFun x) =ᵐ[physicalGaussianLaw p b hp hb sc hsc L hL]
          (physicalGaussianLaw p b hp hb sc hsc L hL)[fun u : SmoothPeriodic L => u.val.toFun x | observedSigma L O]) ∧
      Indep (MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ))) (observedSigma L O) (physicalGaussianLaw p b hp hb sc hsc L hL)) :
    ∃ M : SmoothPeriodic L → SmoothPeriodic L,
      Measurable[observedSigma L O, borel (SmoothPeriodic L)] M ∧
      (∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
        (fun u => (M u).val.toFun x) =ᵐ[physicalGaussianLaw p b hp hb sc hsc L hL]
          (physicalGaussianLaw p b hp hb sc hsc L hL)[fun u : SmoothPeriodic L => u.val.toFun x | observedSigma L O]) ∧
      (∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
        (∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i)
          (fun x => u.val.toFun x - (M u).val.toFun x)) < ⊤) ∧
      Integrable (fun v : SmoothPeriodic L =>
        (∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i)
          (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
      (∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
        (physicalGaussianLaw p b hp hb sc hsc L hL)[fun v : SmoothPeriodic L =>
          (∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i)
            (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
              observedSigma L O] u ≤ C) ∧
      (∀ R : ℝ, 0 ≤ R →
        Integrable (fun v : SmoothPeriodic L =>
          (∑ i : Fin k, localizedTail w (T i) R (χ i) (h i)
            (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
        (∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
          (physicalGaussianLaw p b hp hb sc hsc L hL)[fun v : SmoothPeriodic L =>
            (∑ i : Fin k, localizedTail w (T i) R (χ i) (h i)
              (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
                observedSigma L O] u ≤ τ R)) := by
  obtain ⟨M, hM, hcond, hind⟩ := hST07
  obtain ⟨h1, h2, h3⟩ := physicalGaussian_residual_localizedEnergy_conditional p b hp hb sc hsc
    L hL O M hM hcond hind χ hχ hχc T h w C hC hE
  exact ⟨M, hM, hcond, h1, h2, h3, fun R hR =>
    physicalGaussian_residual_localizedTail_conditional p b hp hb sc hsc L hL O M hM hcond hind
      χ hχ hχc T h w R (τ R) (hτ R hR) (hTail R hR)⟩

end NlsGge.Thermodynamic.LogCovariance
