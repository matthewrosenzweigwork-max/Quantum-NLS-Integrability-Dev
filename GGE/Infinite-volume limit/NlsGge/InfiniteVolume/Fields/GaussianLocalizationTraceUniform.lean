import NlsGge.InfiniteVolume.Fields.GaussianLocalizationTraceIdentity
import NlsGge.InfiniteVolume.Fields.LocalizedGaussianTrace

/-! Uniform same-constant trace and tail estimates for a fixed finite tuple. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed
  NlsGge.Signed.Periodic NlsGge.Probability

/-- Measurability of the original physical localized energy, with the null-set
representative explicitly supplied by the certified Hilbert realization. -/
theorem aemeasurable_physical_localization_energy
    {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    {L T s : ℝ} (hL : 0 < L) (hT : 0 < T) (hs : (1 : ℝ) / 2 < s)
    (hσ : 0 < σ) (hσp : σ < p / 2)
    {χ : ℝ → ℝ} (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) (h : ℝ) :
    AEMeasurable (fun u : SmoothPeriodic L =>
      cellWeightedNormSq (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T
        (fun x => (χ x : ℂ) * u.val.toFun (x + h)))
          (physicalGaussianLaw p b hp hb sc hsc L hL) := by
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let S := evenSeries sc
  let : Fact (∀ r, 0 < S r) := ⟨hsc.evenSeries_pos hp₀⟩
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  obtain ⟨_, _, _, _, _, _, Γ, hΓ, _⟩ :=
    gaussian_support p b hp hb sc hsc L hL s hs
  obtain ⟨_, _, hrep, _⟩ := hΓ
  obtain ⟨_, _, K, _, _, hK, _, _, _, hsample, _⟩ := hrep
  let E := fun z : GaussianHilbert S L s =>
    cellWeightedNormSq (convexSobolevWeight hp₀ hsc s) T
      (fun x => (χ x : ℂ) * (hilbertSmooth hp₀ hb hsc s hL z).val.toFun (x + h))
  have hE : Measurable E :=
    measurable_hilbert_localization_energy hp hb hsc hL hT s hσ hσp hχ hc h
  apply (hE.comp hK).aemeasurable.congr
  filter_upwards [hsample] with u hu
  dsimp only [Function.comp_apply, E]
  rw [hilbertSmooth_eq_of_fourier hp₀ hb hsc s hL (K u) u hu]

/-- Increasing the Sobolev index decreases the extended coefficient energy. -/
theorem coeffNormSq_sobolev_antitone (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
    (T : ℝ) (c : ℤ → ℂ) {s₀ s : ℝ} (hs : s₀ ≤ s) :
    coeffNormSq (sobolevWeight S hS s) T c ≤
      coeffNormSq (sobolevWeight S hS s₀) T c := by
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply ENNReal.ofReal_le_ofReal
  have h := sobolevWeight_tail_le S hS hs (R := 0) (r := freq T n) le_rfl (abs_nonneg _)
  simpa only [zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.one_rpow, one_mul] using h

/-- A single constant bounds the actual finite-tuple localization trace and
its polynomially vanishing Fourier tails, before every period and translation. -/
theorem physical_localization_tuple_trace_tail_uniform
    {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2)
    (k : ℕ) (χ : Fin k → ℝ → ℝ) (T : Fin k → ℝ)
    (hχ : ∀ i, IsGevrey σ (χ i) ∧ HasCompactSupport (χ i))
    (hT : ∀ i, 0 < T i) {s s₀ : ℝ} (hs₀ : (1 : ℝ) / 2 < s₀) (hs : s₀ < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ h : Fin k → ℝ,
      let γ := physicalGaussianLaw p b hp hb sc hsc L hL
      let w := fun t => convexSobolevWeight (lt_trans (by norm_num) hp) hsc t
      (∫⁻ u : SmoothPeriodic L, ∑ i : Fin k,
        cellWeightedNormSq (w s) (T i)
          (fun x => (χ i x : ℂ) * u.val.toFun (x + h i)) ∂γ) ≤ ENNReal.ofReal C ∧
      ∀ R : ℝ, 0 ≤ R →
        (∫⁻ u : SmoothPeriodic L, ∑ i : Fin k, ∑' n : ℤ,
          if R < |freq (T i) n| then
            ENNReal.ofReal ((w s).toFun (freq (T i) n)) *
              (‖cellFourierCoeff (T i) (fun x => (χ i x : ℂ) *
                u.val.toFun (x + h i)) n‖₊ : ℝ≥0∞) ^ 2 else 0 ∂γ) ≤
            ENNReal.ofReal (C * (1 + R ^ 2) ^ (-(s - s₀))) := by
  classical
  have hex (i : Fin k) := physical_localization_trace_uniform hp hb hsc hσ hσp
    (hχ i).1 (hχ i).2 hs₀ (hT i)
  choose C hC hbound using hex
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), fun L hL hL₁ h => ?_⟩
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let S := evenSeries sc
  let hS : ∀ r, 0 < S r := hsc.evenSeries_pos hp₀
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  let E := fun t (u : SmoothPeriodic L) => ∑ i : Fin k,
    cellWeightedNormSq (convexSobolevWeight hp₀ hsc t) (T i)
      (fun x => (χ i x : ℂ) * u.val.toFun (x + h i))
  have htrace₀ : (∫⁻ u, E s₀ u ∂γ) ≤ ENNReal.ofReal (∑ i, C i) := by
    rw [show (∫⁻ u, E s₀ u ∂γ) = ∑ i : Fin k, ∫⁻ u : SmoothPeriodic L,
      cellWeightedNormSq (convexSobolevWeight hp₀ hsc s₀) (T i)
        (fun x => (χ i x : ℂ) * u.val.toFun (x + h i)) ∂γ from
      lintegral_finsetSum' _ (fun i _ => aemeasurable_physical_localization_energy
        hp hb hsc hL (hT i) hs₀ hσ hσp (hχ i).1 (hχ i).2 (h i)),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hC i)]
    exact Finset.sum_le_sum (fun i _ => hbound i L hL hL₁ (h i))
  constructor
  · exact (lintegral_mono (fun u => Finset.sum_le_sum (fun i _ =>
      coeffNormSq_sobolev_antitone S hS (T i)
        (cellFourierCoeff (T i) (fun x => (χ i x : ℂ) * u.val.toFun (x + h i))) hs.le))).trans htrace₀
  intro R hR
  let a : ℝ := (1 + R ^ 2) ^ (-(s - s₀))
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal a * E s₀ u ∂γ := by
      apply lintegral_mono
      intro u
      dsimp only [E]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => coeff_tail_le S hS (T i)
        (cellFourierCoeff (T i) (fun x => (χ i x : ℂ) * u.val.toFun (x + h i))) hs.le hR)
    _ = ENNReal.ofReal a * ∫⁻ u, E s₀ u ∂γ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal (∑ i, C i) :=
      mul_le_mul_of_nonneg_left htrace₀ (by positivity)
    _ = _ := by rw [← ENNReal.ofReal_mul ha]; congr 1; ring

end NlsGge.Thermodynamic.GaussianLocalization
