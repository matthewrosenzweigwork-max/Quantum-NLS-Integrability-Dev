import NlsGge.InfiniteVolume.Fields.LogGaussianSupportAssembly
import NlsGge.InfiniteVolume.Fields.GaussianLocalization

/-! ST-08: the complete approved logarithmic Gaussian support and compactness
statement, using the certified physical localization theorem ST-07. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace NlsGge.Thermodynamic
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic LogGaussianLocalization

/-- thm:ST-08 / proof:ST-08, complete approved statement. -/
theorem log_gaussian_support_compact
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2) :
    let hp₀ : 0 < p := lt_trans (by norm_num) hp
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r := NlsGge.Signed.IsConvexReference.evenSeries_pos hp₀ hsc
    let w := fun q => logSobolevWeight S hS q
    -- Exact support threshold and almost-sure divergence in the complement.
    (∀ (T : ℝ) (hT : 0 < T) (q : ℝ),
      let γ := physicalGaussianLaw p b hp hb sc hsc T hT
      MeasurableSet {u : SmoothPeriodic T |
        coeffNormSq (w q) T (smoothFourierCoefficients T u) < ⊤} ∧
      (γ {u : SmoothPeriodic T |
        coeffNormSq (w q) T (smoothFourierCoefficients T u) < ⊤} = 1 ↔ 1 < q) ∧
      (q ≤ 1 → ∀ᵐ u : SmoothPeriodic T ∂γ,
        coeffNormSq (w q) T (smoothFourierCoefficients T u) = ⊤)) ∧
    -- Inclusion is the identity on Fourier coefficients, and is compact.
    (∀ (T : ℝ), 0 < T → ∀ q₀ q : ℝ, 1 < q₀ → q₀ < q →
      ∃ A : LogWeightedCircle S hS q₀ T →L[ℂ] LogWeightedCircle S hS q T,
        (∀ (c : LogWeightedCircle S hS q₀ T) (n : ℤ), (A c : ℤ → ℂ) n = (c : ℤ → ℂ) n) ∧
        IsCompactOperator A) ∧
    -- Bounded Gevrey multiplication, including changes of containing circle.
    -- The defining Fourier matrix series converges, with its exact physical normalization.
    (∀ χ : ℝ → ℝ, NlsGge.InfiniteVolume.Analysis.IsGevrey σ χ → HasCompactSupport χ →
      ∀ (T L : ℝ), 0 < T → 0 < L →
      (∃ a : ℝ, tsupport χ ⊆ Set.Ioo a (a + T)) → ∀ q h : ℝ,
      ∃ A : LogWeightedCircle S hS q L →L[ℂ] LogWeightedCircle S hS q T,
        (∀ (c : LogWeightedCircle S hS q L) (m : ℤ),
          HasSum (fun n : ℤ =>
            (((Real.sqrt (L * T) : ℝ) : ℂ)⁻¹) *
              cutoffFourier χ (freq T m - freq L n) *
              Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ)) * (c : ℤ → ℂ) n)
            ((A c : ℤ → ℂ) m)) ∧
        (∀ (f : SmoothPeriodic L) (c : LogWeightedCircle S hS q L),
          (c : ℤ → ℂ) = smoothFourierCoefficients L f →
          ∀ m : ℤ, (A c : ℤ → ℂ) m =
            cellFourierCoeff T (localizedField χ h f.val.toFun) m)) ∧
    -- Equivalent supported norms; constants precede the supported field.
    (∀ (q : ℝ) (K : Set ℝ), IsCompact K → ∀ (T T' : ℝ), 0 < T → 0 < T' →
      (∃ a : ℝ, K ⊆ Set.Ioo a (a + T)) →
      (∃ a : ℝ, K ⊆ Set.Ioo a (a + T')) →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ f : SmoothLocal, tsupport f.toFun ⊆ K →
        cellWeightedNormSq (w q) T' f.toFun ≤
          ENNReal.ofReal (C ^ 2) * cellWeightedNormSq (w q) T f.toFun ∧
        cellWeightedNormSq (w q) T f.toFun ≤
          ENNReal.ofReal (C ^ 2) * cellWeightedNormSq (w q) T' f.toFun) ∧
    -- Finite tuples, arbitrary translated patches, all physical periods L ≥ 1.
    (∀ (k : ℕ) (χ : Fin k → ℝ → ℝ) (T : Fin k → ℝ),
      (∀ i, NlsGge.InfiniteVolume.Analysis.IsGevrey σ (χ i) ∧ HasCompactSupport (χ i)) →
      (∀ i, 0 < T i) →
      (∀ i, ∃ a : ℝ, tsupport (χ i) ⊆ Set.Ioo a (a + T i)) →
      ∀ q₀ q : ℝ, 1 < q₀ → q₀ < q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ h : Fin k → ℝ,
        let γ := physicalGaussianLaw p b hp hb sc hsc L hL
        (∫⁻ u : SmoothPeriodic L,
          ∑ i : Fin k, localizedEnergy (w q) (T i) (χ i) (h i) u.val.toFun ∂γ) ≤
            ENNReal.ofReal C ∧
        (∀ R : ℝ, 0 ≤ R →
          (∫⁻ u : SmoothPeriodic L,
            ∑ i : Fin k, localizedTail (w q) (T i) R (χ i) (h i) u.val.toFun ∂γ) ≤
              ENNReal.ofReal (C * logWeightL R ^ (-(q - q₀)))) ∧
        -- Conditional means are constructed, not added as assumptions.
        (∀ O : TopologicalSpace.Opens ℝ,
          ∃ M : SmoothPeriodic L → SmoothPeriodic L,
            Measurable[observedSigma L O, borel (SmoothPeriodic L)] M ∧
            (∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ ∧
              (fun u => (M u).val.toFun x) =ᵐ[γ]
                γ[fun u : SmoothPeriodic L => u.val.toFun x | observedSigma L O]) ∧
            (∀ᵐ u ∂γ,
              (∑ i : Fin k, localizedEnergy (w q) (T i) (χ i) (h i)
                (fun x => u.val.toFun x - (M u).val.toFun x)) < ⊤) ∧
            Integrable (fun v : SmoothPeriodic L =>
              (∑ i : Fin k, localizedEnergy (w q) (T i) (χ i) (h i)
                (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) γ ∧
            (∀ᵐ u ∂γ,
              γ[fun v : SmoothPeriodic L =>
                (∑ i : Fin k, localizedEnergy (w q) (T i) (χ i) (h i)
                  (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
                    observedSigma L O] u ≤ C) ∧
            (∀ R : ℝ, 0 ≤ R →
              Integrable (fun v : SmoothPeriodic L =>
                (∑ i : Fin k, localizedTail (w q) (T i) R (χ i) (h i)
                  (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) γ ∧
              (∀ᵐ u ∂γ,
                γ[fun v : SmoothPeriodic L =>
                  (∑ i : Fin k, localizedTail (w q) (T i) R (χ i) (h i)
                    (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
                      observedSigma L O] u ≤ C * logWeightL R ^ (-(q - q₀))))) ) := by
  exact log_gaussian_support_compact_of_ST07 p b hp hb sc hsc σ hσ₁ hσp
    (gaussian_localization_harmonic_lift p b hp hb sc hsc σ hσ₁ hσp)

end NlsGge.Thermodynamic
