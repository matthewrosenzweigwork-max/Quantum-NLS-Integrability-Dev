import NlsGge.InfiniteVolume.Fields.GaussianLocalizationHarmonicPhysical
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationIntrinsicLift
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationTraceUniform
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationTuple
import NlsGge.InfiniteVolume.Fields.SupportedEnergy
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationResidualBounds
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationResidualMean

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace NlsGge.Thermodynamic
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed.Periodic
open GaussianLocalization

/-- thm:ST-07 / proof:ST-07, complete approved statement. -/
theorem gaussian_localization_harmonic_lift
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2) :
    let hp₀ : 0 < p := lt_trans (by norm_num) hp
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r := NlsGge.Signed.IsConvexReference.evenSeries_pos hp₀ hsc
    letI : Fact (∀ r, 0 < S r) := ⟨hS⟩
    let w := fun t => convexSobolevWeight hp₀ hsc t
    let d := 1 - 2 / p
    -- Cross-circle multiplication, hence also t=0 (the real CM space).
    (∀ (χ : ℝ → ℝ), CompactGevrey σ χ → ∀ (T L : ℝ) (hT : 0 < T)
      (hL : 0 < L), (∃ a : ℝ, tsupport χ ⊆ Set.Ioo a (a + T)) → ∀ t h : ℝ,
      ∃ A : WeightedCircle (w t) L →L[ℂ] WeightedCircle (w t) T,
        ∀ (c : WeightedCircle (w t) L) (n : ℤ),
          (A c : ℤ → ℂ) n = cellFourierCoeff T
            (localizedField χ h (convexFieldOfCoeffs hp₀ hb hsc t hL c)) n) ∧
    -- Supported spaces: absolute derivative formula and exact circle independence.
    (∀ (f : SmoothLocal) (T T' : ℝ), 0 < T → 0 < T' →
      HasCompactSupport f.toFun →
      (∃ a : ℝ, tsupport f.toFun ⊆ Set.Ioo a (a + T)) →
      (∃ a : ℝ, tsupport f.toFun ⊆ Set.Ioo a (a + T')) →
      intrinsicEnergy S hS T f.toFun < ⊤ →
      intrinsicEnergy S hS T' f.toFun = intrinsicEnergy S hS T f.toFun ∧
      Summable (fun j : ℕ => |sc j| * ∫ x : ℝ, ‖iteratedDeriv j f.toFun x‖ ^ 2) ∧
      (∀ j : ℕ, Integrable (fun x : ℝ => ‖iteratedDeriv j f.toFun x‖ ^ 2)) ∧
      (intrinsicEnergy S hS T f.toFun).toReal =
        2 * ∑' j : ℕ, sc j * ∫ x : ℝ, ‖iteratedDeriv j f.toFun x‖ ^ 2) ∧
    -- Actual CM inclusion, not merely a Hilbert space with a CM name.
    (∀ (f : SmoothLocal) (T : ℝ), 0 < T → HasCompactSupport f.toFun →
      (∃ a : ℝ, tsupport f.toFun ⊆ Set.Ioo a (a + T)) →
      intrinsicEnergy S hS T f.toFun < ⊤ →
      ∃ Γ : Measure (GaussianHilbert S T 1), IsProbabilityMeasure Γ ∧
        Γ.map (NlsGge.Probability.cmPhysicalCoefficients S T 1) = fourierCoordinateLaw S T ∧
        ∃ hG : IsGaussian Γ,
          letI : IsGaussian Γ := hG
          ∃ v : @NlsGge.Probability.CameronMartinSpace (GaussianHilbert S T 1)
              _ _ _ _ Γ hG,
            NlsGge.Probability.cmPhysicalCoefficients S T 1
              (@NlsGge.Probability.cameronMartinInclusion (GaussianHilbert S T 1)
                _ _ _ _ _ _ Γ hG v) = cellFourierCoeff T f.toFun ∧
            @NlsGge.Probability.cameronMartinNormSq (GaussianHilbert S T 1)
              _ _ _ _ Γ hG v =
              (intrinsicEnergy S hS T f.toFun).toReal) ∧
    -- Fixed finite tuple: constants precede all physical lengths and translations.
    (∀ (k : ℕ) (χ : Fin k → ℝ → ℝ) (T : Fin k → ℝ),
      (∀ i, CompactGevrey σ (χ i)) → (∀ i, 0 < T i) →
      (∀ i, ∃ a : ℝ, tsupport (χ i) ⊆ Set.Ioo a (a + T i)) →
      ∀ s s₀ : ℝ, (1 : ℝ) / 2 < s₀ → s₀ < s →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ h : Fin k → ℝ,
        let γ := physicalGaussianLaw p b hp hb sc hsc L hL
        (∃ F : SmoothPeriodic L → ((i : Fin k) → GaussianHilbert S (T i) s),
          Measurable F ∧ IsGaussian (γ.map F) ∧
          (∀ Λ : ((i : Fin k) → GaussianHilbert S (T i) s) →L[ℝ] ℝ,
            (∫ u, Λ (F u) ∂γ) = 0) ∧
          Integrable (fun u => ∑ i : Fin k, ‖F u i‖ ^ 2) γ ∧
          (∀ᵐ u ∂γ, ∀ (i : Fin k) (n : ℤ),
            NlsGge.Probability.cmPhysicalCoefficients S (T i) s (F u i) n =
              cellFourierCoeff (T i) (localizedField (χ i) (h i) u.val.toFun) n)) ∧
        (∫⁻ u : SmoothPeriodic L,
          ∑ i : Fin k, localizedEnergy (w s) (T i) (χ i) (h i) u.val.toFun ∂γ) ≤
            ENNReal.ofReal C ∧
        (∀ R : ℝ, 0 ≤ R →
          (∫⁻ u : SmoothPeriodic L,
            ∑ i : Fin k, localizedTail (w s) (T i) R (χ i) (h i) u.val.toFun ∂γ) ≤
              ENNReal.ofReal (C * (1 + R ^ 2) ^ (-(s - s₀)))) ∧
        -- Conditional covariance and averaged conditional mean bounds use the SAME C.
        (∀ O : TopologicalSpace.Opens ℝ,
          ∃ M : SmoothPeriodic L → SmoothPeriodic L,
            Measurable[observedSigma L O, borel (SmoothPeriodic L)] M ∧
            (∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ ∧
              (fun u => (M u).val.toFun x) =ᵐ[γ]
                γ[fun u : SmoothPeriodic L => u.val.toFun x | observedSigma L O]) ∧
            -- Every finite residual vector is a centered real Gaussian.
            (∀ (n : ℕ) (x : Fin n → ℝ),
              IsGaussian (γ.map (realEvaluations x
                (fun u y => u.val.toFun y - (M u).val.toFun y))) ∧
              ∀ i : Fin n × Bool,
                (∫ u, realEvaluations x
                  (fun u y => u.val.toFun y - (M u).val.toFun y) u i ∂γ) = 0) ∧
            -- Independence of the centered fluctuation and the observations.
            Indep (MeasurableSpace.comap
              (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
              (inferInstance : MeasurableSpace (ℝ → ℂ))) (observedSigma L O) γ ∧
            (∀ᵐ u ∂γ,
              (∑ i : Fin k, localizedEnergy (w s) (T i) (χ i) (h i)
                (fun x => u.val.toFun x - (M u).val.toFun x)) < ⊤) ∧
            Integrable (fun v : SmoothPeriodic L =>
              (∑ i : Fin k, localizedEnergy (w s) (T i) (χ i) (h i)
                (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) γ ∧
            (∀ᵐ u ∂γ,
              γ[fun v : SmoothPeriodic L =>
                (∑ i : Fin k, localizedEnergy (w s) (T i) (χ i) (h i)
                  (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
                    observedSigma L O] u ≤ C) ∧
            (∫⁻ u : SmoothPeriodic L,
              ∑ i : Fin k, localizedEnergy (w s) (T i) (χ i) (h i) (M u).val.toFun ∂γ) ≤
                ENNReal.ofReal C ∧
            (∀ R : ℝ, 0 ≤ R →
              Integrable (fun v : SmoothPeriodic L =>
                (∑ i : Fin k, localizedTail (w s) (T i) R (χ i) (h i)
                  (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) γ ∧
              (∀ᵐ u ∂γ,
                γ[fun v : SmoothPeriodic L =>
                  (∑ i : Fin k, localizedTail (w s) (T i) R (χ i) (h i)
                    (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
                      observedSigma L O] u ≤ C * (1 + R ^ 2) ^ (-(s - s₀))) ∧
              (∫⁻ u : SmoothPeriodic L,
                ∑ i : Fin k, localizedTail (w s) (T i) R (χ i) (h i) (M u).val.toFun ∂γ) ≤
                  ENNReal.ofReal (C * (1 + R ^ 2) ^ (-(s - s₀)))) ∧
            -- Periodic observation sets prevent observing I through another lift.
            (∀ a c : ℝ, a < c →
              (∀ x : ℝ, x + L ∈ (O : Set ℝ) ↔ x ∈ (O : Set ℝ)) →
              Disjoint (Set.Ioo a c) (O : Set ℝ) →
              ∀ᵐ u ∂γ, GevreyHarmonic sc σ (Set.Ioo a c) (M u).val.toFun))) ∧
    -- Q is a genuine local operator on compact Gevrey tests.
    (∀ χ : ℝ → ℝ, CompactGevrey σ χ →
      CompactGevrey σ (precisionTest sc χ) ∧
      tsupport (precisionTest sc χ) ⊆ tsupport χ ∧
      (∀ (r : ℕ) (x : ℝ), Summable (fun j : ℕ =>
        sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + r) χ x)) ∧
      (∀ (r : ℕ) (K : Set ℝ), IsCompact K →
        TendstoUniformlyOn
          (fun N x => ∑ j ∈ Finset.range N,
            sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + r) χ x)
          (iteratedDeriv r (precisionTest sc χ)) atTop K)) ∧
    -- Bounded Fourier commutator; its defining series must actually converge.
    (∀ χ : ℝ → ℝ, CompactGevrey σ χ → ∀ (T : ℝ) (hT : 0 < T),
      (∃ a : ℝ, tsupport χ ⊆ Set.Ioo a (a + T)) → ∀ t : ℝ,
      ∃ A : WeightedCircle (w t) T →L[ℂ] WeightedCircle (w (t - d)) T,
        ∀ (c : WeightedCircle (w t) T) (m : ℤ),
          HasSum (fun n : ℤ =>
            (((S (freq T m) - S (freq T n)) / S (freq T m) : ℝ) : ℂ) *
              ((T⁻¹ : ℝ) : ℂ) * cutoffFourier χ (freq T m - freq T n) * (c : ℤ → ℂ) n)
            ((A c : ℤ → ℂ) m)) ∧
    -- Intrinsic harmonic lift; the fixed C is independent of m.
    (∀ (sys : GevreyCutoffSystem σ) (s : ℝ), (1 : ℝ) / 2 < s →
      ∀ (a c : ℝ), a < c → ∀ (χ ζ : ℝ → ℝ),
      CompactGevrey σ χ → CompactGevrey σ ζ →
      tsupport χ ⊆ Set.Ioo a c → tsupport ζ ⊆ Set.Ioo a c →
      (∃ V ∈ 𝓝ˢ (tsupport χ), ∀ x ∈ V, ζ x = 1) →
      ∀ (T : ℝ), 0 < T → (∃ e : ℝ, Set.Icc a c ⊆ Set.Ioo e (e + T)) →
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ m : LocalWeighted S hS s sys,
          GevreyHarmonic sc σ (Set.Ioo a c) m.val.toFun →
          localizedEnergy (w s) T ζ 0 m.val.toFun < ⊤ ∧
          intrinsicEnergy S hS T (localizedField χ 0 m.val.toFun) < ⊤ ∧
          intrinsicEnergy S hS T (localizedField χ 0 m.val.toFun) ≤
            ENNReal.ofReal (C ^ 2) * localizedEnergy (w s) T ζ 0 m.val.toFun) ∧
        ∃ (N : ℕ) (κ : ℕ → ℝ → ℝ), s / d < (N : ℝ) ∧ κ 0 = χ ∧ κ N = ζ ∧
          (∀ i ≤ N, CompactGevrey σ (κ i) ∧ tsupport (κ i) ⊆ Set.Ioo a c) ∧
          ∀ i < N, ∃ V ∈ 𝓝ˢ (tsupport (κ i)), ∀ x ∈ V, κ (i + 1) x = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro χ hχ T L hT hL _hcell t h
    exact exists_convex_multiplication hp hb hsc (lt_trans (by norm_num) hσ₁) hσp hχ.1 hχ.2 hT hL t h
  · intro f T T' hT hT' hc hsupp hsupp' hfin
    exact supported_energy_circle_independent (lt_trans (by norm_num) hp) hsc
      (SmoothField.contDiff_toFun f) hc hT hT' hsupp hsupp' hfin
  · intro f T hT _hc _hsupp hfin
    exact exists_supported_cameronMartin _ _ hT f.toFun hfin
  · intro k χ T hχ hT _hcell s s₀ hs₀ hs
    have hs' : (1 : ℝ) / 2 < s := hs₀.trans hs
    obtain ⟨C, hC, hbound⟩ := physical_localization_tuple_trace_tail_uniform hp hb hsc
      (lt_trans (by norm_num) hσ₁) hσp k χ T hχ hT hs₀ hs
    refine ⟨C, hC, ?_⟩
    intro L hL hL₁ h
    obtain ⟨htrace, htail⟩ := hbound L hL hL₁ h
    refine ⟨?_, htrace, htail, ?_⟩
    · exact exists_localized_gaussian_tuple p b hp hb sc hsc σ
        (lt_trans (by norm_num) hσ₁) hσp k χ T hχ hT s hs' L hL h
    intro O
    obtain ⟨M, hM, hcond, hgauss, hind, hfinite, hI, hCE, hCEtail⟩ :=
      exists_residual_conditional_bounds p b hp hb sc hsc L hL s hs' O χ
        (fun i => (hχ i).1.1.continuous) (fun i => (hχ i).2) T h
        (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) C hC
        (fun R => C * (1 + R ^ 2) ^ (-(s - s₀)))
        (fun R _ => mul_nonneg hC (Real.rpow_nonneg (by positivity) _)) htrace htail
    refine ⟨M, hM, hcond, hgauss, hind, hfinite, hI, hCE, ?_, ?_, ?_⟩
    · exact (mean_localizedEnergy_le p b hp hb sc hsc σ (lt_trans (by norm_num) hσ₁)
        hσp k χ T hχ hT s hs' L hL h O M (fun x => (hcond x).2)).trans htrace
    · intro R hR
      exact ⟨(hCEtail R hR).1, (hCEtail R hR).2,
        (mean_localizedTail_le p b hp hb sc hsc σ (lt_trans (by norm_num) hσ₁)
          hσp k χ T hχ hT s hs' L hL h R O M (fun x => (hcond x).2)).trans (htail R hR)⟩
    · intro a c _hac hO hIO
      exact physical_conditional_mean_harmonic p b hp hb sc hsc σ hσ₁ hσp L hL O M
        (fun x => (hcond x).2) (Set.Ioo a c) hO hIO
  · intro χ hχ
    exact convex_precision_series_local (le_trans (by norm_num) hσ₁.le)
      (by linarith : 2 * σ < p) hb hsc hχ.1 hχ.2
  · intro χ hχ T hT _hcell t
    exact exists_convex_commutator hp hb hsc (lt_trans (by norm_num) hσ₁) hσp hχ.1 hχ.2 hT t
  · intro sys s hs a c hac χ ζ hχ hζ hχI hζI hpad T hT hcell
    exact intrinsic_harmonic_lift p b hp hb sc hsc σ hσ₁ hσp sys s hs a c hac χ ζ hχ hζ hχI hζI hpad T hT hcell

end NlsGge.Thermodynamic
