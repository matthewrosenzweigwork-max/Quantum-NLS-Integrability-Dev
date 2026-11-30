import NlsGge.InfiniteVolume.Fields.LogGaussianSupportSupportedNorms
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportDivergence
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportInclusion
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportTraceTuple
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportCovariancePhysical

/-! ST-08 conditional assembly, with the entire approved ST-07 conclusion as
an explicit hypothesis. Its ten literal helpers are local lets in that type;
no theorem-shaped assumption bundle or unproved production import is used. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace NlsGge.Thermodynamic
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed.Periodic
  LogGaussianLocalization

theorem log_gaussian_support_compact_of_ST07
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (hST07 :
      let CompactGevrey (σ : ℝ) (χ : ℝ → ℝ) : Prop :=
        IsGevrey σ χ ∧ HasCompactSupport χ
      let cutoffFourier (χ : ℝ → ℝ) (r : ℝ) : ℂ :=
        ∫ x : ℝ, (χ x : ℂ) * Complex.exp (-((r * x : ℝ) : ℂ) * Complex.I)
      let localizedField (χ : ℝ → ℝ) (h : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
        fun x => (χ x : ℂ) * f (x + h)
      let localizedEnergy (w : PositiveWeight) (T : ℝ) (χ : ℝ → ℝ)
          (h : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
        cellWeightedNormSq w T (localizedField χ h f)
      let localizedTail (w : PositiveWeight) (T R : ℝ) (χ : ℝ → ℝ)
          (h : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
        ∑' n : ℤ, if R < |freq T n| then
          ENNReal.ofReal (w.toFun (freq T n)) *
            (‖cellFourierCoeff T (localizedField χ h f) n‖₊ : ℝ≥0∞) ^ 2 else 0
      let intrinsicEnergy (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
          (T : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
        2 * cellWeightedNormSq (sobolevWeight S hS 0) T f
      let precisionTest (sc : ℕ → ℝ) (χ : ℝ → ℝ) (x : ℝ) : ℝ :=
        ∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x
      let GevreyHarmonic (sc : ℕ → ℝ) (σ : ℝ) (I : Set ℝ) (f : ℝ → ℂ) : Prop :=
        ∀ χ : ℝ → ℝ, CompactGevrey σ χ → tsupport χ ⊆ I →
          Integrable (fun x => f x * (precisionTest sc χ x : ℂ)) ∧
          (∫ x : ℝ, f x * (precisionTest sc χ x : ℂ)) = 0
      let observedSigma (L : ℝ) (O : TopologicalSpace.Opens ℝ) :
          MeasurableSpace (SmoothPeriodic L) :=
        MeasurableSpace.comap
          (fun u : SmoothPeriodic L => SmoothField.restrict (show O ≤ ⊤ from le_top) u.val)
          (borel (SmoothField O))
      let realEvaluations {L : ℝ} {k : ℕ} (x : Fin k → ℝ)
          (f : SmoothPeriodic L → ℝ → ℂ) (u : SmoothPeriodic L) :
          EuclideanSpace ℝ (Fin k × Bool) :=
        WithLp.toLp 2 (fun i => if i.2 then (f u (x i.1)).re else (f u (x i.1)).im)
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
            ∀ i < N, ∃ V ∈ 𝓝ˢ (tsupport (κ i)), ∀ x ∈ V, κ (i + 1) x = 1)
    ) :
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
  dsimp only at hST07 ⊢
  refine ⟨physicalGaussian_logSupport_iff p b hp hb sc hsc, ?_, ?_, ?_, ?_⟩
  · intro T hT q₀ q _ hq
    exact logWeightedCircle_compact_inclusion _ _ hT hq
  · intro χ hχ hc T L hT hL _ q h
    exact exists_log_multiplication hp hb hsc (lt_trans (by norm_num) hσ₁) hσp hχ hc hT hL q h
  · exact log_supported_norm_equiv hp hb hsc hσ₁ hσp
  · intro k χ T hχ hT hcell q₀ q hq₀ hq
    obtain ⟨C, hC, htrace⟩ := physicalGaussian_uniform_logTrace_tuple hp hb hsc
      (lt_trans (by norm_num) hσ₁) hσp k χ T hχ hT hq₀ hq.le
    obtain ⟨_, _, hST07tuple⟩ := hST07.2.2.2.1 k χ T hχ hT hcell
      1 (3 / 4) (by norm_num) (by norm_num)
    refine ⟨C, hC, fun L hL hL1 h => ?_⟩
    obtain ⟨henergy, htail⟩ := htrace L hL hL1 h
    refine ⟨henergy, htail, fun O => ?_⟩
    obtain ⟨M, hM, hcond, _, hind, _⟩ := (hST07tuple L hL hL1 h).2.2.2 O
    exact LogCovariance.physicalGaussian_conditional_block p b hp hb sc hsc L hL O
      χ (fun i => (hχ i).1.1.continuous) (fun i => (hχ i).2) T h _ C hC
      (fun R => C * logWeightL R ^ (-(q - q₀)))
      (fun R _ => mul_nonneg hC (Real.rpow_nonneg (logWeightL_pos R).le _))
      henergy htail ⟨M, hM, hcond, hind⟩

end NlsGge.Thermodynamic
