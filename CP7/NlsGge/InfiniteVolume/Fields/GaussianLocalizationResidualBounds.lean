import NlsGge.InfiniteVolume.Fields.GaussianLocalizationResidualPhysical
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportCovariancePhysical

/-!
# ST-07 R3 (static worker): conditional trace/tail bounds for the residual, same `M`

Combines `exists_gaussian_residual` (R2: the actual conditional mean `M`, Gaussian residual,
independence of the fluctuation) with hard-chain's covariance block
(`LogGaussianSupportCovariance*.lean`, read-only snapshots of wt/q2): from the independence and the
UNCONDITIONAL energy/tail bounds `∫⁻ energy(u) ≤ C`, `∫⁻ tail_R(u) ≤ τ(R)` it produces, for the SAME `M`,

* a.s. finiteness of the residual energy, integrability of its real value, and the a.s. bound
  `γ[energy(u - M u) | obs] ≤ C`;
* for every `R ≥ 0`, integrability of the residual tail and `γ[tail_R(u - M u) | obs] ≤ τ(R)` a.s.

`localizedEnergy`/`localizedTail`/`localizedField` are the (literally identical) ST-08 definitions
`NlsGge.Thermodynamic.LogGaussianLocalization.*`; the ST-07 probe's definitions have the same bodies.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic NlsGge.Thermodynamic.LogGaussianLocalization

theorem exists_residual_conditional_bounds
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : (1 : ℝ) / 2 < s) (O : TopologicalSpace.Opens ℝ)
    {k : ℕ} (χ : Fin k → ℝ → ℝ) (hχ : ∀ i, Continuous (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) (T h : Fin k → ℝ) (w : PositiveWeight)
    (C : ℝ) (hC : 0 ≤ C) (τ : ℝ → ℝ) (hτ : ∀ R : ℝ, 0 ≤ R → 0 ≤ τ R)
    (hE : (∫⁻ u : SmoothPeriodic L,
      ∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i) u.val.toFun
        ∂physicalGaussianLaw p b hp hb sc hsc L hL) ≤ ENNReal.ofReal C)
    (hTail : ∀ R : ℝ, 0 ≤ R → (∫⁻ u : SmoothPeriodic L,
      ∑ i : Fin k, localizedTail w (T i) R (χ i) (h i) u.val.toFun
        ∂physicalGaussianLaw p b hp hb sc hsc L hL) ≤ ENNReal.ofReal (τ R)) :
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    ∃ M : SmoothPeriodic L → SmoothPeriodic L,
      Measurable[smoothRestrictionSigma L O, borel (SmoothPeriodic L)] M ∧
      (∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ ∧
        (fun u => (M u).val.toFun x) =ᵐ[γ]
          γ[fun u : SmoothPeriodic L => u.val.toFun x | smoothRestrictionSigma L O]) ∧
      (∀ (n : ℕ) (x : Fin n → ℝ),
        IsGaussian (γ.map (fun u : SmoothPeriodic L =>
          (WithLp.toLp 2 (fun i : Fin n × Bool =>
            if i.2 then (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).re
            else (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).im) :
            EuclideanSpace ℝ (Fin n × Bool)))) ∧
        ∀ i : Fin n × Bool,
          (∫ u, (WithLp.toLp 2 (fun i : Fin n × Bool =>
            if i.2 then (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).re
            else (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).im) :
            EuclideanSpace ℝ (Fin n × Bool)) i ∂γ) = 0) ∧
      Indep (MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ))) (smoothRestrictionSigma L O) γ ∧
      (∀ᵐ u ∂γ, (∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i)
          (fun x => u.val.toFun x - (M u).val.toFun x)) < ⊤) ∧
      Integrable (fun v : SmoothPeriodic L =>
        (∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i)
          (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) γ ∧
      (∀ᵐ u ∂γ, γ[fun v : SmoothPeriodic L =>
        (∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i)
          (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
            smoothRestrictionSigma L O] u ≤ C) ∧
      (∀ R : ℝ, 0 ≤ R →
        Integrable (fun v : SmoothPeriodic L =>
          (∑ i : Fin k, localizedTail w (T i) R (χ i) (h i)
            (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) γ ∧
        (∀ᵐ u ∂γ, γ[fun v : SmoothPeriodic L =>
          (∑ i : Fin k, localizedTail w (T i) R (χ i) (h i)
            (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
              smoothRestrictionSigma L O] u ≤ τ R)) := by
  intro γ
  obtain ⟨M, hM, hcond, hgauss, hind⟩ := exists_gaussian_residual p b hp hb sc hsc L hL s hs O
  obtain ⟨h1, h2, h3⟩ := LogCovariance.physicalGaussian_residual_localizedEnergy_conditional
    p b hp hb sc hsc L hL O M hM hcond hind χ hχ hχc T h w C hC hE
  exact ⟨M, hM, hcond, hgauss, hind, h1, h2, h3, fun R hR =>
    LogCovariance.physicalGaussian_residual_localizedTail_conditional p b hp hb sc hsc L hL O M
      hM hcond hind χ hχ hχc T h w R (τ R) (hτ R hR) (hTail R hR)⟩

end NlsGge.Thermodynamic.GaussianLocalization
