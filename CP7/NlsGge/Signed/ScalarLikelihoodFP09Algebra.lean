import NlsGge.Signed.Convexification

/-!
# Summable-series algebra for FP-09

Generic support only. Here `q` denotes charges and `k` their quadratic parts.
Both complete series must be summable before their difference is used. No
claim about a physical field, Fourier cutoff, or Gaussian sample is assumed.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace NlsGge.Signed.Periodic.ScalarLikelihood

/-- Subtracting the quadratic series is valid on the two summability domains. -/
theorem chargeEnergy_sub_of_summable (σ q k : ℕ → ℝ)
    (hq : Summable (fun j => σ j * q j))
    (hk : Summable (fun j => σ j * k j)) :
    Summable (fun j => σ j * (q j - k j)) ∧
      chargeEnergy σ (fun j => q j - k j) = chargeEnergy σ q - chargeEnergy σ k := by
  constructor
  · simpa only [mul_sub] using hq.sub hk
  · unfold chargeEnergy
    simp_rw [mul_sub]
    exact hq.tsum_sub hk

/-- The finite lifted exponent is the scalar remainder plus the two complete
charge compensations. Summability is supplied before any series identity. -/
theorem likelihood_eq_exp_remainder (β q k : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hβ : Summable (fun j => β j * q j))
    (hk : Summable (fun j => physicalCorrection β a₀ a₂ j * k j)) :
    Summable (fun j => physicalCorrection β a₀ a₂ j * (q j - k j)) ∧
      Real.exp (-chargeEnergy β q + chargeEnergy (physicalCorrection β a₀ a₂) k) =
        Real.exp (-chargeEnergy (physicalCorrection β a₀ a₂) (fun j => q j - k j) +
          a₀ * q 0 + a₂ * q 1) := by
  obtain ⟨hσ, hcomp⟩ := chargeEnergy_physicalCorrection β q a₀ a₂ hβ
  obtain ⟨hrem, heq⟩ := chargeEnergy_sub_of_summable (physicalCorrection β a₀ a₂) q k hσ hk
  refine ⟨hrem, ?_⟩
  rw [heq, hcomp]
  congr 1
  ring

/-- Continuity passes the scalar and the two finite compensations to the
likelihood limit. This is independent of all physical convergence obligations. -/
theorem tendsto_exp_compensated {ι : Type*} {l : Filter ι}
    {v q₀ q₂ : ι → ℝ} {V Q₀ Q₂ : ℝ} (a₀ a₂ : ℝ)
    (hv : Tendsto v l (𝓝 V)) (h₀ : Tendsto q₀ l (𝓝 Q₀))
    (h₂ : Tendsto q₂ l (𝓝 Q₂)) :
    Tendsto (fun n => Real.exp (-v n + a₀ * q₀ n + a₂ * q₂ n)) l
      (𝓝 (Real.exp (-V + a₀ * Q₀ + a₂ * Q₂))) :=
  Real.continuous_exp.continuousAt.tendsto.comp
    ((hv.neg.add (h₀.const_mul a₀)).add (h₂.const_mul a₂))

end NlsGge.Signed.Periodic.ScalarLikelihood
