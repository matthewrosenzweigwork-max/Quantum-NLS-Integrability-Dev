import NlsGge.InfiniteVolume.Nls.Difference.EnergyWindow
import NlsGge.InfiniteVolume.Nls.Difference.FixedTimeBound

/-!
# NS-19: the localized difference inequality


order-`3/2` Gevrey cutoff of IN-GEVREY-CUTOFF for `[-1,1] ⋐ (-2,2)`, exactly as in the proof of
NS-16; its Gevrey constant gives `Cχ = A = C₀`.  Part A (`EnergyWindow`): Tonelli for `E_R`.
Part C (`TimeDerivative`, `Spatial`): `y_R ∈ C¹`, flux identity.  Part D (`NormBounds`, `Terms`,
`FixedTime`, `FixedTimeBound`): the inequality at every time with `E_R(t) < ∞`.
-/

noncomputable section
open scoped ContDiff ENNReal NNReal Topology
open MeasureTheory Filter NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls
-- The one cutoff and constant are selected before both paths and all radii.
theorem localized_difference_differential_inequality
    (p a : ℝ) (hp : 4 ≤ p) (ha : 0 ≤ a) (m : ℕ) (hm : p - 2 < (m : ℝ) + 1) :
    ∃ (χ : ℝ → ℝ) (C Cχ A : ℝ),
      0 < C ∧ 0 ≤ Cχ ∧ 0 ≤ A ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      Function.support χ ⊆ Set.Icc (-2) 2 ∧
      (∀ x ∈ Set.Icc (-1) 1, χ x = 1) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ k x, |iteratedDeriv k χ x| ≤ Cχ * A ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ)) ∧
      ∀ u v : SmoothNlsPath, IsSolution u → IsSolution v →
        LocalEnergyIntegrable (fun z => PositiveEnergy.energy p a 1 (evaluate z.1 u) z.2) →
        LocalEnergyIntegrable (fun z => PositiveEnergy.energy p a 1 (evaluate z.1 v) z.2) →
        let E := fun R t : ℝ => ∫⁻ x in Set.Icc (-2 * R ^ 2) (2 * R ^ 2),
          (PositiveEnergy.energy p a 1 (evaluate t u) x +
            PositiveEnergy.energy p a 1 (evaluate t v) x)
        let y := fun R t : ℝ => ∫ x : ℝ,
          ‖((Real.exp (-Real.sqrt (1 + (x / R) ^ 2) / 2) * χ (x / R ^ 2) : ℝ) : ℂ) *
            (u.toFun (t, x) - v.toFun (t, x))‖ ^ 2
        ∀ R : ℝ, 2 ≤ R →
          ContDiff ℝ 1 (y R) ∧ AEMeasurable (E R) volume ∧
          (∀ T : ℝ, 0 < T → (∫⁻ t in Set.Icc (-T) T, E R t) < ⊤) ∧
          ∀ᵐ t : ℝ, E R t < ⊤ ∧
            |deriv (y R) t| ≤
              C / R * y R t * (1 + (E R t).toReal ^ (p / (2 * (p - 2))) +
                (max 0 (Real.log (1 / y R t))) ^ (p / 2)) +
              C * (E R t).toReal ^ (1 / ((m : ℝ) + 1)) * y R t +
              C * R ^ (-2 : ℤ) * Real.exp (-R) * (E R t).toReal := by
  obtain ⟨χ, hχ, hcs, hts, hχ01, hχ1, C0, hC01, hG⟩ :=
    ((NlsGge.InfiniteVolume.Analysis.compact_gevrey_cutoffs.2 (3 / 2) (by norm_num)).1
      (Set.Icc (-1) 1) (Set.Ioo (-2) 2) (Metric.isBounded_Icc _ _)
      (by rw [closure_Icc, interior_Ioo]
          exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have hsupp : Function.support χ ⊆ Set.Icc (-2) 2 := fun x hx => by
    have h2 := hts (subset_closure hx)
    rw [interior_Ioo] at h2
    exact ⟨h2.1.le, h2.2.le⟩
  have hχs : ∀ x, x ∉ Set.Icc (-2 : ℝ) 2 → χ x = 0 := fun x hx => by
    by_contra h; exact hx (hsupp h)
  obtain ⟨C, hC, hbound⟩ := Difference.fixed_time_bound p a hp ha m hχ hχs hχ1 hχ01 hC01 hG
  refine ⟨χ, C, C0, C0, hC, by linarith, by linarith, hχ, hcs, hsupp, hχ1, hχ01, ?_, ?_⟩
  · intro k x
    calc |iteratedDeriv k χ x| ≤ C0 ^ (k + 1) * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := hG k x
      _ = C0 * C0 ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by ring
  · intro u v hu hv hEu hEv E y R hR
    have hR0 : 0 < R := by linarith
    have hD := localEnergyIntegrable_add hEu hEv
    refine ⟨?_, aemeasurable_window hD.1 _ _, fun T _ => lintegral_window_lt_top hD _ _ T, ?_⟩
    · have hη : Continuous (fun x : ℝ => cutoffEnvelope R x * scaledCutoff χ R x) :=
        ((cutoffEnvelope_contDiff R).mul (scaledCutoff_contDiff hχ R)).continuous
      have hv : ∀ x, x ∉ Set.Icc (-(2 * R ^ 2)) (2 * R ^ 2) →
          cutoffEnvelope R x * scaledCutoff χ R x = 0 := fun x hx => by
        rw [Difference.scaledCutoff_vanish hχs hR0 x hx, mul_zero]
      exact (Difference.weighted_sq_integral_C1
        (Difference.smooth_one (u.contDiff.sub v.contDiff)) hη hv).1
    · filter_upwards [ae_window_lt_top hD (-2 * R ^ 2) (2 * R ^ 2)] with t ht
      exact ⟨ht, hbound u v hu hv R hR t ht⟩
end NlsGge.InfiniteVolume.Nls
