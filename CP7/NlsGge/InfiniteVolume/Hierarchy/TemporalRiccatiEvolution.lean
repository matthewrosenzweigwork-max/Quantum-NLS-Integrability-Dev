import NlsGge.InfiniteVolume.Hierarchy.TemporalPolynomialEvolution
import NlsGge.InfiniteVolume.Hierarchy.TemporalRiccati
import NlsGge.InfiniteVolume.Hierarchy.TemporalGradedPowers

/-!
# The actual coefficientwise time derivative of the Riccati solution

The temporal derivation comes from the normalized concrete generator. The
linearized Riccati equation is proved formally, and each coefficient derivative
is realized on a smooth joint solution. Identifying this derivative with the
polynomial temporal matrix still requires the source tail/zero-curvature step.
-/
set_option autoImplicit false
noncomputable section

namespace NlsGge.InfiniteVolume.Hierarchy.TemporalSupport

def seriesTimeDer (j : ℕ) (f : PowerSeries JetPoly) : PowerSeries JetPoly :=
  PowerSeries.mk (fun n => timeJetDer j (PowerSeries.coeff n f))

@[simp] theorem coeff_seriesTimeDer (j n : ℕ) (f : PowerSeries JetPoly) :
    PowerSeries.coeff n (seriesTimeDer j f) = timeJetDer j (PowerSeries.coeff n f) :=
  PowerSeries.coeff_mk _ _

theorem seriesTimeDer_add (j : ℕ) (f g : PowerSeries JetPoly) :
    seriesTimeDer j (f + g) = seriesTimeDer j f + seriesTimeDer j g := by
  ext n
  simp

theorem seriesTimeDer_sub (j : ℕ) (f g : PowerSeries JetPoly) :
    seriesTimeDer j (f - g) = seriesTimeDer j f - seriesTimeDer j g := by
  ext n
  simp

theorem seriesTimeDer_mul (j : ℕ) (f g : PowerSeries JetPoly) :
    seriesTimeDer j (f * g) = seriesTimeDer j f * g + f * seriesTimeDer j g := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_seriesTimeDer, PowerSeries.coeff_mul, map_sum,
    Derivation.leibniz, smul_eq_mul, map_add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => by ring)

theorem seriesTimeDer_C (j : ℕ) (a : JetPoly) :
    seriesTimeDer j (PowerSeries.C a) = PowerSeries.C (timeJetDer j a) := by
  ext n
  simp only [coeff_seriesTimeDer, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem seriesTimeDer_X (j : ℕ) :
    seriesTimeDer j (PowerSeries.X : PowerSeries JetPoly) = 0 := by
  ext n
  simp only [coeff_seriesTimeDer, PowerSeries.coeff_X, map_zero]
  split_ifs <;> simp

theorem seriesTimeDer_sD (j : ℕ) (f : PowerSeries JetPoly) :
    seriesTimeDer j (sD f) = sD (seriesTimeDer j f) := by
  ext n
  simp only [coeff_seriesTimeDer, coeff_sD, timeJetDer_jetDer]

/-- The concrete formal temporal derivative solves the exact differentiated
spatial Riccati equation. All products and derivatives are coefficientwise. -/
theorem temporal_linearized_riccati (j : ℕ) :
    seriesTimeDer j (ricS false (-1)) = PowerSeries.X *
      (PowerSeries.C (evolutionPoly j true) -
        sD (seriesTimeDer j (ricS false (-1))) -
        PowerSeries.C (evolutionPoly j false) * ricS false (-1) ^ 2 -
        2 * PowerSeries.C (MvPolynomial.X (0, false)) * ricS false (-1) *
          seriesTimeDer j (ricS false (-1))) := by
  have h := congrArg (seriesTimeDer j) spatial_riccati_identity
  simp only [pow_two, seriesTimeDer_mul, seriesTimeDer_sub, seriesTimeDer_C,
    seriesTimeDer_X, seriesTimeDer_sD, timeJetDer_X,
    Function.iterate_zero_apply, zero_mul, zero_add] at h
  linear_combination h

/-- The formal time derivative has no spurious constant term. -/
theorem coeff_zero_seriesTimeDer_riccati (j : ℕ) :
    PowerSeries.coeff 0 (seriesTimeDer j (ricS false (-1))) = 0 := by
  rw [coeff_seriesTimeDer, coeff_zero_ricS, map_zero]

/-- Each coefficient of the concrete formal time derivative is the actual
derivative on a coordinate-update curve of the joint hierarchy solution. -/
theorem hasDerivAt_update_evaluatedRiccati_coeff {S : Finset ℕ}
    {u : (S → ℝ) → ℝ → ℂ} (hu : CP7HI09Probe.IsJointSolution S u)
    (j : S) (n : ℕ) (t : S → ℝ) (x : ℝ) :
    HasDerivAt (fun s => PowerSeries.coeff n
      (evaluatedRiccati (u (Function.update t j s)) x))
        (MvPolynomial.eval (jets (u t) (cf (u t)) x)
          (PowerSeries.coeff n (seriesTimeDer j.val (ricS false (-1))))) (t j) := by
  simpa only [evaluatedRiccati, PowerSeries.coeff_map, coeff_seriesTimeDer] using
    hasDerivAt_update_eval_jetPoly hu j (PowerSeries.coeff n (ricS false (-1))) t x

/-- The same realization holds for every positive or zero power and coefficient;
no differentiation of an analytic or convergent series is involved. -/
theorem hasDerivAt_update_evaluatedRiccati_pow_coeff {S : Finset ℕ}
    {u : (S → ℝ) → ℝ → ℂ} (hu : CP7HI09Probe.IsJointSolution S u)
    (j : S) (n m : ℕ) (t : S → ℝ) (x : ℝ) :
    HasDerivAt (fun s => PowerSeries.coeff n
      (evaluatedRiccati (u (Function.update t j s)) x ^ m))
        (MvPolynomial.eval (jets (u t) (cf (u t)) x)
          (PowerSeries.coeff n (seriesTimeDer j.val (ricS false (-1) ^ m)))) (t j) := by
  simpa only [evaluatedRiccati, ← map_pow, PowerSeries.coeff_map, coeff_seriesTimeDer] using
    hasDerivAt_update_eval_jetPoly hu j (PowerSeries.coeff n (ricS false (-1) ^ m)) t x

end NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
