import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalAnalytic
import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergy
import NlsGge.Hierarchy.Positive.FormalResolvent
import NlsGge.Hierarchy.Positive.GradeChange

/-!
# The exact graded-powers bridge for HI-09

Source: proof:HI-09, equation D06-graded-powers. We transport the already
proved zero-based formal resolvent through the proved grade change, retaining
the source spectral phase. Every identity is in formal power series.
-/
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
open NlsGge.Hierarchy.Positive

/-- The actual source g, evaluated on the spatial jets at x. Its formal
variable is ζ⁻¹, and its first coefficient is ū. -/
def evaluatedRiccati (u : ℝ → ℂ) (x : ℝ) : PowerSeries ℂ :=
  PowerSeries.map (MvPolynomial.eval (jets u (cf u) x)) (ricS false (-1))

theorem coeff_evaluatedRiccati (u : ℝ → ℂ) (x : ℝ) (k : ℕ) :
    PowerSeries.coeff k (evaluatedRiccati u x) =
      (-1 : ℂ) ^ k * riccatiCoefficient u k x := by
  simp only [evaluatedRiccati, PowerSeries.coeff_map, coeff_ricS, map_mul,
    MvPolynomial.eval_C, eval_kap_false, riccatiCoefficient]

/-- Exact conversion of the existing resolvent, including both conjugation
and the inverse spectral phase. No analytic Fourier series is involved. -/
theorem evaluatedRiccati_eq_resolvent (u : ℝ → ℂ) (x : ℝ) :
    evaluatedRiccati u x = PowerSeries.C Complex.I *
      PowerSeries.rescale (-Complex.I)
        (PowerSeries.map (starRingEnd ℂ)
          (PowerSeries.map (Pi.evalRingHom (fun _ : ℝ => ℂ) x) (riccatiSeries u))) := by
  apply PowerSeries.ext
  intro k
  rw [coeff_evaluatedRiccati, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
  simp only [PowerSeries.coeff_map, coeff_riccatiSeries, Pi.evalRingHom_apply]
  change (-1 : ℂ) ^ k * riccatiCoefficient u k x =
    Complex.I * ((-Complex.I) ^ k * conj (resolventCoefficient u k x))
  simp only [resolventCoefficient, map_mul, map_neg, map_pow,
    Complex.conj_I, Complex.conj_conj]
  cases k with
  | zero => simp [riccatiCoefficient_zero]
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    have hphase : (-Complex.I) ^ k * (-Complex.I) ^ k = (-1 : ℂ) ^ k := by
      rw [← mul_pow]
      congr 1
      linear_combination Complex.I_sq
    linear_combination (riccatiCoefficient u (k + 1) x) * hphase -
      ((-Complex.I) ^ k * (-Complex.I) ^ k * riccatiCoefficient u (k + 1) x) *
        Complex.I_sq

/-- The source graded-powers identity, at every positive grade, with the
exact phase (-i)^n. The right side contains the actual one-based components. -/
theorem coeff_evaluatedRiccati_pow {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (n m : ℕ) (x : ℝ) :
    PowerSeries.coeff (n + 1) (evaluatedRiccati u x ^ (m + 1)) =
      (-Complex.I) ^ n * gradedComponent n (m + 1) u x := by
  rw [evaluatedRiccati_eq_resolvent, mul_pow, ← map_pow,
    ← map_pow, ← map_pow, ← map_pow, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale]
  simp only [PowerSeries.coeff_map, Pi.evalRingHom_apply]
  rw [coeff_succ_riccatiSeries_pow_eq_iterate hu, gradedComponent,
    gradedVector_eq_gradeChange, gradeChange_succ]
  change Complex.I ^ (m + 1) * ((-Complex.I) ^ (n + 1) *
      conj (((zeroBasedOperator u)^[n]) (zeroBasedSeed u) m x)) = _
  have hphase : Complex.I ^ (m + 1) * (-Complex.I) ^ (n + 1) =
      (-Complex.I) ^ n * Complex.I ^ m := by
    rw [pow_succ, pow_succ]
    linear_combination (-Complex.I ^ m * (-Complex.I) ^ n) * Complex.I_sq
  linear_combination
    conj (((zeroBasedOperator u)^[n]) (zeroBasedSeed u) m x) * hphase

/-- The approved integer extension agrees with every natural component,
including the zero grade and positive grades above the density support. -/
theorem coefficient_nat_eq (n m : ℕ) (u : ℝ → ℂ) (x : ℝ) :
    CP7HI09Probe.coefficient n (m : ℤ) u x = gradedComponent n m u x := by
  unfold CP7HI09Probe.coefficient
  by_cases hm : 1 ≤ (m : ℤ) ∧ (m : ℤ) ≤ (n : ℤ) + 1
  · simp only [ite_eq_left hm, Int.toNat_natCast]
  · rw [ite_eq_right hm]
    by_cases hzero : m = 0
    · subst m
      exact (gradedComponent_grade_zero n u x).symm
    · have hout : n + 1 < m := by omega
      exact (congrFun (gradedVector_eq_zero_of_lt u n m hout) x).symm

/-- Graded-powers comparison including power zero. This is the exact
missing-g⁰ convention used when the temporal identity has grade m=1. -/
theorem coeff_evaluatedRiccati_pow_nat {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (n m : ℕ) (x : ℝ) :
    PowerSeries.coeff (n + 1) (evaluatedRiccati u x ^ m) =
      (-Complex.I) ^ n * CP7HI09Probe.coefficient n (m : ℤ) u x := by
  rw [coefficient_nat_eq]
  cases m with
  | zero => simp [gradedComponent_grade_zero]
  | succ m => exact coeff_evaluatedRiccati_pow hu n m x


end NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
