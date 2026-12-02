import LiebLiniger.FixedPeriod.Quantum.HusimiMixedMonomialMoments
import LiebLiniger.FixedPeriod.Quantum.HusimiFixedNMonomialIntegral

/-! Exact equality between the actual Husimi mixed-moment coefficient and the
source scaled anti-normal occupation coefficient. The epsilon power, both
factorial ratios and the unavailable transition are retained. SOURCE ONLY. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- The coefficient of p annihilations after q creations on a normalized mode
occupation: the source scaling and the two successive factorial ratios. -/
def coherentAntiNormalMatrixCoefficient (ε : ℝ) (m n p q : ℕ) : ℂ :=
  if m + p = n + q then
    (((Real.sqrt ε) ^ (p + q) *
      Real.sqrt (((n + q).factorial : ℝ) / (n.factorial : ℝ)) *
      Real.sqrt (((m + p).factorial : ℝ) / (m.factorial : ℝ)) : ℝ) : ℂ)
  else 0

/-- The analytic coefficient from actual planar integration is exactly the
source anti-normal coefficient; no operator or moment identity is assumed. -/
theorem coherentMixedMomentValue_eq_antiNormal (ε : ℝ) (hε : 0 < ε)
    (m n p q : ℕ) :
    coherentMixedMomentValue ε m n p q =
      coherentAntiNormalMatrixCoefficient ε m n p q := by
  by_cases hshift : m + p = n + q
  · simp only [coherentMixedMomentValue, coherentAntiNormalMatrixCoefficient,
      hshift, ite_true]
    apply congrArg Complex.ofReal
    have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hs2 : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε.le
    have hsqrtpow (t : ℕ) : Real.sqrt (ε ^ t) = (Real.sqrt ε) ^ t := by
      rw [← hs2, ← pow_mul, show 2 * t = t * 2 by omega, pow_mul,
        Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg ε) t)]
      simp only [Real.sqrt_sq (Real.sqrt_nonneg ε)]
    have hden : Real.sqrt ((ε ^ m * (m.factorial : ℝ)) *
        (ε ^ n * (n.factorial : ℝ))) =
        (Real.sqrt ε) ^ (m + n) *
          (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ)) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ ε ^ m * (m.factorial : ℝ)),
        Real.sqrt_mul (pow_nonneg hε.le m), Real.sqrt_mul (pow_nonneg hε.le n),
        hsqrtpow m, hsqrtpow n, pow_add]
      ring
    have hnum : ε ^ (m + p) =
        (Real.sqrt ε) ^ (m + n) * (Real.sqrt ε) ^ (p + q) := by
      calc
        ε ^ (m + p) = ((Real.sqrt ε) ^ 2) ^ (m + p) := by rw [hs2]
        _ = (Real.sqrt ε) ^ (2 * (m + p)) := by rw [pow_mul]
        _ = (Real.sqrt ε) ^ ((m + n) + (p + q)) := by
          congr 1
          omega
        _ = _ := by rw [pow_add]
    have hm : Real.sqrt (m.factorial : ℝ) ≠ 0 := by positivity
    have hn : Real.sqrt (n.factorial : ℝ) ≠ 0 := by positivity
    have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
    have he : ε ≠ 0 := hε.ne'
    have hsn : (Real.sqrt ε) ^ (m + n) ≠ 0 := pow_ne_zero _ hs.ne'
    have hraw : ((Real.pi * ε)⁻¹ /
        Real.sqrt ((ε ^ m * (m.factorial : ℝ)) * (ε ^ n * (n.factorial : ℝ)))) *
          (Real.pi * ε ^ (m + p + 1) * ((m + p).factorial : ℝ)) =
        (Real.sqrt ε) ^ (p + q) * ((m + p).factorial : ℝ) /
          (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ)) := by
      rw [hden, pow_succ, hnum]
      field_simp [hm, hn, hp, he, hsn]
      <;> ring
    rw [← hshift, hraw, Real.sqrt_div (Nat.cast_nonneg _),
      Real.sqrt_div (Nat.cast_nonneg _)]
    calc
      _ = (Real.sqrt ε) ^ (p + q) *
          (Real.sqrt ((m + p).factorial : ℝ) * Real.sqrt ((m + p).factorial : ℝ)) /
            (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ)) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ = _ := by ring
  · simp only [coherentMixedMomentValue, coherentAntiNormalMatrixCoefficient,
      hshift, ite_false]

/-- Direct consumer on the SAME original-state Husimi law. This is an actual
integral-to-matrix-coefficient identity; the separate physical word-action
binding is not renamed or assumed by this theorem. -/
theorem fixedNStateHusimiMeasure_antiNormalMatrixMoment
    {X : Type} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.SigmaFinite μ] [MeasureTheory.IsFiniteMeasure μ] {d : ℕ}
    (e : Fin d → MeasureTheory.Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N)
    (p q : Fin d → ℕ) :
    (∫ z : Fin d → ℂ, husimiCoordinateMonomial p q z
      ∂fixedNStateHusimiMeasure μ e he ε N ψ) =
      ∑ i : FixedNModeOccupationIndex N d, ∑ j : FixedNModeOccupationIndex N d,
        fixedNReducedMatrix μ e he N ψ i j *
          ∏ k, coherentAntiNormalMatrixCoefficient ε (fixedNModeOccupation j k)
            (fixedNModeOccupation i k) (p k) (q k) := by
  rw [(fixedNStateHusimiMeasure_monomial_moment μ e he ε hε N ψ p q).2]
  simp_rw [coherentMixedMomentValue_eq_antiNormal ε hε]

end LiebLiniger.FixedPeriod.Quantum
