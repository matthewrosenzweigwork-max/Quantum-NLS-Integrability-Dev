import NlsGge.Signed.CovarianceConvolutionCoeff
import NlsGge.Signed.CovarianceConvolutionPower
import NlsGge.Signed.GaussianWordDefinitions
import NlsGge.Signed.GaussianWordMomentFiniteness

/-!
# FP-16 bridge, steps (G4)-(G6): production definitions to the lattice layer

Helper against the guarded DGWS preview (`GaussianWordDefinitions`) and the hierarchy finiteness
file. Not the production FP-16 file.

* `latticeWeight S L k = κ_k/(L S(k h))`, `h = 2π/L`, `κ_0 = 1`, `κ_k = 2` for `k ≥ 1`.
* `halfLineCovarianceMeasure_eq_lattice` (G4a): `b_L` is the lattice measure of these weights.
* `tsum_int_split`: `∑_{n:ℤ} f n = ∑_{n:ℕ} f n + ∑_{n:ℕ} f(-(n+1))` in `ℝ≥0∞`.
* `absoluteCovarianceMeasure_le_halfLine` (G4b): `b_{L,N} ≤ b_L` for even positive `S`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace NlsGge.Signed.Periodic

open NlsGge.Signed.CovarianceAux

/-- Real lattice weight: `κ_k/(L S(k h))`, `h = 2π/L`, `κ_0 = 1`, `κ_k = 2` for `k ≥ 1`. -/
def latticeWeight (S : ℝ → ℝ) (L : ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then 1 else 2) / (L * S ((k : ℝ) * (2 * Real.pi / L)))

/-- (G4a) The half-line covariance measure is the lattice measure with weights `ofReal(latticeWeight)`. -/
theorem halfLineCovarianceMeasure_eq_lattice (S : ℝ → ℝ) (L : ℝ) :
    halfLineCovarianceMeasure S L =
      latticeMeasure (2 * Real.pi / L) (fun k => ENNReal.ofReal (latticeWeight S L k)) := by
  refine Measure.ext fun B hB => ?_
  rw [latticeMeasure_apply _ _ hB, halfLineCovarianceMeasure, Measure.add_apply,
    Measure.smul_apply, Measure.sum_apply _ hB]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [smul_eq_mul, Measure.dirac_apply' _ hB]
    simp [latticeWeight]
  · refine tsum_congr fun m => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul]
    have hξ : physicalFrequency L ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℝ) * (2 * Real.pi / L) := by
      simp only [physicalFrequency]; push_cast; ring
    have hw : latticeWeight S L (m + 1) = 2 / (L * S (((m + 1 : ℕ) : ℝ) * (2 * Real.pi / L))) := by
      simp [latticeWeight]
    rw [hξ, hw]

/-- Integer sums split into the nonnegative and negative halves (`ENNReal`). -/
theorem tsum_int_split (f : ℤ → ℝ≥0∞) :
    ∑' n : ℤ, f n = ∑' n : ℕ, f (n : ℤ) + ∑' n : ℕ, f (Int.negSucc n) := by
  have h := Equiv.tsum_eq (Equiv.intEquivNatSumNat.symm) f
  rw [← h, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  rfl

/-- (G4b) `b_{L,N} ≤ b_L` atomwise, for even positive `S` (the zero atom occurs once in both). -/
theorem absoluteCovarianceMeasure_le_halfLine (S : ℝ → ℝ) (L : ℝ) (N : ℕ) (hL : 0 < L)
    (hSpos : ∀ r : ℝ, 0 < S r) (hS_even : ∀ x : ℝ, S (-x) = S x) :
    absoluteCovarianceMeasure S L N ≤ halfLineCovarianceMeasure S L := by
  refine Measure.le_iff.2 fun B hB => ?_
  set h := 2 * Real.pi / L with hh
  -- the lattice profile
  let ψ : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (1 / (L * S ((k : ℝ) * h))) *
    B.indicator 1 ((k : ℝ) * h)
  let g : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / (L * S (physicalFrequency L n))) *
    B.indicator 1 (|physicalFrequency L n|)
  have hg : ∀ n : ℤ, g n = ψ n.natAbs := by
    intro n
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · have hx : physicalFrequency L ((m : ℕ) : ℤ) = (m : ℝ) * h := by
        simp only [physicalFrequency, Int.cast_natCast]; rw [hh]; ring
      have hn : (((m : ℕ) : ℤ).natAbs : ℝ) = (m : ℝ) := by simp
      simp only [g, ψ]
      rw [hx, hn, abs_of_nonneg (by positivity)]
    · have hx : physicalFrequency L (-(m : ℤ)) = -((m : ℝ) * h) := by
        simp only [physicalFrequency, Int.cast_neg, Int.cast_natCast]; rw [hh]; ring
      have hn : ((-(m : ℤ)).natAbs : ℝ) = (m : ℝ) := by simp
      simp only [g, ψ]
      rw [hx, hS_even, hn, abs_neg, abs_of_nonneg (by positivity)]
  -- the absolute covariance measure as a finite sum over symmetric modes
  have hLHS : absoluteCovarianceMeasure S L N B = ∑ n ∈ NlsGge.Pilot.symmetricModes N, g n := by
    rw [absoluteCovarianceMeasure, Measure.map_apply measurable_abs hB, covarianceMeasure,
      Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurable_abs hB), smul_eq_mul]
    rfl
  -- the lattice side
  have hRHS : halfLineCovarianceMeasure S L B = ∑' n : ℤ, g n := by
    rw [halfLineCovarianceMeasure_eq_lattice, latticeMeasure_apply _ _ hB, tsum_int_split]
    have hA : ∑' n : ℕ, g (n : ℤ) = ∑' n : ℕ, ψ n := tsum_congr fun n => hg _
    have hC : ∑' n : ℕ, g (Int.negSucc n) = ∑' n : ℕ, ψ (n + 1) :=
      tsum_congr fun n => by rw [hg]; rfl
    have hzero : ENNReal.ofReal (latticeWeight S L 0) * B.indicator 1 (((0 : ℕ) : ℝ) * h) = ψ 0 := by
      simp [latticeWeight, ψ]
    have hterm : ∀ n : ℕ, ENNReal.ofReal (latticeWeight S L (n + 1)) *
        B.indicator 1 (((n + 1 : ℕ) : ℝ) * h) = ψ (n + 1) + ψ (n + 1) := by
      intro n
      have hx : 0 < L * S (((n + 1 : ℕ) : ℝ) * h) := mul_pos hL (hSpos _)
      have hw2 : latticeWeight S L (n + 1) =
          1 / (L * S (((n + 1 : ℕ) : ℝ) * h)) + 1 / (L * S (((n + 1 : ℕ) : ℝ) * h)) := by
        rw [latticeWeight, if_neg (Nat.add_one_ne_zero n), ← hh]
        ring
      rw [hw2, ENNReal.ofReal_add (one_div_pos.2 hx).le (one_div_pos.2 hx).le, add_mul]
    rw [hA, hC, tsum_eq_zero_add' ENNReal.summable (f := ψ),
      tsum_eq_zero_add' ENNReal.summable
        (f := fun k : ℕ => ENNReal.ofReal (latticeWeight S L k) * B.indicator 1 ((k : ℝ) * h)),
      hzero, add_assoc, ← ENNReal.tsum_add]
    congr 1
    exact tsum_congr hterm
  rw [hLHS, hRHS]
  exact ENNReal.sum_le_tsum _

end NlsGge.Signed.Periodic

end
