import Mathlib

/-!
# FP-16 helper, step (E3): lattice measures and their convolution

Helper file for `covariance_convolution_bound`. Generic measure theory only (no DEF-GAUSSIAN objects).

* `latticeMeasure h w = ∑_k w_k δ_{k h}`, a measure on `ℝ` with ENNReal weights on the lattice `ℕ·h`.
* `latticeMeasure_apply`: its value on a measurable set is `∑' k, w_k 1_B(k h)`.
* `lintegral_latticeMeasure`: `∫⁻ f d(latticeMeasure h w) = ∑' k, w_k f(k h)`.
* `tsum_tsum_antidiagonal`: Cauchy reindexing `∑_j ∑_k c_j d_k f(j+k) = ∑_n (∑_{j+k=n} c_j d_k) f(n)` in `ℝ≥0∞`.
* `conv_latticeMeasure_apply`: the convolution of two lattice measures evaluated on a measurable set.
* `conv_le_of_coeff_le`: if `∑_{j+k=n} w_j w_k ≤ K w_n` for all `n`, then `μ_w ∗ μ_w ≤ K • μ_w`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace NlsGge.Signed.CovarianceAux

/-- The lattice measure `∑_k w_k δ_{k h}` on `ℝ`. -/
def latticeMeasure (h : ℝ) (w : ℕ → ℝ≥0∞) : Measure ℝ :=
  Measure.sum fun k : ℕ => w k • Measure.dirac ((k : ℝ) * h)

instance latticeMeasure_sFinite (h : ℝ) (w : ℕ → ℝ≥0∞) : SFinite (latticeMeasure h w) := by
  unfold latticeMeasure
  infer_instance

theorem latticeMeasure_apply (h : ℝ) (w : ℕ → ℝ≥0∞) {B : Set ℝ} (hB : MeasurableSet B) :
    latticeMeasure h w B = ∑' k : ℕ, w k * B.indicator 1 ((k : ℝ) * h) := by
  unfold latticeMeasure
  rw [Measure.sum_apply _ hB]
  refine tsum_congr fun k => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul]

theorem lintegral_latticeMeasure (h : ℝ) (w : ℕ → ℝ≥0∞) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(latticeMeasure h w) = ∑' k : ℕ, w k * f ((k : ℝ) * h) := by
  unfold latticeMeasure
  rw [lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Cauchy reindexing over antidiagonals in `ℝ≥0∞` (no summability needed). -/
theorem tsum_tsum_antidiagonal (c d : ℕ → ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    ∑' j : ℕ, ∑' k : ℕ, c j * (d k * f (j + k)) =
      ∑' n : ℕ, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c p.1 * d p.2) * f n := by
  set F : ℕ × ℕ → ℝ≥0∞ := fun p => c p.1 * (d p.2 * f (p.1 + p.2)) with hF
  have h1 : ∑' j : ℕ, ∑' k : ℕ, c j * (d k * f (j + k)) = ∑' p : ℕ × ℕ, F p :=
    (ENNReal.tsum_prod' (f := F)).symm
  have h2 : ∑' p : ℕ × ℕ, F p =
      ∑' x : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n),
        F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x) :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq F).symm
  rw [h1, h2, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  show ∑' b : Finset.HasAntidiagonal.antidiagonal n, F b.1 = _
  rw [Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n) F, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  simp only [hF]
  rw [hn, mul_assoc]

/-- Convolution of two lattice measures on a measurable set: the coefficient formula. -/
theorem conv_latticeMeasure_apply (h : ℝ) (w v : ℕ → ℝ≥0∞) {B : Set ℝ} (hB : MeasurableSet B) :
    (latticeMeasure h w ∗ latticeMeasure h v) B =
      ∑' n : ℕ, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, w p.1 * v p.2) * B.indicator 1 ((n : ℝ) * h) := by
  have hadd : Measurable (fun x : ℝ × ℝ => x.1 + x.2) := measurable_fst.add measurable_snd
  have hS : MeasurableSet ((fun x : ℝ × ℝ => x.1 + x.2) ⁻¹' B) := hadd hB
  rw [Measure.conv, Measure.map_apply hadd hB, Measure.prod_apply hS, lintegral_latticeMeasure,
    ← tsum_tsum_antidiagonal w v (fun n : ℕ => B.indicator 1 ((n : ℝ) * h))]
  refine tsum_congr fun j => ?_
  have hSj : MeasurableSet (Prod.mk ((j : ℝ) * h) ⁻¹' ((fun x : ℝ × ℝ => x.1 + x.2) ⁻¹' B)) :=
    hS.preimage measurable_prodMk_left
  rw [latticeMeasure_apply h v hSj, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  have e : ((j + k : ℕ) : ℝ) * h = (j : ℝ) * h + (k : ℝ) * h := by push_cast; ring
  rw [e]
  rfl

/-- Coefficient bound implies the measure-level convolution bound for lattice measures. -/
theorem conv_le_of_coeff_le (h : ℝ) (w : ℕ → ℝ≥0∞) (K : ℝ≥0∞)
    (hK : ∀ n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, w p.1 * w p.2 ≤ K * w n) :
    latticeMeasure h w ∗ latticeMeasure h w ≤ K • latticeMeasure h w := by
  refine Measure.le_iff.2 fun B hB => ?_
  rw [conv_latticeMeasure_apply h w w hB, Measure.smul_apply, latticeMeasure_apply h w hB,
    smul_eq_mul, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  calc (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, w p.1 * w p.2) * B.indicator 1 ((n : ℝ) * h)
      ≤ (K * w n) * B.indicator 1 ((n : ℝ) * h) := mul_le_mul_of_nonneg_right (hK n) zero_le
    _ = K * (w n * B.indicator 1 ((n : ℝ) * h)) := by ring

end NlsGge.Signed.CovarianceAux

end
