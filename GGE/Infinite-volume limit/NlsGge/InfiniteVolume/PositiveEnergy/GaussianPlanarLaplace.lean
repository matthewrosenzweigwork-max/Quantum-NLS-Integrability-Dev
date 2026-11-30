import NlsGge.Measure.FiniteGaussian
import Mathlib

/-!
# Generic finite-dimensional ingredients for MO-17

These lemmas concern the existing proper-complex planar laws only. They do not
assert the pending source-facing Hilbert/physical-field trace divergence theorem.
They are placed below the eventual source-facing module, so law identification
and spectral helpers can be imported there without an import cycle.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- The Laplace observable is integrable before its integral is evaluated. -/
theorem integrable_complexGaussian_laplace (a t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun z : ℂ => Real.exp (-t * ‖z‖ ^ 2)) (NlsGge.Measure.complexGaussian a) := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))

/-- Planar integration gives exponent one for a proper-complex coordinate. -/
theorem integral_complexGaussian_laplace (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ z : ℂ, Real.exp (-t * ‖z‖ ^ 2) ∂NlsGge.Measure.complexGaussian a) =
      (1 + t / a)⁻¹ := by
  have _hi := integrable_complexGaussian_laplace a t ht
  have _hk := NlsGge.Measure.integrable_complexGaussianKernel (a + t) (by positivity)
  rw [NlsGge.Measure.complexGaussian_density a ha,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun z : ℂ =>
      (ENNReal.ofReal ((a / Real.pi) * Real.exp (-a * ‖z‖ ^ 2))).toReal •
        Real.exp (-t * ‖z‖ ^ 2)) =
      (fun z : ℂ => (a / Real.pi) * Real.exp (-(a + t) * ‖z‖ ^ 2)) := by
    funext z
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [he, integral_const_mul, NlsGge.Measure.integral_complexGaussianKernel (a + t) (by positivity)]
  field_simp

/-- Product integration of the planar factors, with complex determinant exponent one. -/
theorem integral_finiteComplexGaussian_laplace {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) (t : ℝ) (ht : 0 ≤ t) :
    (∫ z : ι → ℂ, Real.exp (-t * ∑ i, ‖z i‖ ^ 2) ∂NlsGge.Measure.finiteComplexGaussian a) =
      (∏ i, (1 + t / a i))⁻¹ := by
  have _hi := Integrable.fintype_prod (fun i => integrable_complexGaussian_laplace (a i) t ht)
  have he : (fun z : ι → ℂ => Real.exp (-t * ∑ i, ‖z i‖ ^ 2)) =
      (fun z : ι → ℂ => ∏ i, Real.exp (-t * ‖z i‖ ^ 2)) := by
    funext z
    rw [Finset.mul_sum, Real.exp_sum]
  rw [he]
  change (∫ z, ∏ i, Real.exp (-t * ‖z i‖ ^ 2) ∂Measure.pi (fun i => NlsGge.Measure.complexGaussian (a i))) = _
  calc
    _ = ∏ i, ∫ z : ℂ, Real.exp (-t * ‖z‖ ^ 2) ∂NlsGge.Measure.complexGaussian (a i) := by
      convert! (integral_fintype_prod_eq_prod
        (μ := fun i => NlsGge.Measure.complexGaussian (a i))
        (fun (i : ι) (z : ℂ) => Real.exp (-t * ‖z‖ ^ 2))) using 1
    _ = _ := by
      simp_rw [integral_complexGaussian_laplace _ _ (ha _) ht]
      exact Finset.prod_inv_distrib (fun i => (1 + t / a i))

/-- The existing real-pair construction includes a zero-variance coordinate. -/
theorem complexGaussian_zero_eq_dirac :
    NlsGge.Measure.complexGaussian 0 = Measure.dirac (0 : ℂ) := by
  simp [NlsGge.Measure.complexGaussian, NlsGge.Measure.componentVariance,
    ProbabilityTheory.gaussianReal_zero_var, Measure.dirac_prod_dirac]
  rfl

/-- Variance parametrization, including the degenerate zero-variance plane. -/
theorem integral_complexGaussian_laplace_variance (v t : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    (∫ z : ℂ, Real.exp (-t * ‖z‖ ^ 2) ∂NlsGge.Measure.complexGaussian v⁻¹) =
      (1 + t * v)⁻¹ := by
  by_cases h0 : v = 0
  · simp [h0, complexGaussian_zero_eq_dirac]
  · simpa only [div_inv_eq_mul] using
      integral_complexGaussian_laplace v⁻¹ t (inv_pos.mpr (lt_of_le_of_ne hv (Ne.symm h0))) ht

/-- Finite independent proper-complex factors, allowing zero eigenvalues. -/
theorem integral_finiteComplexGaussian_laplace_variance {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (t : ℝ) (ht : 0 ≤ t) :
    (∫ z : ι → ℂ, Real.exp (-t * ∑ i, ‖z i‖ ^ 2)
      ∂NlsGge.Measure.finiteComplexGaussian (fun i => (v i)⁻¹)) =
      (∏ i, (1 + t * v i))⁻¹ := by
  have _hi := Integrable.fintype_prod (fun i => integrable_complexGaussian_laplace (v i)⁻¹ t ht)
  have he : (fun z : ι → ℂ => Real.exp (-t * ∑ i, ‖z i‖ ^ 2)) =
      (fun z : ι → ℂ => ∏ i, Real.exp (-t * ‖z i‖ ^ 2)) := by
    funext z
    rw [Finset.mul_sum, Real.exp_sum]
  rw [he]
  change (∫ z, ∏ i, Real.exp (-t * ‖z i‖ ^ 2)
    ∂Measure.pi (fun i => NlsGge.Measure.complexGaussian (v i)⁻¹)) = _
  calc
    _ = ∏ i, ∫ z : ℂ, Real.exp (-t * ‖z‖ ^ 2) ∂NlsGge.Measure.complexGaussian (v i)⁻¹ := by
      convert! (integral_fintype_prod_eq_prod
        (μ := fun i => NlsGge.Measure.complexGaussian (v i)⁻¹)
        (fun (i : ι) (z : ℂ) => Real.exp (-t * ‖z‖ ^ 2))) using 1
    _ = _ := by
      simp_rw [integral_complexGaussian_laplace_variance _ _ (hv _) ht]
      exact Finset.prod_inv_distrib (fun i => (1 + t * v i))

/-- The elementary product bound used to replace the determinant by its trace. -/
theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hxa := hx a (Finset.mem_insert_self _ _)
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hsum := Finset.sum_nonneg hxs
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      1 + (x a + ∑ i ∈ s, x i) ≤ (1 + x a) * (1 + ∑ i ∈ s, x i) := by nlinarith
      _ ≤ (1 + x a) * ∏ i ∈ s, (1 + x i) :=
        mul_le_mul_of_nonneg_left (ih hxs) (by linarith)

/-- Finite-dimensional trace estimate in a diagonal basis, including zero eigenvalues. -/
theorem integral_finiteComplexGaussian_laplace_le_trace {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (t : ℝ) (ht : 0 ≤ t) :
    (∫ z : ι → ℂ, Real.exp (-t * ∑ i, ‖z i‖ ^ 2)
      ∂NlsGge.Measure.finiteComplexGaussian (fun i => (v i)⁻¹)) ≤
      (1 + t * ∑ i, v i)⁻¹ := by
  rw [integral_finiteComplexGaussian_laplace_variance v hv t ht]
  have hb := one_add_sum_le_prod_one_add Finset.univ (fun i => t * v i)
    (fun i _ => mul_nonneg ht (hv i))
  simp only [← Finset.mul_sum] at hb
  have hs : 0 ≤ ∑ i, v i := Finset.sum_nonneg (fun i _ => hv i)
  simpa only [one_div] using
    one_div_le_one_div_of_le (by nlinarith [mul_nonneg ht hs]) hb

end NlsGge.InfiniteVolume.PositiveEnergy
