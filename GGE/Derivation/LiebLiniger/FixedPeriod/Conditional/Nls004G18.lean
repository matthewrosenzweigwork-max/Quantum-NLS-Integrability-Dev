import LiebLiniger.FixedPeriod.Conditional.Nls004G04a
import LiebLiniger.FixedPeriod.Conditional.Nls004G17Product
import LiebLiniger.FixedPeriod.Conditional.Nls004G10
import NlsGge.Hierarchy.ExponentialH2Moment38

/-!
# NLS-004 G18: geometric unnormalized exponential H² tails (support only)

`geomFourierDensity` is the density relative to `gammaN`, including the positive
free quadratic term. It is not the Lebesgue Boltzmann factor. All charges are
`localCharge38 (planeReal N z) j`, hence charge order `2*j`; the energy is the
entire summable geometric series. The H² norm is the literal finite Fourier
norm `planeH2Norm38`, with zero mode retained.

Reuse: NlsGge/Hierarchy/FourierTilt38.lean and ExponentialH2Moment38.lean,
imported NLS closure at 5f82a1b1c9ff8f6569756bbc4e8d9dca0a573775;
Mathlib measure-density integration (Apache-2.0), pinned at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. NLS is owner-provided source;
no public redistribution license is inferred.
The required G10 source is the byte-identical chain pin 1c0836ff4f942906caef0c98a4069b0b7204df56,
SHA256 9a5e27e8ceaf1b9fcb8404716b14600a580c53954643c85d39336b636020dfb8.
No original partition normalizer is divided out in either G18 estimate.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot NlsGge.Weights NlsGge.Measure
open NlsGge.HierarchyRiccati.Core MeasureTheory Filter
open scoped Topology ENNReal

/-- The original physical finite-section density relative to `gammaN`. -/
def geomFourierDensity (b : ℝ) (c : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) : ℝ :=
  Real.exp (-geomEnergy b c N z +
    ∑ i : Fin (2 * N + 1), rate b c (modeIndex N i) * ‖z i‖ ^ 2)

private def gaussianPrefactor (b : ℝ) (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ i : Fin (2 * N + 1), rate b c (modeIndex N i) / Real.pi

private theorem prefactor_eq_inv_freeZ (b : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    gaussianPrefactor b c N = (freeZ b c N)⁻¹ := by
  simp only [gaussianPrefactor, freeZ, ← Finset.prod_inv_distrib, inv_div]

private theorem gaussian_cancellation (b : ℝ) (c : ℕ → ℝ) (N : ℕ)
    (z : FourierPlane N) (test : ℝ) :
    (gaussianPrefactor b c N *
      Real.exp (-(∑ i : Fin (2 * N + 1), rate b c (modeIndex N i) * ‖z i‖ ^ 2))) *
      (geomFourierDensity b c N z * test) =
      gaussianPrefactor b c N * (Real.exp (-geomEnergy b c N z) * test) := by
  unfold geomFourierDensity
  rw [← mul_assoc, mul_assoc (gaussianPrefactor b c N), ← Real.exp_add]
  have he : -(∑ i : Fin (2 * N + 1), rate b c (modeIndex N i) * ‖z i‖ ^ 2) +
      (-geomEnergy b c N z + ∑ i : Fin (2 * N + 1), rate b c (modeIndex N i) * ‖z i‖ ^ 2) =
        -geomEnergy b c N z := by ring
  rw [he]
  ring

private theorem gammaN_density_prefactor {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) (N : ℕ) :
    gammaN b d N = (planeVolume N).withDensity
      (fun z => ENNReal.ofReal (gaussianPrefactor b d.val N *
        Real.exp (-(∑ i : Fin (2 * N + 1), rate b d.val (modeIndex N i) * ‖z i‖ ^ 2)))) :=
  gammaN_density b d N

/-- The physical density/normalizer identity, for every integrable physical test.
The right hand side is `Z_N(V)` times the integral against the original `nuN`. -/
theorem geomFourierDensity_test_identity (b lo up : ℝ) (hb : 0 < b)
    (hlo : 0 < lo) (hlu : lo ≤ up) (d : BoundedCoefficients lo up) (N : ℕ)
    (test : FourierPlane N → ℝ) (htest : Integrable test (nuN b d.val N)) :
    Integrable (fun z => geomFourierDensity b d.val N z * test z) (gammaN b d N) ∧
    (∫ z, geomFourierDensity b d.val N z * test z ∂gammaN b d N) =
      relativeZ b d.val N * ∫ z, test z ∂nuN b d.val N := by
  have hZ := rawZ_pos lo up b hb hlo hlu d N
  have hp : 0 ≤ gaussianPrefactor b d.val N :=
    Finset.prod_nonneg fun i _ => (div_pos (geomRate_pos b d _) Real.pi_pos).le
  have hn : ∀ z : FourierPlane N, 0 ≤ Real.exp (-geomEnergy b d.val N z) / rawZ b d.val N :=
    fun z => (div_pos (Real.exp_pos _) hZ).le
  have hm : Measurable (fun z : FourierPlane N => ENNReal.ofReal
      (Real.exp (-geomEnergy b d.val N z) / rawZ b d.val N)) :=
    ((continuous_geomEnergy lo up b hb hlo hlu d N).neg.rexp.div_const _).measurable.ennreal_ofReal
  have ht := (integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp htest
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul] at ht
  have hphys : Integrable (fun z => Real.exp (-geomEnergy b d.val N z) * test z) (planeVolume N) := by
    convert ht.const_mul (rawZ b d.val N) using 1
    funext z
    field_simp
  have hid : (∫ z, test z ∂nuN b d.val N) =
      (rawZ b d.val N)⁻¹ * ∫ z, Real.exp (-geomEnergy b d.val N z) * test z ∂planeVolume N := by
    rw [nuN, integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by ring
  have hg : Measurable (fun z : FourierPlane N => ENNReal.ofReal
      (gaussianPrefactor b d.val N * Real.exp (-(∑ i : Fin (2 * N + 1),
        rate b d.val (modeIndex N i) * ‖z i‖ ^ 2)))) := by fun_prop
  have hg0 : ∀ z : FourierPlane N, 0 ≤ gaussianPrefactor b d.val N *
      Real.exp (-(∑ i : Fin (2 * N + 1), rate b d.val (modeIndex N i) * ‖z i‖ ^ 2)) :=
    fun z => mul_nonneg hp (Real.exp_pos _).le
  constructor
  · rw [gammaN_density_prefactor]
    apply (integrable_withDensity_iff_integrable_smul' hg
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    simp only [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul]
    simp_rw [gaussian_cancellation]
    exact hphys.const_mul _
  · rw [gammaN_density_prefactor, integral_withDensity_eq_integral_toReal_smul hg
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul]
    simp_rw [gaussian_cancellation]
    rw [integral_const_mul, hid, prefactor_eq_inv_freeZ]
    unfold relativeZ
    field_simp

/-- Exact tilt of the complete physical geometric energy, with the same scale. -/
theorem geomEnergy_tilt (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    geomEnergy b (tiltCoeffs hb d).val N z =
      geomEnergy b d.val N z - tiltDelta b lo * tiltG38 N z := by
  have hs := geomEnergy_summable lo up b hb hlo hlu d N z
  have h0 := hasSum_ite_eq (0 : ℕ) (tiltDelta b lo * localCharge38 (planeReal N z) 0)
  have h2 := hasSum_ite_eq (2 : ℕ) (tiltDelta b lo * localCharge38 (planeReal N z) 2)
  have hsum := (hs.hasSum.sub h0).sub h2
  have he : ∀ j : ℕ, geomEnergyTerm b (tiltCoeffs hb d).val N z j =
      geomEnergyTerm b d.val N z j -
        (if j = 0 then tiltDelta b lo * localCharge38 (planeReal N z) 0 else 0) -
        (if j = 2 then tiltDelta b lo * localCharge38 (planeReal N z) 2 else 0) := by
    intro j
    unfold geomEnergyTerm alpha tiltCoeffs tiltNum
    by_cases h0 : j = 0
    · subst j; simp; ring
    · by_cases h2 : j = 2
      · subst j
        simp only [h0, ite_false, ite_true]
        norm_num [Nat.factorial]
        field_simp
        <;> ring
      · simp only [h0, h2, ite_false, sub_zero]
  unfold geomEnergy tiltG38
  simp_rw [he]
  rw [hsum.tsum_eq]
  ring

/-- Exact finite-plane geometric Gaussian tilt, including integrability. -/
theorem geomFourierDensity_tilt (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo)
    (hlu : lo ≤ up) (d : BoundedCoefficients lo up) (N : ℕ) :
    Integrable (fun z => geomFourierDensity b d.val N z *
      Real.exp (tiltDelta b lo * tiltG38 N z)) (gammaN b d N) ∧
    (∫ z, geomFourierDensity b d.val N z * Real.exp (tiltDelta b lo * tiltG38 N z)
      ∂gammaN b d N) =
      (tiltProd b lo d.val N)⁻¹ * relativeZ b (tiltCoeffs hb d).val N := by
  have hp : 0 ≤ gaussianPrefactor b d.val N :=
    Finset.prod_nonneg fun i _ => (div_pos (geomRate_pos b d _) Real.pi_pos).le
  have hg0 : ∀ z : FourierPlane N, 0 ≤ gaussianPrefactor b d.val N *
      Real.exp (-(∑ i : Fin (2 * N + 1), rate b d.val (modeIndex N i) * ‖z i‖ ^ 2)) :=
    fun z => mul_nonneg hp (Real.exp_pos _).le
  have hg : Measurable (fun z : FourierPlane N => ENNReal.ofReal
      (gaussianPrefactor b d.val N * Real.exp (-(∑ i : Fin (2 * N + 1),
        rate b d.val (modeIndex N i) * ‖z i‖ ^ 2)))) := by fun_prop
  have he : ∀ z : FourierPlane N, Real.exp (-geomEnergy b d.val N z) *
      Real.exp (tiltDelta b lo * tiltG38 N z) =
        Real.exp (-geomEnergy b (tiltCoeffs hb d).val N z) := by
    intro z
    rw [← Real.exp_add, geomEnergy_tilt b lo up hb hlo hlu d N z]
    congr 1
    ring
  have hI := integrable_exp_neg_geomEnergy (3 * lo / 4) up b hb
    (by positivity) (by linarith) (tiltCoeffs hb d) N
  have hfree : freeZ b (tiltCoeffs hb d).val N =
      freeZ b d.val N * (tiltProd b lo d.val N)⁻¹ := by
    rw [freeZ_eq_modes, freeZ_eq_modes]
    have heq : ∀ n : ℤ, rate b (tiltCoeffs hb d).val n =
        Vtilde b lo d.val (2 * Real.pi * (n : ℝ)) := fun n =>
      (Vtilde_eq_V_tiltNum hb d _).symm
    simp_rw [heq]
    exact prod_pi_div_Vtilde hb d N
  constructor
  · rw [gammaN_density_prefactor]
    apply (integrable_withDensity_iff_integrable_smul' hg
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    simp only [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul]
    simp_rw [gaussian_cancellation, he]
    exact hI.const_mul _
  · rw [gammaN_density_prefactor, integral_withDensity_eq_integral_toReal_smul hg
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul]
    simp_rw [gaussian_cancellation, he]
    rw [integral_const_mul, prefactor_eq_inv_freeZ]
    change _ * rawZ b (tiltCoeffs hb d).val N = _
    unfold relativeZ
    rw [hfree]
    have hf := (freeZ_pos b lo up hlo hlu d N).ne'
    have hd := (tiltProd_pos hb d N).ne'
    field_simp

private def tiltMajorant (b lo : ℝ) (n : ℤ) : ℝ :=
  (2592 * tiltDelta b lo / (lo * b ^ 6 * (2 * Real.pi) ^ 2)) * (1 / (n : ℝ) ^ 2) +
    (if n = 0 then 1 / 4 else 0)

private theorem tiltMajorant_nonneg (b lo : ℝ) (hb : 0 < b) (hlo : 0 < lo) (n : ℤ) :
    0 ≤ tiltMajorant b lo n := by
  have hδ := (tiltDelta_pos hb hlo).le
  unfold tiltMajorant
  positivity

private theorem summable_tiltMajorant (b lo : ℝ) : Summable (tiltMajorant b lo) := by
  have h : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.2 (by norm_num)
  exact (h.mul_left _).add (hasSum_ite_eq (0 : ℤ) (1 / 4 : ℝ)).summable

/-- Uniform lower bound on the Gaussian product, before choosing the base sequence. -/
theorem geom_tiltProd_uniform_lower (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo)
    (_hlu : lo ≤ up) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : BoundedCoefficients lo up) (N : ℕ),
      D ≤ tiltProd b lo d.val N := by
  let S : ℝ := ∑' n : ℤ, (4 / 3 : ℝ) * tiltMajorant b lo n
  have hs := (summable_tiltMajorant b lo).mul_left (4 / 3 : ℝ)
  refine ⟨Real.exp (-S), Real.exp_pos _, fun d N => ?_⟩
  have hlog : ∀ n : ℤ, |Real.log (1 - tiltRatio b lo d.val n)| ≤
      (4 / 3 : ℝ) * tiltMajorant b lo n := by
    intro n
    apply (abs_log_one_sub_le (tiltRatio_nonneg hb d n) (tiltRatio_le_quarter hb d n)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    by_cases hn : n = 0
    · subst n
      simpa [tiltMajorant] using tiltRatio_le_quarter hb d 0
    · simpa only [tiltMajorant, hn, ite_false, add_zero] using tiltRatio_le_inv_sq hb d n hn
  have hprod : 0 < tiltProd b lo d.val N := tiltProd_pos hb d N
  have he : Real.log (tiltProd b lo d.val N) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.log (1 - tiltRatio b lo d.val n) := by
    unfold tiltProd
    rw [Real.log_prod]
    intro n _
    linarith [(one_sub_tiltRatio_bounds hb d n).1]
  have hS : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      |Real.log (1 - tiltRatio b lo d.val n)| ≤ S := by
    calc _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (4 / 3 : ℝ) * tiltMajorant b lo n :=
        Finset.sum_le_sum fun n _ => hlog n
      _ ≤ S := hs.sum_le_tsum _ fun n _ =>
        mul_nonneg (by norm_num) (tiltMajorant_nonneg b lo hb hlo n)
  have hneg : -(∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      |Real.log (1 - tiltRatio b lo d.val n)|) ≤ Real.log (tiltProd b lo d.val N) := by
    rw [he, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun n _ => neg_abs_le _
  calc Real.exp (-S) ≤ Real.exp (Real.log (tiltProd b lo d.val N)) :=
      Real.exp_le_exp.mpr (by linarith only [hS, hneg])
    _ = _ := Real.exp_log hprod

/-- G18 exponential H² moment, unnormalized by the original partition.
Constants are chosen after `b, lo, up, hb, hlo, hlu` and before `d, N`.
The norm square is the actual finite Fourier H² square `Σ (1+n²)² |z_n|²`. -/
theorem geom_G18_exponential (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ (d : BoundedCoefficients lo up) (N : ℕ),
      Integrable (fun z => geomFourierDensity b d.val N z *
        Real.exp (η * planeH2NormSq38 N z)) (gammaN b d N) ∧
      (∫ z, geomFourierDensity b d.val N z * Real.exp (η * planeH2NormSq38 N z)
        ∂gammaN b d N) ≤ C := by
  obtain ⟨D, hD, hDl⟩ := geom_tiltProd_uniform_lower b lo up hb hlo hlu
  obtain ⟨Z, hZ, hZb⟩ := geom_G10 b (3 * lo / 4) up hb (by positivity) (by linarith)
  have hδ := tiltDelta_pos hb hlo
  refine ⟨tiltDelta b lo / 2, Z / D, by positivity, by positivity, fun d N => ?_⟩
  obtain ⟨hint, hid⟩ := geomFourierDensity_tilt b lo up hb hlo hlu d N
  have hmeas : Continuous (fun z : FourierPlane N => geomFourierDensity b d.val N z *
      Real.exp (tiltDelta b lo / 2 * planeH2NormSq38 N z)) := by
    unfold geomFourierDensity
    have := continuous_geomEnergy lo up b hb hlo hlu d N
    have := continuous_planeH2NormSq38 N
    fun_prop
  have hle : ∀ z : FourierPlane N,
      geomFourierDensity b d.val N z * Real.exp (tiltDelta b lo / 2 * planeH2NormSq38 N z) ≤
        geomFourierDensity b d.val N z * Real.exp (tiltDelta b lo * tiltG38 N z) := by
    intro z
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left (tiltG38_ge_half_h2 N z) hδ.le
    linarith only [this]
  have hnn : ∀ z : FourierPlane N, 0 ≤ geomFourierDensity b d.val N z *
      Real.exp (tiltDelta b lo / 2 * planeH2NormSq38 N z) :=
    fun z => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hI := hint.mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn z)]
      exact hle z)
  refine ⟨hI, ?_⟩
  calc _ ≤ ∫ z, geomFourierDensity b d.val N z * Real.exp (tiltDelta b lo * tiltG38 N z)
        ∂gammaN b d N := integral_mono hI hint hle
    _ = (tiltProd b lo d.val N)⁻¹ * relativeZ b (tiltCoeffs hb d).val N := hid
    _ ≤ D⁻¹ * Z := by
      have h1 : (tiltProd b lo d.val N)⁻¹ ≤ D⁻¹ := inv_anti₀ hD (hDl d N)
      have h2 : relativeZ b (tiltCoeffs hb d).val N ≤ Z := hZb (tiltCoeffs hb d) N
      have hnnZ : 0 ≤ relativeZ b (tiltCoeffs hb d).val N := by
        unfold relativeZ
        apply div_nonneg
        · exact (rawZ_pos (3 * lo / 4) up b hb (by positivity) (by linarith)
            (tiltCoeffs hb d) N).le
        · exact (freeZ_pos b (3 * lo / 4) up (by positivity) (by linarith)
            (tiltCoeffs hb d) N).le
      exact mul_le_mul h1 h2 hnnZ (inv_nonneg.mpr hD.le)
    _ = Z / D := by ring

/-- G18: one choice of positive constants controls the unnormalized moment
and the strict H² tail, uniformly in the coefficient sequence and cutoff.
`z` is the finite Fourier coefficient vector of `u_N`; the indicator is the
literal function appearing in the packet, multiplied by the original density. -/
theorem geom_G18 (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ (d : BoundedCoefficients lo up) (N : ℕ),
      (Integrable (fun z => geomFourierDensity b d.val N z *
          Real.exp (η * planeH2NormSq38 N z)) (gammaN b d N) ∧
        (∫ z, geomFourierDensity b d.val N z * Real.exp (η * planeH2NormSq38 N z)
          ∂gammaN b d N) ≤ C) ∧
      ∀ R : ℝ, 0 ≤ R →
        Integrable (fun z => geomFourierDensity b d.val N z *
          Set.indicator {w | R < planeH2Norm38 N w} (fun _ => (1 : ℝ)) z) (gammaN b d N) ∧
        (∫ z, geomFourierDensity b d.val N z *
          Set.indicator {w | R < planeH2Norm38 N w} (fun _ => (1 : ℝ)) z
          ∂gammaN b d N) ≤ C * Real.exp (-η * R ^ 2) := by
  obtain ⟨η, C, hη, hC, hmom⟩ := geom_G18_exponential b lo up hb hlo hlu
  refine ⟨η, C, hη, hC, fun d N => ⟨hmom d N, fun R hR => ?_⟩⟩
  obtain ⟨hI, hbound⟩ := hmom d N
  have hfc : Continuous (geomFourierDensity b d.val N) := by
    unfold geomFourierDensity
    have := continuous_geomEnergy lo up b hb hlo hlu d N
    fun_prop
  have hf0 : ∀ z : FourierPlane N, 0 ≤ geomFourierDensity b d.val N z :=
    fun z => (Real.exp_pos _).le
  have hdom : ∀ z : FourierPlane N, geomFourierDensity b d.val N z ≤
      geomFourierDensity b d.val N z * Real.exp (η * planeH2NormSq38 N z) := by
    intro z
    have := Real.one_le_exp (mul_nonneg hη.le (planeH2NormSq38_nonneg N z))
    exact le_mul_of_one_le_right (hf0 z) this
  have hfint : Integrable (geomFourierDensity b d.val N) (gammaN b d N) :=
    hI.mono' hfc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 z)]
      exact hdom z)
  have hset : MeasurableSet {z : FourierPlane N | R < planeH2Norm38 N z} :=
    (isOpen_lt continuous_const
      (Real.continuous_sqrt.comp (continuous_planeH2NormSq38 N))).measurableSet
  have he : (fun z : FourierPlane N => geomFourierDensity b d.val N z *
      Set.indicator {w | R < planeH2Norm38 N w} (fun _ => (1 : ℝ)) z) =
      Set.indicator {w | R < planeH2Norm38 N w} (geomFourierDensity b d.val N) := by
    funext z
    by_cases hz : R < planeH2Norm38 N z <;> simp [Set.indicator, hz]
  rw [he]
  refine ⟨hfint.indicator hset, ?_⟩
  rw [integral_indicator hset]
  have hg := hI.const_mul (Real.exp (-η * R ^ 2))
  calc (∫ z in {w | R < planeH2Norm38 N w}, geomFourierDensity b d.val N z ∂gammaN b d N)
      ≤ ∫ z in {w | R < planeH2Norm38 N w}, Real.exp (-η * R ^ 2) *
          (geomFourierDensity b d.val N z * Real.exp (η * planeH2NormSq38 N z)) ∂gammaN b d N := by
        refine setIntegral_mono_on hfint.integrableOn hg.integrableOn hset fun z hz => ?_
        have hz' : R ^ 2 ≤ planeH2NormSq38 N z :=
          ((Real.lt_sqrt hR).mp hz).le
        have hexp : 1 ≤ Real.exp (-η * R ^ 2) * Real.exp (η * planeH2NormSq38 N z) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          nlinarith only [hη, hz']
        calc geomFourierDensity b d.val N z ≤ geomFourierDensity b d.val N z *
              (Real.exp (-η * R ^ 2) * Real.exp (η * planeH2NormSq38 N z)) :=
                le_mul_of_one_le_right (hf0 z) hexp
          _ = _ := by ring
    _ ≤ ∫ z, Real.exp (-η * R ^ 2) * (geomFourierDensity b d.val N z *
          Real.exp (η * planeH2NormSq38 N z)) ∂gammaN b d N :=
        setIntegral_le_integral hg (Filter.Eventually.of_forall fun z =>
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (hf0 z) (Real.exp_pos _).le))
    _ = Real.exp (-η * R ^ 2) * ∫ z, geomFourierDensity b d.val N z *
          Real.exp (η * planeH2NormSq38 N z) ∂gammaN b d N := integral_const_mul _ _
    _ ≤ Real.exp (-η * R ^ 2) * C := mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = C * Real.exp (-η * R ^ 2) := mul_comm _ _

end LiebLiniger.FixedPeriod.Conditional.Nls004
end
