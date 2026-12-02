import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseFourierMoment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Exact physical Lebesgue normalization of the two-body relative-coordinate
Bethe profile. The two-body torus measure produces one extra factor L,
which is kept explicitly and is not replaced with normalized Haar mass.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

private def cosineSquarePrimitive (k L : ℝ) (x : ℝ) : ℝ :=
  2 * k * x + Real.sin (2 * k * (x - L / 2))

private theorem cosineSquarePrimitive_hasDerivAt (k L r : ℝ) :
    HasDerivAt (cosineSquarePrimitive k L)
      (4 * k * (Real.cos (k * (r - L / 2))) ^ 2) r := by
  have hlin : HasDerivAt (fun x : ℝ => 2 * k * x) (2 * k) r := by
    convert (hasDerivAt_id r).const_mul (2 * k) using 1
    · funext x; simp only [id_eq]
    · ring
  have harg : HasDerivAt (fun x : ℝ => 2 * k * (x - L / 2)) (2 * k) r := by
    convert (((hasDerivAt_id r).sub_const (L / 2)).const_mul (2 * k)) using 1
    · funext x; simp only [id_eq]
    · ring
  have hsin := (Real.hasDerivAt_sin (2 * k * (r - L / 2))).comp r harg
  have h := hlin.add hsin
  convert h using 1
  · funext x
    simp [cosineSquarePrimitive, Function.comp_apply]
  · have ha : 2 * k * (r - L / 2) = 2 * (k * (r - L / 2)) := by ring
    rw [ha, Real.cos_two_mul]
    ring

/-- Exact integral of the square of the unnormalized two-particle Bethe
cosine profile over the original physical period. -/
theorem bethe_cosine_square_integral (k L : ℝ) (hk : k ≠ 0) :
    (∫ r in (0 : ℝ)..L,
      (Real.cos (k * (r - L / 2))) ^ 2) =
      L / 2 + Real.sin (k * L) / (2 * k) := by
  have hc : Continuous (fun r : ℝ => (Real.cos (k * (r - L / 2))) ^ 2) :=
    by fun_prop
  have hi : IntervalIntegrable
      (fun r : ℝ => (Real.cos (k * (r - L / 2))) ^ 2)
      MeasureTheory.volume 0 L := hc.intervalIntegrable _ _
  have hi' : IntervalIntegrable
      (fun r : ℝ => 4 * k * (Real.cos (k * (r - L / 2))) ^ 2)
      MeasureTheory.volume 0 L := hi.const_mul _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r (_ : r ∈ Set.uIcc (0 : ℝ) L) =>
      cosineSquarePrimitive_hasDerivAt k L r) hi'
  have h0 : cosineSquarePrimitive k L 0 = -Real.sin (k * L) := by
    simp only [cosineSquarePrimitive, mul_zero, zero_add, zero_sub]
    have ha : 2 * k * (-(L / 2)) = -(k * L) := by ring
    rw [ha, Real.sin_neg]
  have hL : cosineSquarePrimitive k L L =
      2 * k * L + Real.sin (k * L) := by
    simp only [cosineSquarePrimitive]
    have ha : 2 * k * (L - L / 2) = k * L := by ring
    rw [ha]
  have hI : (4 * k) *
      (∫ r in (0 : ℝ)..L, (Real.cos (k * (r - L / 2))) ^ 2) =
      2 * k * L + 2 * Real.sin (k * L) := by
    rw [← intervalIntegral.integral_const_mul, hFTC, hL, h0]
    ring
  have h4 : 4 * k ≠ 0 := mul_ne_zero (by norm_num) hk
  have hI' : (∫ r in (0 : ℝ)..L,
      (Real.cos (k * (r - L / 2))) ^ 2) =
      (2 * k * L + 2 * Real.sin (k * L)) / (4 * k) := by
    apply (eq_div_iff h4).2
    nlinarith [hI]
  rw [hI']
  field_simp [hk]
  ring

/-- The actual normalization of the symmetric two-particle periodic
wavefunction, in unnormalized Lebesgue measure on the L-torus squared. -/
def bethePhysicalContactAmplitude (k L : ℝ) : ℝ :=
  (Real.sqrt (L * (L / 2 + Real.sin (k * L) / (2 * k))))⁻¹

private theorem bethePhysicalContactMass_pos
    (k L : ℝ) (hL : 0 < L) (hk : 0 < k)
    (hkupper : k < Real.pi / L) :
    0 < L * (L / 2 + Real.sin (k * L) / (2 * k)) := by
  have hkl : k * L < Real.pi := (lt_div_iff₀ hL).1 hkupper
  have hs : 0 < Real.sin (k * L) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hL) hkl
  have hden : 0 < 2 * k := by positivity
  have hsin : 0 < Real.sin (k * L) / (2 * k) := div_pos hs hden
  exact mul_pos hL (add_pos (half_pos hL) hsin)

/-- The physical normalization constant is strictly positive. -/
theorem bethePhysicalContactAmplitude_pos
    (k L : ℝ) (hL : 0 < L) (hk : 0 < k)
    (hkupper : k < Real.pi / L) :
    0 < bethePhysicalContactAmplitude k L := by
  unfold bethePhysicalContactAmplitude
  exact inv_pos.mpr (Real.sqrt_pos.mpr
    (bethePhysicalContactMass_pos k L hL hk hkupper))

/-- Exact normalization: the factor L is the center-of-mass Lebesgue
integral on the physical two-particle torus. -/
theorem bethePhysicalContactAmplitude_normalization
    (k L : ℝ) (hL : 0 < L) (hk : 0 < k)
    (hkupper : k < Real.pi / L) :
    L * (∫ r in (0 : ℝ)..L,
      (bethePhysicalContactAmplitude k L *
        Real.cos (k * (r - L / 2))) ^ 2) = 1 := by
  have hmass := bethePhysicalContactMass_pos k L hL hk hkupper
  have hcoeff : (bethePhysicalContactAmplitude k L) ^ 2 =
      (L * (L / 2 + Real.sin (k * L) / (2 * k)))⁻¹ := by
    simp only [bethePhysicalContactAmplitude, inv_pow,
      Real.sq_sqrt (le_of_lt hmass)]
  have hsquare (r : ℝ) :
      (bethePhysicalContactAmplitude k L * Real.cos (k * (r - L / 2))) ^ 2 =
      (bethePhysicalContactAmplitude k L) ^ 2 *
        (Real.cos (k * (r - L / 2))) ^ 2 := by ring
  simp_rw [hsquare]
  rw [intervalIntegral.integral_const_mul, bethe_cosine_square_integral k L (ne_of_gt hk), hcoeff]
  have hmassne := ne_of_gt hmass
  have hkl : k * L < Real.pi := (lt_div_iff₀ hL).1 hkupper
  have hsin : 0 < Real.sin (k * L) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hL) hkl
  have hsin' : 0 < Real.sin (L * k) := by
    simpa only [mul_comm L k] using hsin
  have hden : L * k + Real.sin (L * k) ≠ 0 :=
    ne_of_gt (add_pos (mul_pos hL hk) hsin')
  field_simp [hmassne, hden, ne_of_gt hk, ne_of_gt hL]

end LLFP.A009Reuse
