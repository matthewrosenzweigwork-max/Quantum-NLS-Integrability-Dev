import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalMatrix

/-!
# Coefficientwise Riccati uniqueness for HI-09

Source: proof:HI-09, the spatial Riccati equation and the induction killing
the coefficients of its homogeneous temporal residual. All series below are
formal; no convergence or analytic differentiation of a series is used.
-/
set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace NlsGge.InfiniteVolume.Hierarchy.TemporalSupport

/-- The source's homogeneous residual equation, multiplied by the inverse
spectral variable, has only the zero formal solution. The multiplier is arbitrary;
the proof uses only earlier coefficients of the residual. -/
theorem formal_residual_eq_zero (H R : PowerSeries JetPoly)
    (hR : R = -PowerSeries.X * (sD R + H * R)) : R = 0 := by
  have hc : ∀ n, PowerSeries.coeff n R = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have he := congrArg (PowerSeries.coeff n) hR
      cases n with
      | zero => simpa using he
      | succ n =>
        have hz : PowerSeries.coeff n (H * R) = 0 := by
          rw [PowerSeries.coeff_mul]
          apply Finset.sum_eq_zero
          intro p hp
          have hp' := Finset.mem_antidiagonal.mp hp
          rw [ih p.2 (by omega), mul_zero]
        simpa only [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul,
          map_add, coeff_sD, ih n (Nat.lt_succ_self n), map_zero, hz,
          add_zero, neg_zero] using he
  exact PowerSeries.ext (fun n => by simpa only [map_zero] using hc n)

/-- The transported, exact Riccati recurrence at z=iζ/2 gives
g = ζ⁻¹(r − g_x − qg²), with leading coefficient r. -/
theorem spatial_riccati_identity :
    ricS false (-1) = PowerSeries.X *
      (PowerSeries.C (X (0, true)) - sD (ricS false (-1)) -
        PowerSeries.C (X (0, false)) * ricS false (-1) ^ 2) := by
  have h := ricS_ode false (-1) (-1) (by norm_num)
  simp only [kap_X, Bool.false_xor, cs, map_neg, map_one, neg_one_mul] at h
  linear_combination -h

/-- The genuine first two coefficients of g: no constant term and seed r. -/
theorem spatial_riccati_leading :
    PowerSeries.coeff 0 (ricS false (-1)) = 0 ∧
      PowerSeries.coeff 1 (ricS false (-1)) = X (0, true) := by
  constructor
  · exact coeff_zero_ricS false (-1)
  · simp [coeff_ricS, NlsGge.HierarchyRiccati.Core.p, kap_X]

/-- Coefficientwise differentiation of every positive power of a formal
series. This is the spatial power rule used in the graded-powers argument. -/
theorem sD_pow_succ (f : PowerSeries JetPoly) (m : ℕ) :
    sD (f ^ (m + 1)) = (m + 1 : PowerSeries JetPoly) * f ^ m * sD f := by
  induction m with
  | zero => simp only [zero_add, pow_one, Nat.cast_zero, zero_add, one_mul, pow_zero]
  | succ m ih =>
    rw [pow_succ, sD_mul, ih]
    push_cast
    ring

/-- The source graded-powers equation in a division-free formal form. This
holds at every positive grade, including powers whose low coefficients vanish. -/
theorem spatial_riccati_power_identity (m : ℕ) :
    (m + 1 : PowerSeries JetPoly) * ricS false (-1) ^ (m + 1) =
      PowerSeries.X *
        ((m + 1 : PowerSeries JetPoly) * PowerSeries.C (X (0, true)) *
            ricS false (-1) ^ m - sD (ricS false (-1) ^ (m + 1)) -
          (m + 1 : PowerSeries JetPoly) * PowerSeries.C (X (0, false)) *
            ricS false (-1) ^ (m + 1 + 1)) := by
  rw [sD_pow_succ]
  simp only [pow_succ]
  linear_combination ((m + 1 : PowerSeries JetPoly) * ricS false (-1) ^ m) *
    spatial_riccati_identity

/-- Uniqueness of the actual spatial formal Riccati solution. This does not
identify its powers with the approved graded components; that bridge is separate. -/
theorem spatial_riccati_unique (f g : PowerSeries JetPoly) (q r : JetPoly)
    (hf : f = PowerSeries.X * (PowerSeries.C r - sD f - PowerSeries.C q * f ^ 2))
    (hg : g = PowerSeries.X * (PowerSeries.C r - sD g - PowerSeries.C q * g ^ 2)) :
    f = g := by
  apply sub_eq_zero.mp
  apply formal_residual_eq_zero (PowerSeries.C q * (f + g)) (f - g)
  rw [sD_sub]
  linear_combination hf - hg

/-- Spectral rescaling acts on the actual finite Riccati coefficients. -/
theorem rescale_ricS (b : Bool) (a c : ℂ) :
    PowerSeries.rescale (C a) (ricS b c) = ricS b (a * c) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_rescale, coeff_ricS, ← map_pow, mul_pow, map_mul]
  ring

/-- The inverse spectral substitution z=iζ/2 is z⁻¹=−2iζ⁻¹.
It sends the already constructed first Riccati series to the source g. -/
theorem rescale_Ys :
    PowerSeries.rescale (C (-2 * Complex.I)) Ys = ricS false (-1) := by
  rw [Ys, rescale_ricS]
  congr 1
  have h : (-2 : ℂ) * Complex.I = -(2 * Complex.I) := by ring
  rw [h, neg_mul, mul_inv_cancel₀ two_I_ne]

/-- The complete formal generator matrix annihilates its Riccati vector.
This is the exact algebraic cancellation preceding polynomial truncation. -/
theorem full_matrix_riccati_kernel : Ct - 2 * At * Ys - Bt * Ys ^ 2 = 0 := by
  rw [Ct, At, Bt, cs_two, cs_neg_two]
  ring

/-- The same kernel identity in the precise ζ variable used by HI-09. -/
theorem rescaled_matrix_riccati_kernel :
    PowerSeries.rescale (C (-2 * Complex.I)) Ct -
      2 * PowerSeries.rescale (C (-2 * Complex.I)) At * ricS false (-1) -
      PowerSeries.rescale (C (-2 * Complex.I)) Bt * ricS false (-1) ^ 2 = 0 := by
  let F : PowerSeries JetPoly →+* PowerSeries JetPoly :=
    PowerSeries.rescale (C (-2 * Complex.I))
  have h := congrArg F full_matrix_riccati_kernel
  rw [map_sub F, map_sub F, map_mul F, map_mul F, map_mul F,
    map_pow F, map_ofNat F, map_zero F] at h
  rw [show F Ys = ricS false (-1) from rescale_Ys] at h
  exact h

/-- The exact cubic cancellation in the source computation. The independent
symbols denote spatial derivatives; the Riccati substitution is made explicitly.
The coefficients are respectively the three zero-curvature equations. -/
theorem riccati_temporal_cancellation {A : Type*} [CommRing A]
    (q r z g alpha beta gamma alphax betax gammax : A) :
    (gammax - 2 * alphax * g - 2 * alpha * (r - z * g - q * g ^ 2) -
      betax * g ^ 2 - 2 * beta * g * (r - z * g - q * g ^ 2)) +
      z * (gamma - 2 * alpha * g - beta * g ^ 2) +
      2 * q * g * (gamma - 2 * alpha * g - beta * g ^ 2) =
    (gammax + z * gamma - 2 * r * alpha) +
      (-2 * alphax - 2 * r * beta + 2 * q * gamma) * g -
      (betax - z * beta + 2 * q * alpha) * g ^ 2 := by
  ring

end NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
