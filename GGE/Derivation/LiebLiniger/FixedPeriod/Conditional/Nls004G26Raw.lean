import LiebLiniger.FixedPeriod.Conditional.Nls004G26Scale

 















set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory NlsGge NlsGge.Weights NlsGge.Pilot

/-- Literal division of bounded base coefficients by the positive period. -/
private def scaledBoundedCoefficients (L : ℝ) (hL : 0 < L) {lo up : ℝ}
    (c : BoundedCoefficients lo up) : BoundedCoefficients (lo / L) (up / L) :=
  ⟨fun j => c.val j / L, div_pos c.property.1 hL,
    div_le_div_of_nonneg_right c.property.2.1 hL.le,
    fun j => ⟨div_le_div_of_nonneg_right (c.property.2.2 j).1 hL.le,
      div_le_div_of_nonneg_right (c.property.2.2 j).2 hL.le⟩⟩

/-- The period-`L` Boltzmann factor is integrable on ordinary product complex volume. -/
theorem integrable_exp_neg_energyL (L : ℝ) (hL : 0 < L) {lo up : ℝ}
    (c : BoundedCoefficients lo up) (N : ℕ) :
    Integrable (fun z : FourierPlane N => Real.exp (-(energyL L c.val N z)))
      (planeVolume N) := by
  let d := scaledBoundedCoefficients L hL c
  have hint := integrable_exp_neg_geomEnergy (lo / L) (up / L) (1 / L)
    (one_div_pos.mpr hL) d.property.1 d.property.2.1 d N
  have hcomp := hint.comp_smul (Real.sqrt_pos.mpr hL).ne'
  change Integrable (fun z : FourierPlane N =>
    Real.exp (-(geomEnergy (1 / L) (fun j => c.val j / L) N (Real.sqrt L • z))))
    (planeVolume N) at hcomp
  have hsmul (z : FourierPlane N) :
      Real.sqrt L • z = fun i => (Real.sqrt L : ℂ) * z i := by
    funext i
    exact Complex.real_smul
  simpa only [hsmul, geomEnergy_scale L hL c.val N] using hcomp

/-- The raw partition acquires the full real Jacobian `L^(2*N+1)`. -/
theorem rawZ_scale (L : ℝ) (hL : 0 < L) {lo up : ℝ}
    (c : BoundedCoefficients lo up) (N : ℕ) :
    rawZ (1 / L) (fun j => c.val j / L) N = L ^ (2 * N + 1) * rawZL L c.val N := by
  let S : FourierPlane N → FourierPlane N := fun z i => (Real.sqrt L : ℂ) * z i
  have hS : MeasurableEmbedding S := by
    have hfun : S = fun z : FourierPlane N => Real.sqrt L • z := by
      funext z i
      change (Real.sqrt L : ℂ) * z i = Real.sqrt L • z i
      rw [Complex.real_smul]
    rw [hfun]
    exact (Homeomorph.smul (Units.mk0 (Real.sqrt L) (Real.sqrt_pos.mpr hL).ne')).measurableEmbedding
  have hi := hS.integral_map (μ := planeVolume N)
    (fun z : FourierPlane N => Real.exp (-(geomEnergy (1 / L) (fun j => c.val j / L) N z)))
  rw [show Measure.map S (planeVolume N) =
      ENNReal.ofReal (L ^ (-(2 * (N : ℤ) + 1))) • planeVolume N from
        planeVolume_map_sqrt_mul L hL N,
    integral_smul_measure, ENNReal.toReal_ofReal (zpow_pos hL _).le, smul_eq_mul] at hi
  change L ^ (-(2 * (N : ℤ) + 1)) * rawZ (1 / L) (fun j => c.val j / L) N =
    ∫ z : FourierPlane N,
      Real.exp (-(geomEnergy (1 / L) (fun j => c.val j / L) N
        (fun i => (Real.sqrt L : ℂ) * z i))) ∂(planeVolume N) at hi
  simp_rw [geomEnergy_scale L hL c.val N] at hi
  have hzpow : L ^ (-(2 * (N : ℤ) + 1)) = (L ^ (2 * N + 1))⁻¹ := by
    rw [show -(2 * (N : ℤ) + 1) = -((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
  rw [hzpow] at hi
  calc
    rawZ (1 / L) (fun j => c.val j / L) N =
        (L ^ (2 * N + 1) * (L ^ (2 * N + 1))⁻¹) *
          rawZ (1 / L) (fun j => c.val j / L) N := by
      rw [mul_inv_cancel₀ (pow_ne_zero _ hL.ne'), one_mul]
    _ = L ^ (2 * N + 1) * rawZL L c.val N := by
      rw [mul_assoc, hi]
      rfl

/-- Positivity is transported from the accepted geometric finite-plane normalizer. -/
theorem rawZL_pos (L : ℝ) (hL : 0 < L) {lo up : ℝ}
    (c : BoundedCoefficients lo up) (N : ℕ) : 0 < rawZL L c.val N := by
  let d := scaledBoundedCoefficients L hL c
  have hpos := rawZ_pos (lo / L) (up / L) (1 / L) (one_div_pos.mpr hL)
    d.property.1 d.property.2.1 d N
  change 0 < rawZ (1 / L) (fun j => c.val j / L) N at hpos
  rw [rawZ_scale L hL c N] at hpos
  exact (mul_pos_iff_of_pos_left (pow_pos hL _)).mp hpos

/-- The single complex zero mode has Jacobian `L`, not `√L`. -/
theorem rawZ_scale_zero (L : ℝ) (hL : 0 < L) {lo up : ℝ}
    (c : BoundedCoefficients lo up) :
    rawZ (1 / L) (fun j => c.val j / L) 0 = L * rawZL L c.val 0 := by
  simpa only [Nat.mul_zero, Nat.zero_add, pow_one] using rawZ_scale L hL c 0

/-! ### G26e: free normalizer and relative partition -/

/-- The free normalizer has the same `L^(2*N+1)` factor as the raw partition.
This algebraic equality is valid for every coefficient sequence. -/
theorem freeZ_scale (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (N : ℕ) :
    freeZ (1 / L) (fun j => c j / L) N = L ^ (2 * N + 1) * freeZL L c N := by
  unfold freeZ freeZL
  calc
    (∏ i : Fin (2 * N + 1), Real.pi / rate (1 / L) (fun j => c j / L) (modeIndex N i)) =
        ∏ i : Fin (2 * N + 1),
          L * (Real.pi / weight c (2 * Real.pi * (modeIndex N i : ℝ) / L)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [rate_inv_eq L hL c, div_div_eq_mul_div]
      ring
    _ = L ^ (2 * N + 1) *
        ∏ i : Fin (2 * N + 1), Real.pi / weight c (2 * Real.pi * (modeIndex N i : ℝ) / L) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Every physical free normalizer is strictly positive by positivity of the physical weight.
The formula itself is defined for all real `L`, so this lemma needs no additional period premise. -/
theorem freeZL_pos (L : ℝ) {lo up : ℝ} (c : BoundedCoefficients lo up) (N : ℕ) :
    0 < freeZL L c.val N := by
  unfold freeZL
  apply Finset.prod_pos
  intro i _
  exact div_pos Real.pi_pos (weight_pos lo up c.val c.property.1
    (fun j => (c.property.2.2 j).1) (fun j => (c.property.2.2 j).2) _)

/-- The raw and free Jacobians cancel, preserving the original relative partition. -/
theorem relativeZ_scale (L : ℝ) (hL : 0 < L) {lo up : ℝ}
    (c : BoundedCoefficients lo up) (N : ℕ) :
    relativeZ (1 / L) (fun j => c.val j / L) N = relativeZL L c.val N := by
  have hfree := freeZL_pos L c N
  unfold relativeZ relativeZL
  rw [rawZ_scale L hL c N, freeZ_scale L hL c.val N]
  field_simp [hfree.ne', pow_ne_zero (2 * N + 1) hL.ne']

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
