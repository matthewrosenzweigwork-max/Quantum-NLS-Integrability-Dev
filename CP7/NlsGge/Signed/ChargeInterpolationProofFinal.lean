import NlsGge.Signed.ChargeInterpolationProofMain
import NlsGge.Hierarchy.Positive.Coercivity

/-!
# IN-CHARGE-INTERPOLATION proof, part 2: physical period `L`, top grade, absorption
-/
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace NlsGge.Signed.CIProof
open NlsGge.Hierarchy.Positive NlsGge.Signed.Periodic

/-- Unitization `U(y) = L u(Ly)` of an `L`-periodic smooth field. -/
theorem unitized_smooth (L : ℝ) (u : SmoothPeriodic L) :
    ContDiff ℝ ∞ (fun y : ℝ => (L : ℂ) * u.val.toFun (L * y)) :=
  contDiff_const.mul ((smoothPeriodic_contDiff L u).comp (contDiff_const.mul contDiff_id))

theorem unitized_periodic (L : ℝ) (u : SmoothPeriodic L) :
    Function.Periodic (fun y : ℝ => (L : ℂ) * u.val.toFun (L * y)) 1 := by
  intro y
  show (L : ℂ) * u.val.toFun (L * (y + 1)) = (L : ℂ) * u.val.toFun (L * y)
  rw [mul_add, mul_one, u.property (L * y)]

theorem unitized_charge (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (j : ℕ) :
    periodCharge j 1 (fun y : ℝ => (L : ℂ) * u.val.toFun (L * y)) =
      L ^ (2 * j + 1) * periodCharge j L u.val.toFun :=
  (periodCharge_unit_scaling L hL u.val.toFun (smoothPeriodic_contDiff L u) j).2.2

theorem interp_mass_high (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (j k : ℕ) (hjk : j < k) :
    periodCharge j L u.val.toFun ≤ (periodCharge 0 L u.val.toFun) ^ (1 - (j : ℝ) / k) *
      (periodCharge k L u.val.toFun) ^ ((j : ℝ) / k) := by
  have h := unit_interp _ (unitized_smooth L u) (unitized_periodic L u) j k hjk
  rw [unitized_charge L hL u j, unitized_charge L hL u 0, unitized_charge L hL u k] at h
  have hQ0 := periodCharge_nonneg 0 L hL.le u.val.toFun
  have hQk := periodCharge_nonneg k L hL.le u.val.toFun
  have hQj := periodCharge_nonneg j L hL.le u.val.toFun
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set a : ℝ := 1 - (j : ℝ) / k with ha
  set b : ℝ := (j : ℝ) / k with hb
  have hexp : a + ((2 * k + 1 : ℕ) : ℝ) * b = ((2 * j + 1 : ℕ) : ℝ) := by
    rw [ha, hb]; push_cast; field_simp; ring
  have e0 : (L ^ (2 * 0 + 1) : ℝ) = L := by simp
  have e1 : ((L ^ (2 * k + 1) : ℝ)) ^ b = L ^ (((2 * k + 1 : ℕ) : ℝ) * b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  have e2 : L ^ a * L ^ (((2 * k + 1 : ℕ) : ℝ) * b) = L ^ (2 * j + 1) := by
    rw [← Real.rpow_add hL, hexp, Real.rpow_natCast]
  have hrhs : (L ^ (2 * 0 + 1) * periodCharge 0 L u.val.toFun) ^ a *
      (L ^ (2 * k + 1) * periodCharge k L u.val.toFun) ^ b =
      L ^ (2 * j + 1) * (periodCharge 0 L u.val.toFun ^ a * periodCharge k L u.val.toFun ^ b) := by
    rw [e0, Real.mul_rpow hL.le hQ0, Real.mul_rpow (pow_nonneg hL.le _) hQk, e1]
    calc L ^ a * periodCharge 0 L u.val.toFun ^ a *
          (L ^ (((2 * k + 1 : ℕ) : ℝ) * b) * periodCharge k L u.val.toFun ^ b)
        = (L ^ a * L ^ (((2 * k + 1 : ℕ) : ℝ) * b)) *
            (periodCharge 0 L u.val.toFun ^ a * periodCharge k L u.val.toFun ^ b) := by ring
      _ = _ := by rw [e2]
  rw [hrhs] at h
  exact le_of_mul_le_mul_left h (pow_pos hL _)

theorem top_mass_bound (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (k : ℕ) (hk : 1 ≤ k) :
    L ^ (-(k : ℤ)) * (periodCharge 0 L u.val.toFun) ^ (k + 1) ≤ periodCharge k L u.val.toFun := by
  have hu := smoothPeriodic_contDiff L u
  set f : ℝ → ℝ := fun x => ‖u.val.toFun x‖ with hf
  have hfc : Continuous f := hu.continuous.norm
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 L) with hμ
  have : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; simp⟩
  have hI : ∀ n : ℕ, Integrable (fun x => f x ^ (2 * n)) μ := fun n =>
    (hfc.pow _).integrableOn_Ioc
  have h := integral_even_moment_interpolation μ f hfc.aemeasurable 1 (k + 1) (by omega) (hI 1) (hI (k + 1))
  have hmu : (μ Set.univ).toReal = L := by
    rw [hμ, Measure.restrict_apply_univ]; simp [hL.le]
  have hQ0 : periodCharge 0 L u.val.toFun = ∫ x in (0 : ℝ)..L, f x ^ (2 * 1) := by
    rw [periodCharge_zero]
  have hint : ∀ n : ℕ, ∫ x, f x ^ (2 * n) ∂μ = ∫ x in (0 : ℝ)..L, f x ^ (2 * n) := fun n => by
    rw [intervalIntegral.integral_of_le hL.le]
  rw [hint, hint, hmu] at h
  have hT : ∫ x in (0 : ℝ)..L, f x ^ (2 * (k + 1)) ≤ periodCharge k L u.val.toFun := by
    have := integral_field_pow_le_periodCharge k L hL.le u.val.toFun hu
    simpa [hf, show 2 * (k + 1) = 2 * k + 2 by ring] using this
  set T := ∫ x in (0 : ℝ)..L, f x ^ (2 * (k + 1)) with hTdef
  have hT0 : 0 ≤ T := intervalIntegral.integral_nonneg hL.le fun x _ =>
    (even_two_mul (k + 1)).pow_nonneg _
  have hQ00 : 0 ≤ periodCharge 0 L u.val.toFun := periodCharge_nonneg 0 L hL.le _
  rw [← hQ0] at h
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have e1 : (1 - (((1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) = (k : ℝ) := by
    push_cast; field_simp; ring
  have e2 : (((1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) = 1 := by
    push_cast; field_simp
  have hR : (L ^ (1 - (((1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) *
      (T ^ (((1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) = L ^ k * T := by
    rw [← Real.rpow_natCast (L ^ _) (k + 1), ← Real.rpow_mul hL.le,
      ← Real.rpow_natCast (T ^ _) (k + 1), ← Real.rpow_mul hT0, e1, e2, Real.rpow_one,
      Real.rpow_natCast]
  have hpow := pow_le_pow_left₀ hQ00 h (k + 1)
  rw [mul_pow, hR] at hpow
  calc L ^ (-(k : ℤ)) * periodCharge 0 L u.val.toFun ^ (k + 1)
      ≤ L ^ (-(k : ℤ)) * (L ^ k * T) := by
        apply mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = T := by
        rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hL.ne']; simp
    _ ≤ _ := hT

theorem normalized_interp (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (j k : ℕ) (hjk : j < k) :
    periodCharge j L u.val.toFun / L ≤
      (periodCharge k L u.val.toFun / L) ^ (((j : ℝ) + 1) / ((k : ℝ) + 1)) := by
  have h1 := interp_mass_high L hL u j k hjk
  have h2 := top_mass_bound L hL u k (by omega)
  have hQ0 := periodCharge_nonneg 0 L hL.le u.val.toFun
  have hQk := periodCharge_nonneg k L hL.le u.val.toFun
  have hQj := periodCharge_nonneg j L hL.le u.val.toFun
  set Q0 := periodCharge 0 L u.val.toFun with hQ0def
  set Qk := periodCharge k L u.val.toFun with hQkdef
  set Qj := periodCharge j L u.val.toFun with hQjdef
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set a : ℝ := 1 - (j : ℝ) / k with ha
  set b : ℝ := (j : ℝ) / k with hb
  set e : ℝ := ((j : ℝ) + 1) / ((k : ℝ) + 1) with he
  have ha0 : 0 ≤ a := by
    have : (j : ℝ) / k ≤ 1 := by
      rw [div_le_one hk]; exact_mod_cast hjk.le
    rw [ha]; linarith
  have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hk.le
  have he0 : 0 < e := by rw [he]; positivity
  -- Q0^(k+1) ≤ L^k Qk
  have hYnn : 0 ≤ L ^ k * Qk := by positivity
  have h3 : Q0 ^ (k + 1) ≤ L ^ k * Qk := by
    have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hL.le k)
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hL.ne'] at this
    simpa using this
  have h4 : Q0 ≤ (L ^ k * Qk) ^ ((k : ℝ) + 1)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos hQ0 hYnn hk1]
    rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact h3
  have h5 : Q0 ^ a ≤ (L ^ k * Qk) ^ (((k : ℝ) + 1)⁻¹ * a) := by
    rw [Real.rpow_mul hYnn]
    exact Real.rpow_le_rpow hQ0 h4 ha0
  rw [Real.mul_rpow (pow_nonneg hL.le k) hQk, ← Real.rpow_natCast L k, ← Real.rpow_mul hL.le] at h5
  have hsum : ((k : ℝ) + 1)⁻¹ * a + b = e := by
    rw [ha, hb, he]; field_simp; ring
  have hLexp : (k : ℝ) * (((k : ℝ) + 1)⁻¹ * a) = 1 - e := by
    rw [ha, hb, he]; field_simp; ring
  have h6 : Qj ≤ L ^ (1 - e) * Qk ^ e := by
    calc Qj ≤ Q0 ^ a * Qk ^ b := h1
      _ ≤ (L ^ ((k : ℝ) * (((k : ℝ) + 1)⁻¹ * a)) * Qk ^ (((k : ℝ) + 1)⁻¹ * a)) * Qk ^ b :=
          mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hQk _)
      _ = L ^ (1 - e) * Qk ^ e := by
          rw [hLexp, mul_assoc, ← Real.rpow_add' hQk (by rw [hsum]; exact he0.ne'), hsum]
  rw [Real.div_rpow hQk hL.le, div_le_div_iff₀ hL (Real.rpow_pos_of_pos hL e)]
  have hLe : L ^ (1 - e) = L / L ^ e := by
    rw [Real.rpow_sub hL, Real.rpow_one]
  rw [hLe] at h6
  have hLep := Real.rpow_pos_of_pos hL e
  rw [div_mul_eq_mul_div, le_div_iff₀ hLep] at h6
  nlinarith [h6]

theorem absorption (m : ℕ) (t : Fin (m + 1) → ℝ) (ht : ∀ j, 0 ≤ t j) (k : ℕ) (hmk : m < k)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 0 < L → ∀ u : SmoothPeriodic L,
      (∑ j : Fin (m + 1), t j * periodCharge j.val L u.val.toFun) ≤
        eps * periodCharge k L u.val.toFun + C * L := by
  obtain ⟨C, hC, habs⟩ := finite_sublinear_power_absorption (Finset.univ : Finset (Fin (m + 1))) t
    (fun j => (((j : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) (fun j _ => ht j)
    (fun j _ => by positivity)
    (fun j _ => by
      have hj : (j : ℕ) < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) hmk
      rw [div_lt_one (by positivity)]
      have : ((j : ℕ) : ℝ) < k := by exact_mod_cast hj
      linarith) eps heps
  refine ⟨C, hC, fun L hL u => ?_⟩
  set x : ℝ := periodCharge k L u.val.toFun / L with hx
  have hx0 : 0 ≤ x := div_nonneg (periodCharge_nonneg k L hL.le _) hL.le
  have hs := habs x hx0
  have hle : ∀ j : Fin (m + 1), t j * periodCharge (j : ℕ) L u.val.toFun ≤
      L * (t j * x ^ ((((j : ℕ) : ℝ) + 1) / ((k : ℝ) + 1))) := by
    intro j
    have hj : (j : ℕ) < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) hmk
    have h := normalized_interp L hL u (j : ℕ) k hj
    rw [div_le_iff₀ hL] at h
    calc t j * periodCharge (j : ℕ) L u.val.toFun
        ≤ t j * (x ^ ((((j : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) * L) :=
          mul_le_mul_of_nonneg_left h (ht j)
      _ = _ := by ring
  calc (∑ j : Fin (m + 1), t j * periodCharge (j : ℕ) L u.val.toFun)
      ≤ ∑ j : Fin (m + 1), L * (t j * x ^ ((((j : ℕ) : ℝ) + 1) / ((k : ℝ) + 1))) :=
        Finset.sum_le_sum fun j _ => hle j
    _ = L * ∑ j : Fin (m + 1), t j * x ^ ((((j : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ L * (eps * x + C) := mul_le_mul_of_nonneg_left hs hL.le
    _ = eps * periodCharge k L u.val.toFun + C * L := by
        rw [hx]; field_simp

end NlsGge.Signed.CIProof

namespace NlsGge.Signed.Periodic
open NlsGge.Hierarchy.Positive

/-- Exact CP7 thm:IN-CHARGE-INTERPOLATION (statement verbatim from the approved probe). -/
theorem charge_interpolation :
    (∀ (L : ℝ), 0 < L → ∀ (u : SmoothPeriodic L) (j k : ℕ), j < k →
      periodCharge j L u.val.toFun ≤
        (periodCharge 0 L u.val.toFun) ^ (1 - (j : ℝ) / k) *
          (periodCharge k L u.val.toFun) ^ ((j : ℝ) / k) ∧
      L ^ (-(k : ℤ)) * (periodCharge 0 L u.val.toFun) ^ (k + 1) ≤
        periodCharge k L u.val.toFun ∧
      periodCharge j L u.val.toFun / L ≤
        (periodCharge k L u.val.toFun / L) ^ (((j : ℝ) + 1) / ((k : ℝ) + 1))) ∧
    (∀ (m : ℕ) (t : Fin (m + 1) → ℝ), (∀ j, 0 ≤ t j) →
      ∀ (k : ℕ), m < k → ∀ (eps : ℝ), 0 < eps →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 0 < L → ∀ u : SmoothPeriodic L,
        (∑ j : Fin (m + 1), t j * periodCharge j.val L u.val.toFun) ≤
          eps * periodCharge k L u.val.toFun + C * L) :=
  ⟨fun L hL u j k hjk => ⟨NlsGge.Signed.CIProof.interp_mass_high L hL u j k hjk,
      NlsGge.Signed.CIProof.top_mass_bound L hL u k (by omega),
      NlsGge.Signed.CIProof.normalized_interp L hL u j k hjk⟩,
    fun m t ht k hmk eps heps => NlsGge.Signed.CIProof.absorption m t ht k hmk eps heps⟩

end NlsGge.Signed.Periodic
