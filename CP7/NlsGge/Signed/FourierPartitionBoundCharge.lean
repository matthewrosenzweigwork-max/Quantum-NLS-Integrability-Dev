import NlsGge.Signed.FourierLowChargeTailsSobolev
import NlsGge.Signed.ChargeInterpolationProofFinal
import NlsGge.Signed.PeriodicGaussian

/-!
# FP-13 generic part: `Q_{2k}(P_N u) ≥ c ‖P_N u‖_{H¹}^{k+1}` for `‖P_N u‖_{H¹} ≥ 1`

(spec: "spectral Jensen gives `Q_{2k} ≥ Q_2^k/Q_0^{k-1} ≥ Q_2^{(k+1)/2}`; `Q_2 ≥ ‖u'‖² + Q_0²`; so for `‖u‖_{H¹} ≥ 1`,
`Q_{2k} ≥ c_k ‖u‖_{H¹}^{k+1}`" — here via the charge interpolation at period `L`, the constant depends on `L`.)
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.FourierPartitionCharge

open MeasureTheory NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed.FourierTailSobolev
open NlsGge.Signed.Periodic
open scoped ContDiff

/-- The synthesis as a smooth `L`-periodic field. -/
def synthSmooth (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Fin (2 * N + 1) → ℂ) : SmoothPeriodic L :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff (synth L N z) (contDiff_expSum _ _),
    periodic_synth L hL N z⟩

/-- `‖P_N u‖²_{H¹} = ∑ (1+ξ²)|z_i|²`. -/
def h1sq (L : ℝ) (N : ℕ) (z : Fin (2 * N + 1) → ℂ) : ℝ :=
  ∑ i : Fin (2 * N + 1), (1 + (freq L ((i.val : ℤ) - (N : ℤ))) ^ 2) * ‖z i‖ ^ 2

theorem charge_two_lower (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Fin (2 * N + 1) → ℂ) :
    ∑ i : Fin (2 * N + 1), (freq L ((i.val : ℤ) - (N : ℤ))) ^ 2 * ‖z i‖ ^ 2 +
        (∑ i : Fin (2 * N + 1), ‖z i‖ ^ 2) ^ 2 / L ≤
      periodCharge 1 L (synth L N z) := by
  set u := synth L N z with hu
  have hsm : ContDiff ℝ ∞ u := contDiff_expSum _ _
  have hinj : Function.Injective (fun i : Fin (2 * N + 1) => ((i.val : ℤ) - (N : ℤ))) := by
    intro i j h
    apply Fin.ext
    have := h
    simp only at this
    omega
  have hs : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL.le
  have hnorm : ∀ i : Fin (2 * N + 1), ‖(Real.sqrt L : ℂ)⁻¹ * z i‖ ^ 2 = ‖z i‖ ^ 2 / L := by
    intro i
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      inv_pow, hs]
    ring
  have hP0 : periodCharge 0 L u = ∑ i, ‖z i‖ ^ 2 := by
    rw [periodCharge_zero]
    have := integral_norm_sq_expSum L hL (fun i : Fin (2 * N + 1) => ((i.val : ℤ) - (N : ℤ))) hinj
      (fun i => (Real.sqrt L : ℂ)⁻¹ * z i)
    simp only [hnorm] at this
    rw [hu]; unfold synth; rw [this, ← Finset.sum_div, mul_div_cancel₀ _ hL.ne']
  have hD1 : (∫ x in (0 : ℝ)..L, ‖deriv u x‖ ^ 2) =
      ∑ i : Fin (2 * N + 1), (freq L ((i.val : ℤ) - (N : ℤ))) ^ 2 * ‖z i‖ ^ 2 := by
    have hd := iteratedDeriv_expSum (fun i : Fin (2 * N + 1) => (Real.sqrt L : ℂ)⁻¹ * z i)
      (fun i : Fin (2 * N + 1) => freq L ((i.val : ℤ) - (N : ℤ))) 1
    have hP := integral_norm_sq_expSum L hL (fun i : Fin (2 * N + 1) => ((i.val : ℤ) - (N : ℤ))) hinj
      (fun i => (Real.sqrt L : ℂ)⁻¹ * z i * (Complex.I * (freq L ((i.val : ℤ) - (N : ℤ)) : ℂ)) ^ 1)
    have hn1 : ∀ i : Fin (2 * N + 1), ‖(Real.sqrt L : ℂ)⁻¹ * z i *
        (Complex.I * (freq L ((i.val : ℤ) - (N : ℤ)) : ℂ)) ^ 1‖ ^ 2 =
        (freq L ((i.val : ℤ) - (N : ℤ))) ^ 2 * (‖z i‖ ^ 2 / L) := by
      intro i
      rw [pow_one, norm_mul, mul_pow, hnorm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      ring
    simp only [hn1] at hP
    have hder : deriv u = expSum (fun i => (Real.sqrt L : ℂ)⁻¹ * z i * (Complex.I * (freq L ((i.val : ℤ) - (N : ℤ)) : ℂ)) ^ 1)
        (fun i : Fin (2 * N + 1) => freq L ((i.val : ℤ) - (N : ℤ))) := by
      rw [← iteratedDeriv_one, hu]; unfold synth; rw [hd]
    rw [hder, hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hf4 : (∑ i, ‖z i‖ ^ 2) ^ 2 / L ≤ ∫ x in (0 : ℝ)..L, ‖u x‖ ^ 4 := by
    set f : ℝ → ℝ := fun x => ‖u x‖ with hf
    have hfc : Continuous f := hsm.continuous.norm
    set μ : Measure ℝ := volume.restrict (Set.Ioc 0 L) with hμ
    have : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; simp⟩
    have hI : ∀ n : ℕ, Integrable (fun x => f x ^ (2 * n)) μ := fun n =>
      (hfc.pow _).integrableOn_Ioc
    have h := NlsGge.Signed.CIProof.integral_even_moment_interpolation μ f hfc.aemeasurable 1 2
      (by omega) (hI 1) (hI 2)
    have hmu : (μ Set.univ).toReal = L := by
      rw [hμ, Measure.restrict_apply_univ]; simp [hL.le]
    have hint : ∀ n : ℕ, ∫ x, f x ^ (2 * n) ∂μ = ∫ x in (0 : ℝ)..L, f x ^ (2 * n) := fun n => by
      rw [intervalIntegral.integral_of_le hL.le]
    rw [hint, hint, hmu] at h
    have hQ0 : ∑ i, ‖z i‖ ^ 2 = ∫ x in (0 : ℝ)..L, f x ^ (2 * 1) := by
      rw [← hP0, periodCharge_zero]
    have hB0 : 0 ≤ ∫ x in (0 : ℝ)..L, f x ^ (2 * 2) :=
      intervalIntegral.integral_nonneg hL.le fun x _ => (even_two_mul 2).pow_nonneg _
    have hA0 : 0 ≤ ∫ x in (0 : ℝ)..L, f x ^ (2 * 1) :=
      intervalIntegral.integral_nonneg hL.le fun x _ => (even_two_mul 1).pow_nonneg _
    have hsq := pow_le_pow_left₀ hA0 h 2
    rw [mul_pow, ← Real.rpow_natCast (L ^ _) 2, ← Real.rpow_natCast ((∫ x in (0 : ℝ)..L, f x ^ (2 * 2)) ^ _) 2,
      ← Real.rpow_mul hL.le, ← Real.rpow_mul hB0] at hsq
    have e1 : (1 - ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ) = 1 := by norm_num
    have e2 : (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [e1, e2, Real.rpow_one, Real.rpow_one] at hsq
    rw [hQ0, div_le_iff₀ hL]
    have : ∫ x in (0 : ℝ)..L, f x ^ (2 * 2) = ∫ x in (0 : ℝ)..L, ‖u x‖ ^ 4 := rfl
    rw [← this]
    nlinarith [hsq]
  rw [periodCharge_one, intervalIntegral.integral_add, hD1]
  · rw [hP0] at *
    linarith
  · exact ((hsm.continuous_deriv (by exact_mod_cast le_top)).norm.pow 2).intervalIntegrable 0 L
  · exact (hsm.continuous.norm.pow 4).intervalIntegrable 0 L

theorem charge_k_lower_h1 (L : ℝ) (hL : 0 < L) (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (z : Fin (2 * N + 1) → ℂ), 1 ≤ h1sq L N z →
      c * (h1sq L N z) ^ (((k : ℝ) + 1) / 2) ≤ periodCharge k L (synth L N z) := by
  set c1 : ℝ := min (1 / 2) (1 / (2 * L)) with hc1
  have hc10 : 0 < c1 := by positivity
  set e : ℝ := ((k : ℝ) + 1) / 2 with he
  have he0 : 0 ≤ e := by positivity
  refine ⟨L * (c1 / L) ^ e, by positivity, fun N z hh => ?_⟩
  set u := synth L N z with hu
  set sm := synthSmooth L hL N z with hsm
  have hQ2 := charge_two_lower L hL N z
  have hQ0 : 0 ≤ ∑ i : Fin (2 * N + 1), ‖z i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have hD : 0 ≤ ∑ i : Fin (2 * N + 1), (freq L ((i.val : ℤ) - (N : ℤ))) ^ 2 * ‖z i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  have hh' : h1sq L N z = (∑ i : Fin (2 * N + 1), ‖z i‖ ^ 2) +
      ∑ i : Fin (2 * N + 1), (freq L ((i.val : ℤ) - (N : ℤ))) ^ 2 * ‖z i‖ ^ 2 := by
    unfold h1sq; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  set x := ∑ i : Fin (2 * N + 1), ‖z i‖ ^ 2 with hx
  set D := ∑ i : Fin (2 * N + 1), (freq L ((i.val : ℤ) - (N : ℤ))) ^ 2 * ‖z i‖ ^ 2 with hDdef
  have hQ2h : c1 * h1sq L N z ≤ periodCharge 1 L u := by
    refine le_trans ?_ hQ2
    rw [hh']
    have hc1a : c1 ≤ 1 / 2 := min_le_left _ _
    have hc1b : c1 ≤ 1 / (2 * L) := min_le_right _ _
    rcases le_or_gt (1 / 2) x with hx2 | hx2
    · have h1 : x ^ 2 / L ≥ x / (2 * L) := by
        rw [ge_iff_le, div_le_div_iff₀ (by positivity) hL]
        nlinarith [mul_nonneg (mul_nonneg hQ0 hL.le) (by linarith : 0 ≤ 2 * x - 1)]
      have h2 : c1 * x ≤ x / (2 * L) := by
        calc c1 * x ≤ (1 / (2 * L)) * x := mul_le_mul_of_nonneg_right hc1b hQ0
          _ = x / (2 * L) := by ring
      nlinarith
    · have hD2 : 1 / 2 ≤ D := by
        have : 1 ≤ x + D := by rw [← hh']; exact hh
        linarith
      have : 0 ≤ x ^ 2 / L := by positivity
      nlinarith
  have hQk : L * (periodCharge 1 L u / L) ^ e ≤ periodCharge k L u := by
    rcases Nat.lt_or_ge 1 k with h | h
    · have hn : periodCharge 1 L u / L ≤
          (periodCharge k L u / L) ^ ((((1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) :=
        NlsGge.Signed.CIProof.normalized_interp L hL sm 1 k h
      have hQ1 : 0 ≤ periodCharge 1 L u := periodCharge_nonneg 1 L hL.le _
      have hQk0 : 0 ≤ periodCharge k L u / L := div_nonneg (periodCharge_nonneg k L hL.le _) hL.le
      have hexp : (((1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) * e = 1 := by
        rw [he]; push_cast; field_simp; ring
      have := Real.rpow_le_rpow (div_nonneg hQ1 hL.le) hn he0
      rw [← Real.rpow_mul hQk0, hexp, Real.rpow_one] at this
      have hq : periodCharge k L u = L * (periodCharge k L u / L) := by field_simp
      calc L * (periodCharge 1 L u / L) ^ e ≤ L * (periodCharge k L u / L) :=
            mul_le_mul_of_nonneg_left this hL.le
        _ = periodCharge k L u := by rw [← hq]
    · have hk1 : k = 1 := by omega
      subst hk1
      have : e = 1 := by rw [he]; norm_num
      rw [this, Real.rpow_one]
      field_simp
      exact le_rfl
  calc L * (c1 / L) ^ e * h1sq L N z ^ e = L * ((c1 * h1sq L N z) / L) ^ e := by
        rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
        congr 2
        rw [div_mul_eq_mul_div]
    _ ≤ L * (periodCharge 1 L u / L) ^ e := by
        apply mul_le_mul_of_nonneg_left _ hL.le
        exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hQ2h hL.le) he0
    _ ≤ periodCharge k L u := hQk

end NlsGge.Signed.FourierPartitionCharge
