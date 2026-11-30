import NlsGge.Hierarchy.Positive.Coercivity
import NlsGge.InfiniteVolume.Fields.Weighted

/-!
# FP-15 generic lemma: derivatives and Parseval for a finite Fourier synthesis; `H²` bound from `Q_0 + Q_4`

For `F(x) = ∑ᵢ bᵢ exp(i ξᵢ x)` (finite, `ξᵢ = 2π mᵢ/L`, `mᵢ` distinct integers):
* `iteratedDeriv_expSum`: `F^{(k)}(x) = ∑ᵢ bᵢ (iξᵢ)^k exp(i ξᵢ x)`;
* `integral_norm_sq_expSum`: `∫₀ᴸ ‖F‖² = L ∑ᵢ ‖bᵢ‖²`.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.FourierTailSobolev

open MeasureTheory NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive
open scoped ContDiff

/-- `∑ᵢ bᵢ exp(i ξᵢ x)`. -/
def expSum {ι : Type*} [Fintype ι] (b : ι → ℂ) (ξ : ι → ℝ) (x : ℝ) : ℂ :=
  ∑ i, b i * Complex.exp (((ξ i * x : ℝ) : ℂ) * Complex.I)

theorem hasDerivAt_expSum {ι : Type*} [Fintype ι] (b : ι → ℂ) (ξ : ι → ℝ) (x : ℝ) :
    HasDerivAt (expSum b ξ) (expSum (fun i => b i * (Complex.I * (ξ i : ℂ))) ξ x) x := by
  unfold expSum
  have h : ∀ i ∈ (Finset.univ : Finset ι), HasDerivAt
      (fun x : ℝ => b i * Complex.exp (((ξ i * x : ℝ) : ℂ) * Complex.I))
      (b i * (Complex.I * (ξ i : ℂ)) * Complex.exp (((ξ i * x : ℝ) : ℂ) * Complex.I)) x := by
    intro i _
    have h1 : HasDerivAt (fun x : ℝ => ((ξ i * x : ℝ) : ℂ) * Complex.I) ((ξ i : ℂ) * Complex.I) x := by
      have := ((hasDerivAt_id x).const_mul (ξ i)).ofReal_comp.mul_const Complex.I
      simpa using this
    have h2 := (h1.cexp).const_mul (b i)
    convert h2 using 1
    ring
  have := HasDerivAt.sum h
  convert this using 1
  funext y; simp

theorem iteratedDeriv_expSum {ι : Type*} [Fintype ι] (b : ι → ℂ) (ξ : ι → ℝ) (k : ℕ) :
    iteratedDeriv k (expSum b ξ) = expSum (fun i => b i * (Complex.I * (ξ i : ℂ)) ^ k) ξ := by
  induction k with
  | zero => simp [expSum]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have := (hasDerivAt_expSum (fun i => b i * (Complex.I * (ξ i : ℂ)) ^ k) ξ x).deriv
    rw [this]
    congr 1
    funext i
    rw [pow_succ]; ring

theorem contDiff_expSum {ι : Type*} [Fintype ι] (b : ι → ℂ) (ξ : ι → ℝ) :
    ContDiff ℝ ∞ (expSum b ξ) := by
  unfold expSum
  refine ContDiff.sum fun i _ => contDiff_const.mul ?_
  exact (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const))


theorem exp_eq_form (ξ x : ℝ) :
    Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) = Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  congr 1; push_cast; ring

theorem conj_exp_form (ξ x : ℝ) :
    (starRingEnd ℂ) (Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(Complex.I * (ξ : ℂ) * (x : ℂ))) := by
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]; ring

/-- Parseval on one period for a finite exponential sum with distinct integer modes. -/
theorem integral_norm_sq_expSum {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℝ) (hL : 0 < L)
    (m : ι → ℤ) (hm : Function.Injective m) (b : ι → ℂ) :
    ∫ x in (0 : ℝ)..L, ‖expSum b (fun i => freq L (m i)) x‖ ^ 2 = L * ∑ i, ‖b i‖ ^ 2 := by
  set ξ : ι → ℝ := fun i => freq L (m i) with hξ
  have hpt : ∀ x : ℝ, (((‖expSum b ξ x‖ ^ 2 : ℝ)) : ℂ) = ∑ i, ∑ j, (b i * (starRingEnd ℂ) (b j)) *
      (Complex.exp (Complex.I * (freq L (m i) : ℂ) * (x : ℂ)) *
        Complex.exp (-(Complex.I * (freq L (m j) : ℂ) * (x : ℂ)))) := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold expSum
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, conj_exp_form, exp_eq_form]
    ring
  have hcont : ∀ i j : ι, Continuous (fun x : ℝ => (b i * (starRingEnd ℂ) (b j)) *
      (Complex.exp (Complex.I * (freq L (m i) : ℂ) * (x : ℂ)) *
        Complex.exp (-(Complex.I * (freq L (m j) : ℂ) * (x : ℂ))))) := fun i j => by fun_prop
  have hC : (((∫ x in (0 : ℝ)..L, ‖expSum b ξ x‖ ^ 2 : ℝ)) : ℂ) = ((L * ∑ i, ‖b i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finset_sum (fun i _ => ?_)]
    · simp_rw [intervalIntegral.integral_finset_sum (fun j _ => (hcont _ j).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_mode_orth hL]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [Complex.mul_conj']
        ring
      · intro j _ hji
        have : m i ≠ m j := fun h => hji (hm h).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ i) h
    · exact (continuous_finset_sum _ fun j _ => hcont i j).intervalIntegrable _ _
  exact_mod_cast hC


/-- The physical Fourier synthesis `u(x) = L^{-1/2} ∑ᵢ zᵢ e^{i ξ_{mᵢ} x}`, `ξ_n = 2πn/L`, over the modes `mᵢ = i - N`. -/
def synth (L : ℝ) (N : ℕ) (z : Fin (2 * N + 1) → ℂ) : ℝ → ℂ :=
  expSum (fun i => (Real.sqrt L : ℂ)⁻¹ * z i) (fun i : Fin (2 * N + 1) => freq L ((i.val : ℤ) - (N : ℤ)))

theorem periodic_synth (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Fin (2 * N + 1) → ℂ) :
    Function.Periodic (synth L N z) L := by
  intro x
  unfold synth expSum
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [show (((freq L ((i.val : ℤ) - N) * (x + L) : ℝ) : ℂ) * Complex.I) =
      ((freq L ((i.val : ℤ) - N) * x : ℝ) : ℂ) * Complex.I +
        (((i.val : ℤ) - N : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
    have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    unfold freq; push_cast; field_simp]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `∑ (1+ξ²)²|zᵢ|² ≤ C (Q_0 + Q_4)(synth)` with `C` independent of `L`, `N`, `z`. -/
theorem sobolev_two_le_charges :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 0 < L → ∀ (N : ℕ) (z : Fin (2 * N + 1) → ℂ),
      ∑ i : Fin (2 * N + 1), (1 + (freq L ((i.val : ℤ) - (N : ℤ))) ^ 2) ^ 2 * ‖z i‖ ^ 2 ≤
        C * (periodCharge 0 L (synth L N z) + periodCharge 2 L (synth L N z)) := by
  obtain ⟨K, hK⟩ := NlsGge.Hierarchy.Positive.fixed_charge_coercivity 2
  refine ⟨2 + 2 * |K|, by positivity, fun L hL N z => ?_⟩
  set u := synth L N z with hu
  have hsm : ContDiff ℝ ∞ u := contDiff_expSum _ _
  have hper : Function.Periodic u L := periodic_synth L hL N z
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
    rw [NlsGge.Hierarchy.Positive.periodCharge_zero]
    have := integral_norm_sq_expSum L hL (fun i : Fin (2 * N + 1) => ((i.val : ℤ) - (N : ℤ))) hinj
      (fun i => (Real.sqrt L : ℂ)⁻¹ * z i)
    simp only [hnorm] at this
    rw [hu]; unfold synth; rw [this, ← Finset.sum_div, mul_div_cancel₀ _ hL.ne']
  have hD2 : (∫ x in (0 : ℝ)..L, ‖iteratedDeriv 2 u x‖ ^ 2) =
      ∑ i : Fin (2 * N + 1), (freq L ((i.val : ℤ) - (N : ℤ))) ^ 4 * ‖z i‖ ^ 2 := by
    have hd := iteratedDeriv_expSum (fun i : Fin (2 * N + 1) => (Real.sqrt L : ℂ)⁻¹ * z i)
      (fun i : Fin (2 * N + 1) => freq L ((i.val : ℤ) - (N : ℤ))) 2
    have hP := integral_norm_sq_expSum L hL (fun i : Fin (2 * N + 1) => ((i.val : ℤ) - (N : ℤ))) hinj
      (fun i => (Real.sqrt L : ℂ)⁻¹ * z i * (Complex.I * (freq L ((i.val : ℤ) - (N : ℤ)) : ℂ)) ^ 2)
    have hn2 : ∀ i : Fin (2 * N + 1), ‖(Real.sqrt L : ℂ)⁻¹ * z i *
        (Complex.I * (freq L ((i.val : ℤ) - (N : ℤ)) : ℂ)) ^ 2‖ ^ 2 =
        (freq L ((i.val : ℤ) - (N : ℤ))) ^ 4 * (‖z i‖ ^ 2 / L) := by
      intro i
      rw [norm_mul, mul_pow, hnorm, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have : (|freq L ((i.val : ℤ) - (N : ℤ))| ^ 2) ^ 2 = (freq L ((i.val : ℤ) - (N : ℤ))) ^ 4 := by
        rw [sq_abs]; ring
      rw [← this]; ring
    simp only [hn2] at hP
    rw [hu]; unfold synth; rw [hd]
    rw [hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hcoer := hK.2 L u hL hsm hper
  have hI6 : 0 ≤ ∫ x in (0 : ℝ)..L, ‖u x‖ ^ (2 * 2 + 2) :=
    intervalIntegral.integral_nonneg hL.le fun x _ => by positivity
  have hQ4 := periodCharge_nonneg 2 L hL.le u
  have hQ0 := periodCharge_nonneg 0 L hL.le u
  have hpt : ∀ i : Fin (2 * N + 1), (1 + (freq L ((i.val : ℤ) - (N : ℤ))) ^ 2) ^ 2 * ‖z i‖ ^ 2 ≤
      2 * ‖z i‖ ^ 2 + 2 * ((freq L ((i.val : ℤ) - (N : ℤ))) ^ 4 * ‖z i‖ ^ 2) := by
    intro i
    nlinarith [sq_nonneg (1 - (freq L ((i.val : ℤ) - (N : ℤ))) ^ 2), sq_nonneg ‖z i‖]
  calc ∑ i : Fin (2 * N + 1), (1 + (freq L ((i.val : ℤ) - (N : ℤ))) ^ 2) ^ 2 * ‖z i‖ ^ 2
      ≤ ∑ i : Fin (2 * N + 1), (2 * ‖z i‖ ^ 2 + 2 * ((freq L ((i.val : ℤ) - (N : ℤ))) ^ 4 * ‖z i‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = 2 * periodCharge 0 L u + 2 * ∫ x in (0 : ℝ)..L, ‖iteratedDeriv 2 u x‖ ^ 2 := by
        rw [hP0, hD2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 + 2 * |K|) * (periodCharge 0 L u + periodCharge 2 L u) := by
        have h1 : ∫ x in (0 : ℝ)..L, ‖iteratedDeriv 2 u x‖ ^ 2 ≤ K * periodCharge 2 L u := by
          linarith
        have h2 : K * periodCharge 2 L u ≤ |K| * periodCharge 2 L u :=
          mul_le_mul_of_nonneg_right (le_abs_self K) hQ4
        nlinarith [abs_nonneg K, mul_nonneg (abs_nonneg K) hQ0]

end NlsGge.Signed.FourierTailSobolev
