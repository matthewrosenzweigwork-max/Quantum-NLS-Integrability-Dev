import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002SectorFourier
import Mathlib.Analysis.PSeries

/-! LLFP-A-002, sector core (part 1): regularity bookkeeping for `H²(0,L)` representatives,
Parseval packages, the reflection `r ↦ e^{iKr} g(L-r)` that encodes bosonic symmetry in a
total-momentum sector, and the Fourier coefficients of the free sector Laplacian. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set intervalIntegral
open scoped Real

namespace LiebLiniger.FixedPeriod.A002

variable {L : ℝ}

/-- In coordinates `(x₁, r = x₂ − x₁)` and total momentum index `M`, `-(∂₁²+∂₂²)` acts on
`e^{iK x₁} β(r)` (`K = 2πM/L`) as `-2β'' + 2iK β' + K² β`. -/
def lap (L : ℝ) (M : ℤ) (β s h : ℝ → ℂ) (r : ℝ) : ℂ :=
  -2 * h r + (2 * Complex.I * (freq L M : ℂ)) * s r + ((freq L M : ℂ) ^ 2) * β r

/-- Reflection encoding `ψ(x₁,x₂) = ψ(x₂,x₁)` in the sector `M`. -/
def refl (L : ℝ) (M : ℤ) (g : ℝ → ℂ) (r : ℝ) : ℂ := emode L M r * g (L - r)

theorem freq_sub (m n : ℤ) : freq L (m - n) = freq L m - freq L n := by
  unfold freq; push_cast; ring

theorem memLp_two_of_continuousOn (hL : 0 < L) {g : ℝ → ℂ} (hc : ContinuousOn g (Icc 0 L)) :
    MemLp g 2 (volume.restrict (Ioc 0 L)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine MemLp.of_bound ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

namespace IsH2Rep
variable {β s h : ℝ → ℂ}

theorem h_int (hL : 0 < L) (H : IsH2Rep L β s h) : IntervalIntegrable h volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
  exact H.memLp.integrable (by norm_num)

theorem s_cont (hL : 0 < L) (H : IsH2Rep L β s h) : ContinuousOn s (Icc 0 L) := by
  have hI : IntegrableOn h (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp (H.h_int hL)
  have := (continuousOn_const (c := s 0)).add (continuousOn_primitive_interval hI)
  rw [uIcc_of_le hL.le] at this
  exact this.congr H.prim'

theorem s_int (hL : 0 < L) (H : IsH2Rep L β s h) : IntervalIntegrable s volume 0 L :=
  (H.s_cont hL).intervalIntegrable_of_Icc hL.le

theorem β_cont (hL : 0 < L) (H : IsH2Rep L β s h) : ContinuousOn β (Icc 0 L) := by
  have hI : IntegrableOn s (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp (H.s_int hL)
  have := (continuousOn_const (c := β 0)).add (continuousOn_primitive_interval hI)
  rw [uIcc_of_le hL.le] at this
  exact this.congr H.prim

theorem β_int (hL : 0 < L) (H : IsH2Rep L β s h) : IntervalIntegrable β volume 0 L :=
  (H.β_cont hL).intervalIntegrable_of_Icc hL.le

end IsH2Rep

theorem sc_add {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 L)
    (hg : IntervalIntegrable g volume 0 L) (n : ℤ) :
    sc L (fun r => f r + g r) n = sc L f n + sc L g n := by
  unfold sc
  have h1 : IntervalIntegrable (fun r => emode L (-n) r * f r) volume 0 L :=
    hf.continuousOn_mul (emode_continuous _).continuousOn
  have h2 : IntervalIntegrable (fun r => emode L (-n) r * g r) volume 0 L :=
    hg.continuousOn_mul (emode_continuous _).continuousOn
  simp only [mul_add]
  rw [intervalIntegral.integral_add h1 h2, mul_add]

theorem sc_sub {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 L)
    (hg : IntervalIntegrable g volume 0 L) (n : ℤ) :
    sc L (fun r => f r - g r) n = sc L f n - sc L g n := by
  unfold sc
  have h1 : IntervalIntegrable (fun r => emode L (-n) r * f r) volume 0 L :=
    hf.continuousOn_mul (emode_continuous _).continuousOn
  have h2 : IntervalIntegrable (fun r => emode L (-n) r * g r) volume 0 L :=
    hg.continuousOn_mul (emode_continuous _).continuousOn
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub h1 h2, mul_sub]

theorem sc_const_mul (a : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    sc L (fun r => a * f r) n = a * sc L f n := by
  unfold sc
  have : ∀ r, emode L (-n) r * (a * f r) = a * (emode L (-n) r * f r) := fun r => by ring
  simp only [this, intervalIntegral.integral_const_mul]
  ring

theorem sc_s (hL : 0 < L) {β s h : ℝ → ℂ} (H : IsH2Rep L β s h) (hb : β L = β 0) (n : ℤ) :
    sc L s n = Complex.I * (freq L n : ℂ) * sc L β n := by
  have := sc_primitive hL (H.s_int hL) H.prim n
  rwa [hb, sub_self, zero_div, zero_add] at this

theorem sc_h (hL : 0 < L) {β s h : ℝ → ℂ} (H : IsH2Rep L β s h) (hb : β L = β 0) (n : ℤ) :
    sc L h n = (s L - s 0) / L - (freq L n : ℂ) ^ 2 * sc L β n := by
  have := sc_primitive hL (H.h_int hL) H.prim' n
  rw [this, sc_s hL H hb]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ((freq L n : ℂ) ^ 2 * sc L β n) * hI

theorem sc_lap (hL : 0 < L) {β s h : ℝ → ℂ} (H : IsH2Rep L β s h) (hb : β L = β 0) (M n : ℤ) :
    sc L (lap L M β s h) n =
      (((freq L M - freq L n) ^ 2 + (freq L n) ^ 2 : ℝ) : ℂ) * sc L β n -
        2 * ((s L - s 0) / L) := by
  have hs := H.s_int hL
  have hh := H.h_int hL
  have hβ := H.β_int hL
  have hA : sc L (fun r => -2 * h r + (2 * Complex.I * (freq L M : ℂ)) * s r) n =
      -2 * sc L h n + (2 * Complex.I * (freq L M : ℂ)) * sc L s n := by
    rw [sc_add (hh.const_mul _) (hs.const_mul _), sc_const_mul, sc_const_mul]
  have hB : sc L (lap L M β s h) n =
      (-2 * sc L h n + (2 * Complex.I * (freq L M : ℂ)) * sc L s n) +
        ((freq L M : ℂ) ^ 2) * sc L β n := by
    have e1 : lap L M β s h = fun r => (-2 * h r + (2 * Complex.I * (freq L M : ℂ)) * s r) +
        ((freq L M : ℂ) ^ 2) * β r := rfl
    rw [e1, sc_add ((hh.const_mul _).add (hs.const_mul _)) (hβ.const_mul _), hA,
      sc_const_mul]
  rw [hB, sc_h hL H hb, sc_s hL H hb]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination (2 * (freq L M : ℂ) * (freq L n : ℂ) * sc L β n) * hI

theorem emode_reflect (hL : L ≠ 0) (m : ℤ) (u : ℝ) : emode L m (L - u) = emode L (-m) u := by
  unfold emode
  have : ((freq L m * (L - u) : ℝ) : ℂ) * Complex.I =
      (m : ℂ) * (2 * Real.pi * Complex.I) + ((freq L (-m) * u : ℝ) : ℂ) * Complex.I := by
    unfold freq
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
    push_cast
    field_simp
    ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem sc_refl (hL : 0 < L) (M : ℤ) (g : ℝ → ℂ) (n : ℤ) :
    sc L (refl L M g) n = sc L g (M - n) := by
  unfold sc refl
  congr 1
  have hpt : ∀ r : ℝ, emode L (-n) r * (emode L M r * g (L - r)) =
      (fun u => emode L (-(M - n)) u * g u) (L - r) := by
    intro r
    simp only
    rw [emode_reflect hL.ne', neg_neg, ← mul_assoc, emode_mul]
    congr 2
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_comp_sub_left (fun u => emode L (-(M - n)) u * g u) L]
  simp

theorem eq_zero_of_sc_eq_zero (hL : 0 < L) {g : ℝ → ℂ} (hc : ContinuousOn g (Icc 0 L))
    (h0 : ∀ n, sc L g n = 0) : ∀ x ∈ Icc 0 L, g x = 0 := by
  have hP := sc_hasSum_sq hL (memLp_two_of_continuousOn hL hc)
  simp only [h0, norm_zero] at hP
  have hz : HasSum (fun _ : ℤ => ((0 : ℝ) ^ 2)) (0 : ℝ) := by simpa using hasSum_zero
  have h1 : L⁻¹ * ∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2 = 0 := hP.unique hz
  have h2 : ∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (inv_ne_zero hL.ne')
    · exact h
  have hcn : ContinuousOn (fun x => ‖g x‖ ^ 2) (Icc 0 L) := hc.norm.pow 2
  have hint : IntervalIntegrable (fun x => ‖g x‖ ^ 2) volume 0 L :=
    hcn.intervalIntegrable_of_Icc hL.le
  have h3 := (integral_eq_zero_iff_of_le_of_nonneg_ae hL.le
    (Filter.Eventually.of_forall fun x => by positivity) hint).mp h2
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h3
  have h4 := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hL.ne h3 hcn
    (continuousOn_const (c := (0 : ℝ)) |>.congr (fun _ _ => rfl) : ContinuousOn (0 : ℝ → ℝ) (Icc 0 L))
  intro x hx
  have := h4 hx
  simpa using this

/-- Bosonic symmetry in the sector: the endpoint derivatives satisfy `s(0)+s(L) = iKβ(0)`. -/
theorem sym_endpoint (hL : 0 < L) {M : ℤ} {β s h : ℝ → ℂ} (H : IsH2Rep L β s h)
    (hb : β L = β 0) (hsym : ∀ n, sc L β (M - n) = sc L β n) :
    s 0 + s L = Complex.I * (freq L M : ℂ) * β 0 := by
  have hsi := H.s_int hL
  have hβi := H.β_int hL
  have hrc : ContinuousOn (refl L M s) (Icc 0 L) := by
    unfold refl
    refine ((emode_continuous M).continuousOn).mul ?_
    refine (H.s_cont hL).comp (continuous_const.sub continuous_id).continuousOn ?_
    intro r hr
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hri : IntervalIntegrable (refl L M s) volume 0 L := hrc.intervalIntegrable_of_Icc hL.le
  have hGi : IntervalIntegrable (fun r => Complex.I * (freq L M : ℂ) * β r - refl L M s r)
      volume 0 L := (hβi.const_mul _).sub hri
  have hD : ∀ n, sc L (fun r => s r - (Complex.I * (freq L M : ℂ) * β r - refl L M s r)) n = 0 := by
    intro n
    rw [sc_sub hsi hGi, sc_sub (hβi.const_mul _) hri, sc_const_mul, sc_refl hL, sc_s hL H hb,
      sc_s hL H hb, hsym n, freq_sub]
    push_cast
    ring
  have hDc : ContinuousOn
      (fun r => s r - (Complex.I * (freq L M : ℂ) * β r - refl L M s r)) (Icc 0 L) :=
    (H.s_cont hL).sub ((continuousOn_const.mul (H.β_cont hL)).sub hrc)
  have := eq_zero_of_sc_eq_zero hL hDc hD 0 ⟨le_rfl, hL.le⟩
  simp only [refl, emode_at_zero, one_mul, sub_zero] at this
  linear_combination this

theorem summable_inv_freq_sq (hL : 0 < L) : Summable fun n : ℤ => ((freq L n) ^ 2)⁻¹ := by
  have h := (Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)
  refine (h.mul_left ((L / (2 * Real.pi)) ^ 2)).congr fun n => ?_
  unfold freq
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp

theorem summable_norm_of_freq (hL : 0 < L) {c : ℤ → ℂ}
    (h : Summable fun n => (freq L n) ^ 2 * ‖c n‖ ^ 2) : Summable fun n => ‖c n‖ := by
  have hb : Summable fun n : ℤ => (1 / 2 : ℝ) * ((freq L n) ^ 2 * ‖c n‖ ^ 2 + ((freq L n) ^ 2)⁻¹) :=
    (h.add (summable_inv_freq_sq hL)).mul_left _
  refine Summable.of_norm_bounded_eventually hb ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  have hk : freq L n ≠ 0 := by
    unfold freq
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hk2 : 0 < (freq L n) ^ 2 := by positivity
  have key : (1 / 2 : ℝ) * ((freq L n) ^ 2 * ‖c n‖ ^ 2 + ((freq L n) ^ 2)⁻¹) - ‖c n‖ =
      (1 / 2 : ℝ) * ((freq L n) ^ 2)⁻¹ * ((freq L n) ^ 2 * ‖c n‖ - 1) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ (1 / 2 : ℝ) * ((freq L n) ^ 2)⁻¹ * ((freq L n) ^ 2 * ‖c n‖ - 1) ^ 2 := by positivity
  linarith

end LiebLiniger.FixedPeriod.A002
