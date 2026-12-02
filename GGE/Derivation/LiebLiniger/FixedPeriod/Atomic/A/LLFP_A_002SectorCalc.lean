import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! LLFP-A-002, sector calculus.  One-dimensional relative-coordinate tools:
the character `e^{i k_n r}`, the normalised Fourier coefficient `sc` on `[0,L]`, the
`H²(0,L)` representation `IsH2Rep` by iterated absolutely continuous primitives, and
the integration-by-parts identity for primitives (proved by Fubini, not assumed). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set intervalIntegral
open scoped Real

namespace LiebLiniger.FixedPeriod.A002

/-- The physical frequency `k_n = 2πn/L`. -/
def freq (L : ℝ) (n : ℤ) : ℝ := 2 * π * n / L

/-- The character `r ↦ e^{i k_n r}` on the relative coordinate. -/
def emode (L : ℝ) (n : ℤ) (r : ℝ) : ℂ := Complex.exp (((freq L n * r : ℝ) : ℂ) * Complex.I)

/-- Normalised Fourier coefficient on `[0,L]`: `(1/L) ∫_0^L e^{-i k_n r} β(r) dr`. -/
def sc (L : ℝ) (β : ℝ → ℂ) (n : ℤ) : ℂ :=
  (1 / (L : ℂ)) * ∫ r in (0 : ℝ)..L, emode L (-n) r * β r

/-- `β` is an `H²(0,L)` function with first and second derivative representatives `s`, `h`:
`β = β(0) + ∫ s`, `s = s(0) + ∫ h` on `[0,L]`, and `h ∈ L²(0,L)`.  Equivalently
`β ∈ C¹[0,L]`, `β'=s` absolutely continuous, `β''=h∈L²`. -/
structure IsH2Rep (L : ℝ) (β s h : ℝ → ℂ) : Prop where
  prim : ∀ x ∈ Icc (0 : ℝ) L, β x = β 0 + ∫ t in (0 : ℝ)..x, s t
  prim' : ∀ x ∈ Icc (0 : ℝ) L, s x = s 0 + ∫ t in (0 : ℝ)..x, h t
  memLp : MemLp h 2 (volume.restrict (Ioc (0 : ℝ) L))

variable {L : ℝ}

theorem freq_add (n m : ℤ) : freq L (n + m) = freq L n + freq L m := by
  unfold freq; push_cast; ring

theorem freq_neg (n : ℤ) : freq L (-n) = -freq L n := by
  unfold freq; push_cast; ring

theorem freq_zero : freq L 0 = 0 := by simp [freq]

theorem freq_sq (n : ℤ) : freq L n ^ 2 = (2 * π * (n : ℝ) / L) ^ 2 := rfl

theorem emode_zero_index (r : ℝ) : emode L 0 r = 1 := by simp [emode, freq_zero]

theorem emode_at_zero (n : ℤ) : emode L n 0 = 1 := by simp [emode]

theorem emode_at_L (hL : L ≠ 0) (n : ℤ) : emode L n L = 1 := by
  unfold emode freq
  have : ((2 * π * (n : ℝ) / L * L : ℝ) : ℂ) * Complex.I = (n : ℂ) * (2 * π * Complex.I) := by
    rw [div_mul_cancel₀ _ hL]; push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem emode_mul (n m : ℤ) (r : ℝ) : emode L n r * emode L m r = emode L (n + m) r := by
  unfold emode
  rw [← Complex.exp_add, freq_add]; congr 1; push_cast; ring

theorem emode_continuous (n : ℤ) : Continuous (emode L n) := by
  unfold emode; fun_prop

theorem norm_emode (n : ℤ) (r : ℝ) : ‖emode L n r‖ = 1 := by
  unfold emode; exact Complex.norm_exp_ofReal_mul_I _

theorem emode_neg_mul (n : ℤ) (r : ℝ) : emode L (-n) r * emode L n r = 1 := by
  rw [emode_mul]; simp [emode_zero_index]

theorem emode_hasDerivAt (n : ℤ) (r : ℝ) :
    HasDerivAt (emode L n) (Complex.I * (freq L n : ℂ) * emode L n r) r := by
  unfold emode
  have h1 : HasDerivAt (fun x : ℝ => (((freq L n * x : ℝ) : ℂ)) * Complex.I)
      ((freq L n : ℂ) * Complex.I) r := by
    have := ((hasDerivAt_id r).ofReal_comp.const_mul (freq L n : ℂ)).mul_const Complex.I
    simpa using this
  refine (h1.cexp).congr_deriv ?_
  ring

/-- `i k_n ∫_t^L e^{-i k_n x} dx = e^{-i k_n t} - 1`. -/
theorem ik_integral_emode (hL : L ≠ 0) (n : ℤ) (t : ℝ) :
    Complex.I * (freq L n : ℂ) * ∫ x in t..L, emode L (-n) x = emode L (-n) t - 1 := by
  have hd : ∀ x ∈ uIcc t L, HasDerivAt (emode L (-n))
      (-(Complex.I * (freq L n : ℂ)) * emode L (-n) x) x := by
    intro x _
    have := emode_hasDerivAt (L := L) (-n) x
    convert this using 1
    rw [freq_neg]; push_cast; ring
  have hint : IntervalIntegrable (fun x => -(Complex.I * (freq L n : ℂ)) * emode L (-n) x)
      volume t L :=
    (continuous_const.mul (emode_continuous (L := L) (-n))).intervalIntegrable _ _
  have := integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_const_mul] at this
  rw [emode_at_L hL] at this
  linear_combination (-1 : ℂ) * this

theorem sc_def_eq (β : ℝ → ℂ) (n : ℤ) :
    sc L β n = (1 / (L : ℂ)) * ∫ r in (0 : ℝ)..L, emode L (-n) r * β r := rfl

theorem inner_t (hL : 0 < L) (g : ℝ → ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) L) (c : ℂ) :
    ∫ t in (0 : ℝ)..L, (if t < x then c * g t else 0) = c * ∫ t in (0 : ℝ)..x, g t := by
  rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hx.1]
  have h1 : (fun t : ℝ => if t < x then c * g t else 0) =
      Set.indicator (Iio x) (fun t => c * g t) := by
    ext t; simp [Set.indicator]
  rw [h1, MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hs : Iio x ∩ Ioc (0 : ℝ) L = Ioo 0 x := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans hx.2⟩
  rw [hs, ← integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_const_mul]

theorem inner_x (hL : 0 < L) (E : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) L) (c : ℂ) :
    ∫ x in (0 : ℝ)..L, (if t < x then E x * c else 0) = (∫ x in t..L, E x) * c := by
  rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le ht.2]
  have h1 : (fun x : ℝ => if t < x then E x * c else 0) =
      Set.indicator (Ioi t) (fun x => E x * c) := by
    ext x; simp [Set.indicator]
  rw [h1, MeasureTheory.integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hs : Ioi t ∩ Ioc (0 : ℝ) L = Ioc t L := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, ht.1.trans_lt h1, h3⟩
  rw [hs, MeasureTheory.integral_mul_const]

/-- Fubini for a triangular region. -/
theorem triangle_swap (hL : 0 < L) {E g : ℝ → ℂ} (hE : Continuous E)
    (hg : IntervalIntegrable g volume 0 L) :
    ∫ x in (0 : ℝ)..L, E x * ∫ t in (0 : ℝ)..x, g t =
      ∫ t in (0 : ℝ)..L, g t * ∫ x in t..L, E x := by
  classical
  let F : ℝ → ℝ → ℂ := fun x t => if t < x then E x * g t else 0
  have hg' : Integrable g (volume.restrict (Ioc (0 : ℝ) L)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hg
  have hint : IntegrableOn (Function.uncurry F) (Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L) := by
    obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ Icc (0 : ℝ) L, ‖E x‖ ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hE.continuousOn
      exact ⟨C, hC⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hL.le⟩)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hbd : Integrable (fun z : ℝ × ℝ => (1 : ℝ) * (C * ‖g z.2‖))
        ((volume.restrict (Ioc (0 : ℝ) L)).prod (volume.restrict (Ioc (0 : ℝ) L))) :=
      Integrable.mul_prod (integrable_const (1 : ℝ)) (hg'.norm.const_mul C)
    refine hbd.mono' ?_ ?_
    · have hm : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} := measurableSet_lt measurable_snd measurable_fst
      have h0 : AEStronglyMeasurable (fun z : ℝ × ℝ => E z.1 * g z.2)
          ((volume.restrict (Ioc (0 : ℝ) L)).prod (volume.restrict (Ioc (0 : ℝ) L))) :=
        (hE.comp continuous_fst).aestronglyMeasurable.mul hg'.1.comp_snd
      refine (h0.indicator hm).congr (Filter.Eventually.of_forall fun z => ?_)
      rcases z with ⟨x, t⟩
      by_cases h : t < x <;> simp [Set.indicator, F, h]
    · have hae : ∀ᵐ z ∂((volume.restrict (Ioc (0 : ℝ) L)).prod (volume.restrict (Ioc (0 : ℝ) L))),
          z ∈ Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hae] with z hz
      rcases z with ⟨x, t⟩
      simp only [F, Function.uncurry_apply_pair]
      split_ifs
      · rw [norm_mul, one_mul]
        exact mul_le_mul_of_nonneg_right (hC _ (Ioc_subset_Icc_self hz.1)) (norm_nonneg _)
      · simp only [norm_zero, one_mul]; positivity
  have key := intervalIntegral_intervalIntegral_swap (F := F) (a := 0) (b := L) (c := 0) (d := L)
    (by rwa [uIoc_of_le hL.le])
  calc ∫ x in (0 : ℝ)..L, E x * ∫ t in (0 : ℝ)..x, g t
      = ∫ x in (0 : ℝ)..L, ∫ t in (0 : ℝ)..L, F x t := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hL.le] at hx
        exact (inner_t hL g hx (E x)).symm
    _ = ∫ t in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L, F x t := key
    _ = ∫ t in (0 : ℝ)..L, g t * ∫ x in t..L, E x := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hL.le] at ht
        have := inner_x hL E ht (g t)
        simp only [F]
        rw [this, mul_comm]

/-- Integration by parts for an absolutely continuous primitive. -/
theorem sc_primitive (hL : 0 < L) {g A : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 L)
    (hA : ∀ x ∈ Icc (0 : ℝ) L, A x = A 0 + ∫ t in (0 : ℝ)..x, g t) (n : ℤ) :
    sc L g n = (A L - A 0) / L + Complex.I * freq L n * sc L A n := by
  have hL0 : L ≠ 0 := hL.ne'
  have hEc : Continuous (emode L (-n)) := emode_continuous _
  have hgI : IntegrableOn g (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp hg
  have hPc : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, g t) (uIcc 0 L) :=
    continuousOn_primitive_interval hgI
  set E := emode L (-n) with hE
  have hI1 : IntervalIntegrable (fun r => E r * A 0) volume 0 L :=
    (hEc.mul continuous_const).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun r => E r * ∫ t in (0 : ℝ)..r, g t) volume 0 L :=
    (hEc.continuousOn.mul hPc).intervalIntegrable
  have hsplit : ∫ r in (0 : ℝ)..L, E r * A r =
      (∫ r in (0 : ℝ)..L, E r * A 0) +
        ∫ r in (0 : ℝ)..L, E r * ∫ t in (0 : ℝ)..r, g t := by
    rw [← intervalIntegral.integral_add hI1 hI2]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hL.le] at hr
    simp only [hA r hr]; ring
  have hE0 : Complex.I * (freq L n : ℂ) * ∫ r in (0 : ℝ)..L, E r = 0 := by
    have := ik_integral_emode hL0 n 0
    rw [emode_at_zero] at this
    rw [hE, this]; ring
  have hswap := triangle_swap hL hEc hg
  have hmain : Complex.I * (freq L n : ℂ) * ∫ r in (0 : ℝ)..L, E r * ∫ t in (0 : ℝ)..r, g t =
      (∫ r in (0 : ℝ)..L, E r * g r) - ∫ t in (0 : ℝ)..L, g t := by
    rw [hswap, ← intervalIntegral.integral_const_mul]
    have hcongr : ∫ t in (0 : ℝ)..L, Complex.I * (freq L n : ℂ) * (g t * ∫ x in t..L, E x) =
        ∫ t in (0 : ℝ)..L, (E t * g t - g t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have := ik_integral_emode hL0 n t
      calc Complex.I * (freq L n : ℂ) * (g t * ∫ x in t..L, E x)
          = g t * (Complex.I * (freq L n : ℂ) * ∫ x in t..L, E x) := by ring
        _ = _ := by rw [hE, this]; ring
    rw [hcongr, intervalIntegral.integral_sub (hg.continuousOn_mul hEc.continuousOn) hg]
  have hAL : A L - A 0 = ∫ t in (0 : ℝ)..L, g t := by
    rw [hA L ⟨hL.le, le_rfl⟩]; ring
  have hL1 : (L : ℂ) ≠ 0 := by exact_mod_cast hL0
  have hEA : ∫ r in (0 : ℝ)..L, E r * A 0 = (∫ r in (0 : ℝ)..L, E r) * A 0 :=
    intervalIntegral.integral_mul_const _ _
  unfold sc
  rw [← hE, hsplit, hEA, hAL]
  linear_combination (-(1 / (L : ℂ))) * hmain - (A 0 / (L : ℂ)) * hE0

end LiebLiniger.FixedPeriod.A002
