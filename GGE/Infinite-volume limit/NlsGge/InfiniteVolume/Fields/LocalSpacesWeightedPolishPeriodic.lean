import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishUnique

/-!
# ST-06 (static block): uniqueness of a periodic field from its Fourier coefficients

* `interval_fourier_unique`: a continuous `d` with `d a = d (a+T)` and vanishing interval Fourier
  integrals on `[a, a+T]` vanishes on the open cell.
* `periodic_eq_cell_of_coeff`: a continuous `T`-periodic field and a continuous field supported in
  the open cell `(a, a+T)` with equal orthonormal Fourier coefficients agree on the cell.
* `periodic_eq_of_coeff`: two continuous `T`-periodic fields with the same coefficients are equal.
-/

set_option autoImplicit false
open scoped ENNReal ContDiff Topology
open MeasureTheory AddCircle

namespace NlsGge.InfiniteVolume

/-- the mode `x ↦ exp(-iξ_n x)` is `T`-periodic. -/
lemma exp_freq_periodic {T : ℝ} (hT : 0 < T) (n : ℤ) (x : ℝ) :
    Complex.exp (-(Complex.I * (freq T n : ℝ) * ((x + T : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℂ))) := by
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have : -(Complex.I * (freq T n : ℝ) * ((x + T : ℝ) : ℂ)) =
      -(Complex.I * (freq T n : ℝ) * (x : ℂ)) + (-n : ℤ) * (2 * Real.pi * Complex.I) := by
    unfold freq; push_cast; field_simp; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Interval Fourier uniqueness. -/
theorem interval_fourier_unique {T : ℝ} (hT : 0 < T) {a : ℝ} (d : ℝ → ℂ) (hd : Continuous d)
    (hda : d a = d (a + T))
    (h0 : ∀ n : ℤ, ∫ x in a..a + T, d x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ))) = 0) :
    ∀ x ∈ Set.Ioo a (a + T), d x = 0 := by
  have : Fact (0 < T) := ⟨hT⟩
  let g : C(AddCircle T, ℂ) :=
    ⟨AddCircle.liftIco T a d, AddCircle.liftIco_continuous hda hd.continuousOn⟩
  have hg : ∀ x : ℝ, x ∈ Set.Ico a (a + T) → g (x : AddCircle T) = d x := fun x hx =>
    AddCircle.liftIco_coe_apply hx
  have hcoef : ∀ n : ℤ, fourierCoeff g n = 0 := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral g n a]
    have e1 : ∫ x in a..a + T, @fourier T (-n) (x : AddCircle T) • g (x : AddCircle T) =
        ∫ x in a..a + T, d x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ))) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx => ?_
      rw [hg x (Set.Ioo_subset_Ico_self hx), smul_eq_mul, mul_comm, fourier_coe_apply]
      congr 2
      unfold freq; push_cast; field_simp
    rw [e1, h0 n]; simp
  have hg0 := circle_continuous_eq_zero_of_fourierCoeff g hcoef
  intro x hx
  have := hg x (Set.Ioo_subset_Ico_self hx)
  rw [hg0] at this
  simpa using this.symm

lemma integral_cell_eq_interval {T : ℝ} (hT : 0 < T) {a : ℝ} (g : ℝ → ℂ)
    (hsupp : tsupport g ⊆ Set.Ioo a (a + T)) (n : ℤ) :
    ∫ x : ℝ, g x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ))) =
      ∫ x in a..a + T, g x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ))) := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  have : x ∉ Set.Ioo a (a + T) := fun h => hx (Set.Ioo_subset_Ioc_self h)
  rw [image_eq_zero_of_notMem_tsupport (fun h => this (hsupp h)), zero_mul]

lemma periodicFourier_integral_eq_interval {T : ℝ} (hT : 0 < T) (f : ℝ → ℂ)
    (hf : Continuous f) (hper : Function.Periodic f T) (a : ℝ) (n : ℤ) :
    ∫ x in (0 : ℝ)..T, f x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ))) =
      ∫ x in a..a + T, f x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ))) := by
  have hp : Function.Periodic (fun x : ℝ => f x *
      Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ)))) T := by
    intro x
    simp only [hper x]
    rw [exp_freq_periodic hT n x]
  have := hp.intervalIntegral_add_eq 0 a
  rw [zero_add] at this
  exact this

/-- A continuous `T`-periodic field and a continuous field supported strictly in the cell `(a,a+T)`
with the same orthonormal Fourier coefficients coincide on the cell. -/
theorem periodic_eq_cell_of_coeff {T : ℝ} (hT : 0 < T) {a : ℝ} (f g : ℝ → ℂ)
    (hf : Continuous f) (hper : Function.Periodic f T) (hg : Continuous g)
    (hsupp : tsupport g ⊆ Set.Ioo a (a + T))
    (hcoef : ∀ n : ℤ, periodicFourierCoeff T f n = cellFourierCoeff T g n) :
    ∀ x ∈ Set.Ioo a (a + T), f x = g x := by
  have hz : ∀ x, x ∉ Set.Ioo a (a + T) → g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))
  have hsq : ((Real.sqrt T : ℝ) : ℂ)⁻¹ ≠ 0 := by
    have : (Real.sqrt T) ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    simpa using this
  have hint : ∀ n : ℤ,
      ∫ x in a..a + T, (f x - g x) * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ))) = 0 := by
    intro n
    have hc := hcoef n
    unfold periodicFourierCoeff cellFourierCoeff at hc
    have hc2 := mul_left_cancel₀ hsq hc
    rw [periodicFourier_integral_eq_interval hT f hf hper a n,
      integral_cell_eq_interval hT g hsupp n] at hc2
    have hcont : ∀ h : ℝ → ℂ, Continuous h → IntervalIntegrable (fun x : ℝ =>
        h x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ)))) volume a (a + T) :=
      fun h hh => (hh.mul (by fun_prop)).intervalIntegrable _ _
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (hcont f hf) (hcont g hg), hc2, sub_self]
  have hda : (f - g) a = (f - g) (a + T) := by
    simp only [Pi.sub_apply]
    rw [hz a (by simp), hz (a + T) (by simp), hper a]
  intro x hx
  have := interval_fourier_unique hT (fun x => f x - g x) (hf.sub hg) hda hint x hx
  exact sub_eq_zero.mp this

/-- Two continuous `T`-periodic fields with the same orthonormal Fourier coefficients are equal. -/
theorem periodic_eq_of_coeff {T : ℝ} (hT : 0 < T) (f g : ℝ → ℂ)
    (hf : Continuous f) (hfp : Function.Periodic f T) (hg : Continuous g)
    (hgp : Function.Periodic g T)
    (hcoef : ∀ n : ℤ, periodicFourierCoeff T f n = periodicFourierCoeff T g n) : f = g := by
  have hd : Continuous (fun x => f x - g x) := hf.sub hg
  have hdp : Function.Periodic (fun x => f x - g x) T := fun x => by simp only [hfp x, hgp x]
  have hsq : ((Real.sqrt T : ℝ) : ℂ)⁻¹ ≠ 0 := by
    have : (Real.sqrt T) ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    simpa using this
  have hz : ∀ n : ℤ, periodicFourierCoeff T (fun x => f x - g x) n =
      cellFourierCoeff T (0 : ℝ → ℂ) n := by
    intro n
    have hc := hcoef n
    unfold periodicFourierCoeff at hc ⊢
    have hc2 := mul_left_cancel₀ hsq hc
    have hcont : ∀ h : ℝ → ℂ, Continuous h → IntervalIntegrable (fun x : ℝ =>
        h x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ)))) volume 0 T :=
      fun h hh => (hh.mul (by fun_prop)).intervalIntegrable _ _
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (hcont f hf) (hcont g hg), hc2, sub_self]
    simp [cellFourierCoeff]
  funext x
  have hmain : ∀ y, y ∈ Set.Ioo (x - T / 2) (x - T / 2 + T) → f y = g y := fun y hy => by
    have := periodic_eq_cell_of_coeff hT (a := x - T / 2) (fun x => f x - g x) 0 hd hdp
      continuous_const (by simp) hz y hy
    simpa [sub_eq_zero] using this
  exact hmain x ⟨by linarith, by linarith⟩

end NlsGge.InfiniteVolume
