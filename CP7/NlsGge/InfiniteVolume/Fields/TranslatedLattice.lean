import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Translated lattice majorants for the cross-circle Schur argument in `proof:ST-07`.
The translation is a frequency displacement, not a physical translation of a cutoff.
The bound is uniform in that displacement and quantitative in the lattice spacing. -/

set_option autoImplicit false
open MeasureTheory Set
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization

/-- The rescaled integral test, retaining both the full nonnegative lattice and its tail. -/
theorem summable_rescaled_profile {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ici 0)) (hfi : IntegrableOn f (Ioi 0))
    (hfn : ∀ t, 0 ≤ t → 0 ≤ f t) {h : ℝ} (hh : 0 < h) :
    Summable (fun n : ℕ => f (h * n)) ∧
      Summable (fun n : ℕ => f (h * ((n : ℝ) + 1))) ∧
      (∑' n : ℕ, f (h * n)) ≤ f 0 + (∫ t in Ioi (0 : ℝ), f t) / h ∧
      (∑' n : ℕ, f (h * ((n : ℝ) + 1))) ≤ (∫ t in Ioi (0 : ℝ), f t) / h := by
  let g : ℝ → ℝ := fun t => f (h * t)
  have hg : AntitoneOn g (Ici 0) := by
    intro x hx y hy hxy
    exact hf (mul_nonneg hh.le hx) (mul_nonneg hh.le hy) (mul_le_mul_of_nonneg_left hxy hh.le)
  have hgi : IntegrableOn g (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff f 0 hh).2
    simpa only [mul_zero] using hfi
  have hgn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t ht => hfn _ (mul_nonneg hh.le ht.le)
  have hs := hg.summable_of_integrableOn_Ioi_zero hgi hgn
  have ht : Summable (fun n : ℕ => f (h * ((n : ℝ) + 1))) := by
    simpa only [g, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs
  have hscale : (∫ t in Ioi (0 : ℝ), g t) = (∫ t in Ioi (0 : ℝ), f t) / h := by
    rw [integral_comp_mul_left_Ioi f 0 hh, mul_zero, smul_eq_mul, div_eq_inv_mul]
  refine ⟨hs, ht, ?_, ?_⟩
  · simpa only [g, mul_zero, hscale] using hg.tsum_le_integral hgi hgn
  · simpa only [g, Nat.cast_add, Nat.cast_one, hscale] using hg.tsum_add_one_le_integral hgi hgn

/-- A shift in one lattice cell costs at most two copies of the value at zero.
The tails are controlled by the same profile integral. -/
theorem translated_lattice_profile_cell {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ici 0)) (hfi : IntegrableOn f (Ioi 0))
    (hfn : ∀ t, 0 ≤ t → 0 ≤ f t) {h r : ℝ}
    (hh : 0 < h) (hr : 0 ≤ r) (hrh : r ≤ h) :
    Summable (fun n : ℤ => f |r - h * n|) ∧
      (∑' n : ℤ, f |r - h * n|) ≤ 2 * f 0 + 2 * (∫ t in Ioi (0 : ℝ), f t) / h := by
  obtain ⟨hs, ht, hsum, htail⟩ := summable_rescaled_profile hf hfi hfn hh
  let F : ℤ → ℝ := fun n => f |r - h * n|
  have hpos (n : ℕ) : F ((n : ℤ) + 1) ≤ f (h * n) := by
    apply hf (mem_Ici.mpr (mul_nonneg hh.le (Nat.cast_nonneg n)))
      (mem_Ici.mpr (abs_nonneg _))
    have h := neg_le_abs (r - h * ((n : ℤ) + 1))
    push_cast at h ⊢
    linarith
  have hneg (n : ℕ) : F (-((n : ℤ) + 1)) ≤ f (h * ((n : ℝ) + 1)) := by
    apply hf (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (abs_nonneg _))
    have h := le_abs_self (r - h * (-((n : ℤ) + 1)))
    push_cast at h ⊢
    linarith
  have hps : Summable (fun n : ℕ => F ((n : ℤ) + 1)) :=
    hs.of_nonneg_of_le (fun n => hfn _ (abs_nonneg _)) hpos
  have hp : Summable (fun n : ℕ => F n) := by
    apply (summable_nat_add_iff 1).1
    simpa only [Nat.cast_add, Nat.cast_one] using hps
  have hn : Summable (fun n : ℕ => F (-((n : ℤ) + 1))) :=
    ht.of_nonneg_of_le (fun n => hfn _ (abs_nonneg _)) hneg
  have hF : Summable F := Summable.of_nat_of_neg_add_one hp hn
  have hzero : F 0 ≤ f 0 := hf (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr (abs_nonneg _)) (abs_nonneg _)
  refine ⟨hF, ?_⟩
  change (∑' n : ℤ, F n) ≤ _
  rw [tsum_of_nat_of_neg_add_one hp hn, hp.tsum_eq_zero_add]
  have hpsbound : (∑' n : ℕ, F (n + 1)) ≤ ∑' n : ℕ, f (h * n) := by
    exact hps.tsum_le_tsum hpos hs
  have hnbound := hn.tsum_le_tsum hneg ht
  have hpb : (∑' n : ℕ, F (n + 1)) ≤ f 0 + (∫ t in Ioi (0 : ℝ), f t) / h :=
    hpsbound.trans hsum
  have hnb : (∑' n : ℕ, F (-((n : ℤ) + 1))) ≤ (∫ t in Ioi (0 : ℝ), f t) / h :=
    hnbound.trans htail
  push_cast
  calc
    _ ≤ f 0 + (f 0 + (∫ t in Ioi (0 : ℝ), f t) / h) +
        (∫ t in Ioi (0 : ℝ), f t) / h := add_le_add (add_le_add hzero hpb) hnb
    _ = _ := by ring

/-- Uniform translated lattice sums of a decreasing integrable envelope. -/
theorem translated_lattice_profile {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ici 0)) (hfi : IntegrableOn f (Ioi 0))
    (hfn : ∀ t, 0 ≤ t → 0 ≤ f t) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Summable (fun n : ℤ => f |x - h * n|) ∧
      (∑' n : ℤ, f |x - h * n|) ≤ 2 * f 0 + 2 * (∫ t in Ioi (0 : ℝ), f t) / h := by
  let k : ℤ := ⌊x / h⌋
  let r : ℝ := x - h * k
  have hlo : (k : ℝ) * h ≤ x := (le_div_iff₀ hh).1 (Int.floor_le (x / h))
  have hhi : x < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one (x / h))
  have hr : 0 ≤ r := by dsimp only [r]; nlinarith
  have hrh : r ≤ h := by dsimp only [r]; nlinarith
  obtain ⟨hs, hbound⟩ := translated_lattice_profile_cell hf hfi hfn hh hr hrh
  let G : ℤ → ℝ := fun n => f |x - h * n|
  let e : ℤ ≃ ℤ := Equiv.addRight k
  have heq (n : ℤ) : G (e n) = f |r - h * n| := by
    change f |x - h * ((n + k : ℤ) : ℝ)| = _
    congr 2
    push_cast
    dsimp only [r]
    ring
  have he : Summable (fun n : ℤ => G (e n)) := hs.congr fun n => (heq n).symm
  refine ⟨e.summable_iff.mp he, ?_⟩
  calc
    _ = ∑' n : ℤ, G (e n) := (e.tsum_eq G).symm
    _ = ∑' n : ℤ, f |r - h * n| := tsum_congr heq
    _ ≤ _ := hbound

/-- The concrete rapidly decreasing profile used after Gevrey Fourier decay absorbs
the lower-power symbol growth. Its translated lattice values are actually summable. -/
theorem translated_stretched_exponential_lattice {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Summable (fun n : ℤ => Real.exp (-c * |x - h * n| ^ β)) ∧
      (∑' n : ℤ, Real.exp (-c * |x - h * n| ^ β)) ≤
        2 + 2 * (∫ t in Ioi (0 : ℝ), Real.exp (-c * t ^ β)) / h := by
  have hf : AntitoneOn (fun t : ℝ => Real.exp (-c * t ^ β)) (Ici 0) := by
    intro s hs t ht hst
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow hs hst hβ.le) (by linarith)
  have hfi : IntegrableOn (fun t : ℝ => Real.exp (-c * t ^ β)) (Ioi 0) := by
    have hg := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := β) (b := c)
      (by norm_num) hβ hc
    simpa only [Real.rpow_zero, one_mul] using hg
  simpa only [Real.zero_rpow hβ.ne', mul_zero, Real.exp_zero, mul_one] using
    translated_lattice_profile hf hfi (fun t _ht => (Real.exp_pos _).le) hh x

/-- Physical lattices `2πℤ/L`, with one bound preceding all lengths `L ≥ 1` and
all frequency translations. This is the uniformity needed for the Schur row sums. -/
theorem physical_stretched_exponential_lattice_uniform {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ x : ℝ,
      Summable (fun n : ℤ => Real.exp (-c * |x - 2 * Real.pi * n / L| ^ β)) ∧
        L⁻¹ * (∑' n : ℤ, Real.exp (-c * |x - 2 * Real.pi * n / L| ^ β)) ≤ C := by
  let I : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-c * t ^ β)
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le
  refine ⟨2 + I / Real.pi, by positivity, fun L hL x => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  obtain ⟨hs, hbound⟩ := translated_stretched_exponential_lattice hc hβ
    (h := 2 * Real.pi / L)
    (div_pos (mul_pos (by norm_num) Real.pi_pos) hL0) x
  have hfreq (n : ℤ) : (2 * Real.pi / L) * n = 2 * Real.pi * n / L := by ring
  simp_rw [hfreq] at hs hbound
  refine ⟨hs, ?_⟩
  have hbound' : (∑' n : ℤ, Real.exp (-c * |x - 2 * Real.pi * n / L| ^ β)) ≤
      2 + L * (I / Real.pi) := by
    calc
      _ ≤ 2 + 2 * I / (2 * Real.pi / L) := hbound
      _ = _ := by field_simp
  have hscaled := mul_le_mul_of_nonneg_left hbound' (inv_nonneg.mpr hL0.le)
  have hInv : L⁻¹ ≤ 1 := (inv_le_one₀ hL0).2 hL
  calc
    _ ≤ L⁻¹ * (2 + L * (I / Real.pi)) := hscaled
    _ = 2 * L⁻¹ + I / Real.pi := by field_simp
    _ ≤ _ := by linarith only [hInv]

end NlsGge.Thermodynamic.GaussianLocalization
