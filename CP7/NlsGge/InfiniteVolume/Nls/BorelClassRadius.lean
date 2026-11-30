import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Floor

/-!
# NS-07 helper: integer radii control real radii


`A(n) ≤ A(r) ≤ A(n+1)` for a nondecreasing nonnegative radius function, with `n/r, (n+1)/r → 1`.
Only the upper half is needed for the averaged upper bound.
-/

noncomputable section
open scoped ENNReal Topology
open Filter

namespace NlsGge.InfiniteVolume.Nls

/-- Upper limit along integer radii `N+1` controls the upper limit along all real radii. -/
theorem limsup_realRadius_le (F : ℝ → ℝ≥0∞) (hF : Monotone F) (m : ℝ≥0∞)
    (h : limsup (fun N : ℕ => (ENNReal.ofReal (2 * ((N : ℝ) + 1)))⁻¹ * F ((N : ℝ) + 1))
      atTop ≤ m) :
    limsup (fun R : ℝ => (ENNReal.ofReal (2 * R))⁻¹ * F R) atTop ≤ m := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  rcases eq_or_ne c ⊤ with rfl | hctop
  · exact le_top
  obtain ⟨c', hmc', hc'c⟩ := exists_between hc
  have hc'top : c' ≠ ⊤ := (hc'c.trans_le le_top).ne
  have h1 : ∀ᶠ N : ℕ in atTop,
      (ENNReal.ofReal (2 * ((N : ℝ) + 1)))⁻¹ * F ((N : ℝ) + 1) < c' :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt h hmc')
  have h2 : Tendsto (fun N : ℕ => ENNReal.ofReal (((N : ℝ) + 1) / N) * c') atTop (𝓝 c') := by
    have : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
      have h3 : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (N : ℝ) ≠ 0 := by positivity
      field_simp
    have h4 := (ENNReal.tendsto_ofReal this)
    rw [ENNReal.ofReal_one] at h4
    have := ENNReal.Tendsto.mul_const h4 (Or.inr hc'top)
    rwa [one_mul] at this
  have h5 : ∀ᶠ N : ℕ in atTop, ENNReal.ofReal (((N : ℝ) + 1) / N) * c' < c :=
    h2.eventually (gt_mem_nhds hc'c)
  have h6 : ∀ᶠ N : ℕ in atTop, (1 : ℕ) ≤ N := eventually_ge_atTop 1
  have h7 : ∀ᶠ R : ℝ in atTop, (ENNReal.ofReal (2 * R))⁻¹ * F R ≤ c := by
    have hfl : Tendsto (fun R : ℝ => ⌊R⌋₊) atTop atTop := tendsto_nat_floor_atTop
    filter_upwards [hfl.eventually (h1.and (h5.and h6)), eventually_ge_atTop (1 : ℝ)]
      with R ⟨hR1, hR5, hR6⟩ hR
    set n := ⌊R⌋₊ with hn
    have hnR : (n : ℝ) ≤ R := Nat.floor_le (by linarith)
    have hRn : R < n + 1 := Nat.lt_floor_add_one R
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hR6
    have hFle : F R ≤ F ((n : ℝ) + 1) := hF hRn.le
    have hRpos : 0 < R := by linarith
    have hstep : (ENNReal.ofReal (2 * R))⁻¹ * F R ≤
        ENNReal.ofReal (((n : ℝ) + 1) / n) *
          ((ENNReal.ofReal (2 * ((n : ℝ) + 1)))⁻¹ * F ((n : ℝ) + 1)) := by
      have e1 : (ENNReal.ofReal (2 * R))⁻¹ ≤
          ENNReal.ofReal (((n : ℝ) + 1) / n) * (ENNReal.ofReal (2 * ((n : ℝ) + 1)))⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have : ((n : ℝ) + 1) / n * (2 * ((n : ℝ) + 1))⁻¹ = (2 * (n : ℝ))⁻¹ := by
          field_simp
        rw [this]
        apply inv_anti₀ (by positivity)
        linarith
      calc (ENNReal.ofReal (2 * R))⁻¹ * F R
          ≤ (ENNReal.ofReal (((n : ℝ) + 1) / n) * (ENNReal.ofReal (2 * ((n : ℝ) + 1)))⁻¹) *
              F ((n : ℝ) + 1) := mul_le_mul' e1 hFle
        _ = _ := by rw [mul_assoc]
    exact hstep.trans ((mul_le_mul_right hR1.le _).trans hR5.le)
  exact limsup_le_of_le (by isBoundedDefault) h7

end NlsGge.InfiniteVolume.Nls
