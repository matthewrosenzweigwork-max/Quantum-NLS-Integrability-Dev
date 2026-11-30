import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.MeasurableDensity

/-!
# MO-05 helpers (hard-chain): intervals, periodization, periodic densities, Borel events


depends on the (unadmitted) DEF-GAUSSIAN-CLASS shape or on MO-15 / MO-17.

* `lintegral_eq_top_of_rat_Ioo`: an infinite extended integral on every bounded rational open
  interval gives an infinite integral on every interval (`OrdConnected`) of positive length
  ("every interval of positive length ... contains a bounded rational open interval").
* `periodize`: the `L`-periodization of a function supported in `(0, L)`; smooth, periodic, equal
  to the function on `[0, L]`.
* `density_periodic`: `ρ_{2j}(u; ·)` is `L`-periodic when `u` is.
* `measurable_setIntegral_absoluteEnergy`: `u ↦ ∫⁻_I e(u)` is Borel on `SmoothLocal`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO05

/-! ## Intervals -/

/-- If the extended integral of `f` is infinite on every bounded rational open interval, it is
infinite on every interval of positive Lebesgue length. -/
theorem lintegral_eq_top_of_rat_Ioo {f : ℝ → ℝ≥0∞}
    (h : ∀ a b : ℚ, a < b → ∫⁻ x in Ioo (a : ℝ) (b : ℝ), f x = ⊤)
    (I : Set ℝ) (hI : I.OrdConnected) (hpos : 0 < volume I) :
    ∫⁻ x in I, f x = ⊤ := by
  have hnt : I.Nontrivial := by
    by_contra hs
    rw [Set.not_nontrivial_iff] at hs
    exact (ne_of_gt hpos) (hs.measure_zero volume)
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  wlog hlt : x < y generalizing x y
  · exact this y hy x hx hxy.symm (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm)
  obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn hlt
  obtain ⟨q₂, hq₂, hq₂'⟩ := exists_rat_btwn hq₁'
  have hsub : Ioo (q₁ : ℝ) (q₂ : ℝ) ⊆ I := fun z hz =>
    hI.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hq : q₁ < q₂ := by exact_mod_cast hq₂
  exact top_unique ((h q₁ q₂ hq).symm.le.trans (lintegral_mono_set hsub))

/-! ## Periodization -/

/-- The `L`-periodization `x ↦ ∑_k χ(x - kL)`. -/
noncomputable def periodize (χ : ℝ → ℝ) (L : ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℤ, χ (x - k * L)

theorem periodize_term_eq_zero {χ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hχ : Function.support χ ⊆ Ioo 0 L) {x : ℝ} {k : ℤ}
    (h : ¬ ((k : ℝ) * L < x ∧ x < (k : ℝ) * L + L)) : χ (x - k * L) = 0 := by
  by_contra hne
  have := hχ (Function.mem_support.mpr hne)
  exact h ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Local finiteness: near `x₀`, the periodization is a sum over three translates. -/
theorem periodize_eq_finset_sum {χ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hχ : Function.support χ ⊆ Ioo 0 L) (x₀ x : ℝ) (hx : |x - x₀| < L / 2) :
    periodize χ L x = ∑ k ∈ Finset.Icc (⌊x₀ / L⌋ - 1) (⌊x₀ / L⌋ + 1), χ (x - k * L) := by
  unfold periodize
  apply tsum_eq_sum
  intro k hk
  apply periodize_term_eq_zero hL hχ
  rintro ⟨h1, h2⟩
  apply hk
  set m := ⌊x₀ / L⌋
  have hm1 : (m : ℝ) * L ≤ x₀ := by
    have := Int.floor_le (x₀ / L); rwa [le_div_iff₀ hL] at this
  have hm2 : x₀ < (m : ℝ) * L + L := by
    have := Int.lt_floor_add_one (x₀ / L)
    rw [div_lt_iff₀ hL] at this; linarith
  have habs := abs_lt.mp hx
  have hk1 : ((k : ℝ) - m - 2) * L < 0 := by nlinarith
  have hk2 : 0 < ((k : ℝ) - m + 2) * L := by nlinarith
  have hk1' : (k : ℝ) < m + 2 := by
    have := (mul_neg_iff.mp hk1); rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · linarith
  have hk2' : (m : ℝ) - 2 < k := by
    have := (pos_and_pos_or_neg_and_neg_of_mul_pos hk2); rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · linarith
    · linarith
  have a1 : k < m + 2 := by exact_mod_cast hk1'
  have a2 : m - 2 < k := by exact_mod_cast hk2'
  simp only [Finset.mem_Icc]; omega

theorem periodize_contDiff {χ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hχ : Function.support χ ⊆ Ioo 0 L) (hχs : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (periodize χ L) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  have hsum : ContDiff ℝ ∞ (fun x => ∑ k ∈ Finset.Icc (⌊x₀ / L⌋ - 1) (⌊x₀ / L⌋ + 1),
      χ (x - k * L)) :=
    ContDiff.sum fun k _ => hχs.comp (contDiff_id.sub contDiff_const)
  refine hsum.contDiffAt.congr_of_eventuallyEq ?_
  have hball : Metric.ball x₀ (L / 2) ∈ 𝓝 x₀ := Metric.ball_mem_nhds _ (by linarith)
  filter_upwards [hball] with x hx
  exact periodize_eq_finset_sum hL hχ x₀ x (by simpa [Real.dist_eq] using hx)

theorem periodize_periodic (χ : ℝ → ℝ) (L : ℝ) : Function.Periodic (periodize χ L) L := by
  intro x
  unfold periodize
  have h : ∀ k : ℤ, χ (x + L - k * L) = (fun k : ℤ => χ (x - k * L)) (Equiv.subRight (1 : ℤ) k) := by
    intro k; simp only [Equiv.subRight_apply, Int.cast_sub, Int.cast_one]; congr 1; ring
  simp_rw [h]
  exact (Equiv.subRight (1 : ℤ)).tsum_eq (fun k : ℤ => χ (x - k * L))

theorem periodize_eq_of_mem_Icc {χ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hχ : Function.support χ ⊆ Ioo 0 L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    periodize χ L x = χ x := by
  unfold periodize
  rw [tsum_eq_single 0]
  · simp
  intro k hk
  apply periodize_term_eq_zero hL hχ
  rintro ⟨h1, h2⟩
  rcases lt_or_gt_of_ne hk with hk | hk
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hk
    have := mul_le_mul_of_nonneg_right this hL.le
    linarith [hx.1]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right this hL.le
    linarith [hx.2]

/-! ## Periodic densities -/

theorem deriv_periodic {f : ℝ → ℂ} {L : ℝ} (hf : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro x
  have : (fun y => f (y + L)) = f := funext hf
  rw [← deriv_comp_add_const (f := f) (a := L) (x := x), this]

theorem gradedVector_periodic {u : ℝ → ℂ} {L : ℝ} (hu : Function.Periodic u L) (j : ℕ) :
    ∀ m, Function.Periodic (NlsGge.Hierarchy.Positive.gradedVector u j m) L := by
  induction j with
  | zero =>
    intro m x
    simp only [NlsGge.Hierarchy.Positive.gradedVector_zero,
      NlsGge.Hierarchy.Positive.oneBasedSeed, hu x]
  | succ j ih =>
    intro m x
    rw [NlsGge.Hierarchy.Positive.gradedVector_succ]
    simp only [NlsGge.Hierarchy.Positive.oneBasedOperator, hu x, deriv_periodic (ih m) x,
      ih (m - 1) x, ih (m + 1) x]

theorem density_periodic {u : ℝ → ℂ} {L : ℝ} (hu : Function.Periodic u L) (j : ℕ) :
    Function.Periodic (NlsGge.Hierarchy.Positive.density j u) L := by
  intro x
  simp only [NlsGge.Hierarchy.Positive.density, NlsGge.Hierarchy.Positive.gradedComponent,
    gradedVector_periodic hu j _ x]

/-! ## Borel events -/

/-- The absolute-tail energy as the shifted weighted hierarchy energy `energyPhi`. -/
theorem absoluteEnergy_zero_eq_energyPhi (β : ℕ → ℝ) (J₀ : ℕ) (u : SmoothLocal) (x : ℝ) :
    absoluteEnergy β 0 J₀ u x =
      energyPhi (fun j => if J₀ ≤ j then ENNReal.ofReal |β j| else 0) u.toFun x := by
  unfold absoluteEnergy energyPhi
  set f : ℕ → ℝ≥0∞ := fun j => (if J₀ ≤ j then ENNReal.ofReal |β j| else 0) *
    ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x) with hf
  have hsum := (ENNReal.summable (f := fun n => f (n + J₀))).hasSum.sum_range_add
  have h0 : ∑ i ∈ Finset.range J₀, f i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp [hf, Nat.not_le.mpr (Finset.mem_range.mp hi)]
  rw [hsum.tsum_eq, h0, zero_add]
  refine tsum_congr fun j => ?_
  simp [hf]

theorem measurable_setIntegral_absoluteEnergy (β : ℕ → ℝ) (J₀ : ℕ) (I : Set ℝ) :
    Measurable (fun u : SmoothLocal => ∫⁻ x in I, absoluteEnergy β 0 J₀ u x) := by
  have h := measurable_Phi_integral (ν := volume.restrict I) (φ := fun _ => 1) measurable_const
    (fun j => if J₀ ≤ j then ENNReal.ofReal |β j| else 0)
  simpa only [one_mul, absoluteEnergy_zero_eq_energyPhi] using h

end NlsGge.InfiniteVolume.PositiveEnergy.MO05
