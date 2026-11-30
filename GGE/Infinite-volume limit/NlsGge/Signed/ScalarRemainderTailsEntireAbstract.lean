import NlsGge.Signed.ScalarRemainderTailsPolarization
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# FP-10 clause (3), entire series: the abstract assembly (hard-chain, round 39)

Pure analysis on a real normed space `E` (no project definitions).  Data: continuous `n`-linear maps `M j n`
whose diagonals `p_{j,n}(y) = M j n (y,…,y)` decompose `R_j = Σ_{n < 2j+3} p_{j,n}`, coefficients `|κ_j| ≤ a_j`, and

* (U) degree-wise ball bounds uniform in the degree: `∀ r ∃ K ∀ n ∀ ‖y‖ ≤ r, Σ_j a_j |p_{j,n}(y)| ≤ K`;
* (Tot) the absolute double series `Σ_j a_j Σ_n |p_{j,n}(y)|` is finite at every `y`.

Then `y ↦ Σ_j κ_j R_j(y)` has a power series at `0` with infinite radius (`hasFPowerSeriesOnBall_top`):
`P_n = (n!)⁻¹ Σ_j κ_j Sym(M j n)`; the radius bound uses the real polarization identity
(`abs_sum_perm_le`), homogeneity and `n^n/n! ≤ e^n`; the sum uses Fubini for the absolutely summable double series.
-/

set_option autoImplicit false
open scoped ENNReal Nat
open Finset

namespace NlsGge.Signed.Periodic.ScalarTails

noncomputable section

theorem summable_tsum_le_of_ofReal_le {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) {T : ℝ}
    (h : ∑' j : ℕ, ENNReal.ofReal (x j) ≤ ENNReal.ofReal T) :
    Summable x ∧ ∑' j, x j ≤ max T 0 := by
  have hfin : ∀ u : Finset ℕ, ∑ j ∈ u, x j ≤ max T 0 := fun u => by
    rw [← ENNReal.ofReal_le_ofReal_iff (le_max_right _ _), ENNReal.ofReal_sum_of_nonneg (fun j _ => hx j)]
    exact (ENNReal.sum_le_tsum _).trans (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hs : Summable x := summable_of_sum_range_le hx fun n => hfin _
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (le_max_right _ _), ENNReal.ofReal_tsum_of_nonneg hx hs]
  exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

/-- a multilinear form bounded on the unit polyball is bounded by `C ∏ ‖m i‖` -/
theorem bound_of_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (f : MultilinearMap ℝ (fun _ : Fin n => E) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m : Fin n → E, (∀ i, ‖m i‖ ≤ 1) → |f m| ≤ C) (m : Fin n → E) :
    |f m| ≤ C * ∏ i, ‖m i‖ := by
  classical
  by_cases h0 : ∃ i, m i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [f.map_coord_zero i hi, abs_zero]
    exact mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · simp only [not_exists] at h0
    have hpos : ∀ i, 0 < ‖m i‖ := fun i => norm_pos_iff.2 (h0 i)
    have hm : m = fun i => ‖m i‖ • (‖m i‖⁻¹ • m i) := by
      funext i; rw [smul_smul, mul_inv_cancel₀ (hpos i).ne', one_smul]
    have hunit : ∀ i, ‖‖m i‖⁻¹ • m i‖ ≤ 1 := fun i => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos i).ne']
    rw [hm, f.map_smul_univ, smul_eq_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ =>
      (hpos i).le), mul_comm]
    have := h _ hunit
    have hP : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun i _ => (hpos i).le
    calc |f fun i => ‖m i‖⁻¹ • m i| * ∏ i, ‖m i‖ ≤ C * ∏ i, ‖m i‖ :=
          mul_le_mul_of_nonneg_right this hP
      _ = C * ∏ i, ‖(fun i => ‖m i‖ • (‖m i‖⁻¹ • m i)) i‖ := by
          congr 1; exact Finset.prod_congr rfl fun i _ => by rw [← hm]

theorem pow_le_factorial_mul_exp (n : ℕ) : (n : ℝ) ^ n ≤ n ! * Real.exp 1 ^ n := by
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  rw [div_le_iff₀ (by positivity), show Real.exp (n : ℝ) = Real.exp 1 ^ n by
    rw [← Real.exp_nat_mul, mul_one]] at h
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : ℕ → (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)

/-- the symmetrization `Σ_π M(e ∘ π)` -/
def symCMM (j n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ :=
  ∑ π : Equiv.Perm (Fin n), (M j n).domDomCongr π

theorem symCMM_apply (j n : ℕ) (e : Fin n → E) :
    symCMM M j n e = ∑ π : Equiv.Perm (Fin n), M j n (fun l => e (π l)) := by
  unfold symCMM
  rw [ContinuousMultilinearMap.sum_apply]
  rfl

theorem symCMM_diag (j n : ℕ) (y : E) : symCMM M j n (fun _ => y) = n ! * M j n (fun _ => y) := by
  rw [symCMM_apply, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

theorem abs_symCMM_le (j n : ℕ) (e : Fin n → E) :
    |symCMM M j n e| ≤ ∑ ε : Fin n → Bool, |M j n (fun _ => ∑ i, sgn (ε i) • e i)| := by
  rw [symCMM_apply]
  exact abs_sum_perm_le (M j n).toMultilinearMap e _ fun ε =>
    Finset.single_le_sum (f := fun ε : Fin n → Bool => |M j n (fun _ => ∑ i, sgn (ε i) • e i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ ε)

theorem norm_sign_sum_le {n : ℕ} (e : Fin n → E) (ε : Fin n → Bool) (ρ : ℝ) (he : ∀ i, ‖e i‖ ≤ ρ) :
    ‖∑ i, sgn (ε i) • e i‖ ≤ n * ρ := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖sgn (ε i) • e i‖ ≤ ∑ _i : Fin n, ρ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_sgn, one_mul]; exact he i
    _ = n * ρ := by simp

variable (κ a : ℕ → ℝ) (hκ : ∀ j, |κ j| ≤ a j)
  (hU : ∀ r : ℝ, 0 ≤ r → ∃ K : ℝ, ∀ (n : ℕ) (y : E), ‖y‖ ≤ r →
    ∑' j : ℕ, ENNReal.ofReal (a j * |M j n (fun _ => y)|) ≤ ENNReal.ofReal K)

include hκ hU in
theorem summable_sym (n : ℕ) (e : Fin n → E) : Summable (fun j => κ j * symCMM M j n e) := by
  have ha0 : ∀ j, 0 ≤ a j := fun j => (abs_nonneg _).trans (hκ j)
  have hε : ∀ ε : Fin n → Bool, Summable (fun j => a j * |M j n (fun _ => ∑ i, sgn (ε i) • e i)|) := by
    intro ε
    obtain ⟨K, hK⟩ := hU _ (norm_nonneg (∑ i, sgn (ε i) • e i))
    exact (summable_tsum_le_of_ofReal_le (fun j => mul_nonneg (ha0 j) (abs_nonneg _))
      (hK n _ le_rfl)).1
  refine Summable.of_norm_bounded (summable_sum (s := Finset.univ) fun ε _ => hε ε) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, ← Finset.mul_sum]
  exact mul_le_mul (hκ j) (abs_symCMM_le M j n e) (abs_nonneg _) (ha0 j)

include hκ hU in
/-- the degree-`n` coefficient as a multilinear map -/
def coeffML (n : ℕ) : MultilinearMap ℝ (fun _ : Fin n => E) ℝ where
  toFun e := (n ! : ℝ)⁻¹ * ∑' j, κ j * symCMM M j n e
  map_update_add' m i x y := by
    simp_rw [ContinuousMultilinearMap.map_update_add, mul_add]
    rw [(summable_sym M κ a hκ hU n _).tsum_add (summable_sym M κ a hκ hU n _), mul_add]
  map_update_smul' m i c x := by
    simp_rw [ContinuousMultilinearMap.map_update_smul, smul_eq_mul, mul_left_comm (κ _) c]
    rw [tsum_mul_left]
    ring

include hκ hU in
/-- ball bound of the coefficient, uniform in the degree -/
theorem coeffML_ball (r : ℝ) (hr : 0 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (m : Fin n → E), (∀ i, ‖m i‖ ≤ r) →
      |coeffML M κ a hκ hU n m| ≤ K := by
  have ha0 : ∀ j, 0 ≤ a j := fun j => (abs_nonneg _).trans (hκ j)
  set ρ : ℝ := 2 * Real.exp 1 * r with hρ
  obtain ⟨K, hK⟩ := hU ρ (by positivity)
  refine ⟨max K 0, le_max_right _ _, fun n m hm => ?_⟩
  change |(n ! : ℝ)⁻¹ * ∑' j, κ j * symCMM M j n m| ≤ max K 0
  -- per sign point: Σ_j a_j |p_{j,n}(y_ε)| ≤ (n/(2e))^n max K 0
  have hpt : ∀ ε : Fin n → Bool, ∑' j, a j * |M j n (fun _ => ∑ i, sgn (ε i) • m i)| ≤
      ((n : ℝ) / (2 * Real.exp 1)) ^ n * max K 0 := by
    intro ε
    set y := ∑ i, sgn (ε i) • m i with hy
    have hyn : ‖y‖ ≤ n * r := norm_sign_sum_le m ε r hm
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hy0 : ‖y‖ ≤ ρ := by
        rw [hy]; simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]; positivity
      simp only [pow_zero, one_mul]
      exact (summable_tsum_le_of_ofReal_le (fun j => mul_nonneg (ha0 j) (abs_nonneg _))
        (hK 0 y hy0)).2
    · have hnp : (0 : ℝ) < n := by exact_mod_cast hn
      have he : 0 < 2 * Real.exp 1 := by positivity
      set z := ((2 * Real.exp 1) / n) • y with hz
      have hzr : ‖z‖ ≤ ρ := by
        rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos he hnp)]
        calc 2 * Real.exp 1 / n * ‖y‖ ≤ 2 * Real.exp 1 / n * (n * r) :=
              mul_le_mul_of_nonneg_left hyn (div_pos he hnp).le
          _ = ρ := by rw [hρ]; field_simp
      have hyz : y = ((n : ℝ) / (2 * Real.exp 1)) • z := by
        rw [hz, smul_smul, div_mul_div_comm, mul_comm (n : ℝ), div_self (by positivity), one_smul]
      have hsc : ∀ j, M j n (fun _ => y) = ((n : ℝ) / (2 * Real.exp 1)) ^ n * M j n (fun _ => z) := by
        intro j
        rw [hyz, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      have hc0 : 0 ≤ ((n : ℝ) / (2 * Real.exp 1)) ^ n := by positivity
      simp_rw [hsc, abs_mul, abs_of_nonneg hc0, mul_left_comm (a _), tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (summable_tsum_le_of_ofReal_le
        (fun j => mul_nonneg (ha0 j) (abs_nonneg _)) (hK n z hzr)).2 hc0
  -- summability of the majorants
  have hsε : ∀ ε : Fin n → Bool, Summable (fun j => a j * |M j n (fun _ => ∑ i, sgn (ε i) • m i)|) := by
    intro ε
    obtain ⟨K', hK'⟩ := hU _ (norm_nonneg (∑ i, sgn (ε i) • m i))
    exact (summable_tsum_le_of_ofReal_le (fun j => mul_nonneg (ha0 j) (abs_nonneg _))
      (hK' n _ le_rfl)).1
  have hmaj : Summable (fun j => ∑ ε : Fin n → Bool, a j * |M j n (fun _ => ∑ i, sgn (ε i) • m i)|) :=
    summable_sum (s := Finset.univ) fun ε _ => hsε ε
  have h1 : |∑' j, κ j * symCMM M j n m| ≤
      ∑' j, ∑ ε : Fin n → Bool, a j * |M j n (fun _ => ∑ i, sgn (ε i) • m i)| := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hmaj.hasSum fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, ← Finset.mul_sum]
    exact mul_le_mul (hκ j) (abs_symCMM_le M j n m) (abs_nonneg _) (ha0 j)
  rw [Summable.tsum_finsetSum fun ε _ => hsε ε] at h1
  have h2 : ∑ ε : Fin n → Bool, ∑' j, a j * |M j n (fun _ => ∑ i, sgn (ε i) • m i)| ≤
      2 ^ n * (((n : ℝ) / (2 * Real.exp 1)) ^ n * max K 0) := by
    refine (Finset.sum_le_sum fun ε _ => hpt ε).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n ! : ℝ)⁻¹)]
  have hfac : (n ! : ℝ)⁻¹ * (2 ^ n * (((n : ℝ) / (2 * Real.exp 1)) ^ n)) ≤ 1 := by
    have hpe := pow_le_factorial_mul_exp n
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [div_pow, mul_pow, inv_mul_le_iff₀ hf, mul_one]
    have hden : (0 : ℝ) < 2 ^ n * Real.exp 1 ^ n := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]
  calc (n ! : ℝ)⁻¹ * |∑' j, κ j * symCMM M j n m|
      ≤ (n ! : ℝ)⁻¹ * (2 ^ n * (((n : ℝ) / (2 * Real.exp 1)) ^ n * max K 0)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = ((n ! : ℝ)⁻¹ * (2 ^ n * (((n : ℝ) / (2 * Real.exp 1)) ^ n))) * max K 0 := by ring
    _ ≤ 1 * max K 0 := mul_le_mul_of_nonneg_right hfac (le_max_right _ _)
    _ = max K 0 := one_mul _


include hκ hU in
/-- the degree-`n` coefficient as a continuous multilinear map -/
def coeffCMM (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ :=
  (coeffML M κ a hκ hU n).mkContinuous (Classical.choose (coeffML_ball M κ a hκ hU 1 zero_le_one))
    (fun m => by
      rw [Real.norm_eq_abs]
      exact bound_of_unit _ (Classical.choose_spec (coeffML_ball M κ a hκ hU 1 zero_le_one)).1
        (fun m hm => (Classical.choose_spec (coeffML_ball M κ a hκ hU 1 zero_le_one)).2 n m hm) m)

include hκ hU in
theorem coeffCMM_apply (n : ℕ) (m : Fin n → E) :
    coeffCMM M κ a hκ hU n m = (n ! : ℝ)⁻¹ * ∑' j, κ j * symCMM M j n m := rfl

include hκ hU in
/-- the power series of the summed functional -/
def series : FormalMultilinearSeries ℝ E ℝ := fun n => coeffCMM M κ a hκ hU n

include hκ hU in
theorem series_radius : (series M κ a hκ hU).radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hr' : (0 : ℝ) < r := by
    have : 0 < r := pos_iff_ne_zero.2 hr0
    exact_mod_cast this
  obtain ⟨K, hK0, hK⟩ := coeffML_ball M κ a hκ hU r hr'.le
  refine FormalMultilinearSeries.le_radius_of_bound _ K fun n => ?_
  have hrn : (0 : ℝ) < (r : ℝ) ^ n := pow_pos hr' n
  have hb : ‖series M κ a hκ hU n‖ ≤ K / (r : ℝ) ^ n := by
    refine ContinuousMultilinearMap.opNorm_le_bound (div_nonneg hK0 hrn.le) fun m => ?_
    rw [Real.norm_eq_abs]
    refine bound_of_unit (coeffML M κ a hκ hU n) (div_nonneg hK0 hrn.le) (fun m hm => ?_) m
    have hsc := hK n (fun i => (r : ℝ) • m i) fun i => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr']
      exact (mul_le_of_le_one_right hr'.le (hm i))
    have he : coeffML M κ a hκ hU n (fun i => (r : ℝ) • m i) = (r : ℝ) ^ n * coeffML M κ a hκ hU n m := by
      rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [he, abs_mul, abs_of_pos hrn] at hsc
    rw [le_div_iff₀ hrn, mul_comm]
    exact hsc
  calc ‖series M κ a hκ hU n‖ * (r : ℝ) ^ n ≤ K / (r : ℝ) ^ n * (r : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hb hrn.le
    _ = K := div_mul_cancel₀ K hrn.ne'

include hκ hU in
/-- **entire power series** of `y ↦ Σ_j κ_j R_j(y)` -/
theorem hasFPowerSeriesOnBall_top (R : ℕ → E → ℝ)
    (hR : ∀ j y, R j y = ∑ n ∈ Finset.range (2 * j + 3), M j n (fun _ => y))
    (hZ : ∀ j n (y : E), 2 * j + 3 ≤ n → M j n (fun _ => y) = 0)
    (hTot : ∀ y : E, ∃ K : ℝ, ∑' j : ℕ, ENNReal.ofReal
      (a j * ∑ n ∈ Finset.range (2 * j + 3), |M j n (fun _ => y)|) ≤ ENNReal.ofReal K) :
    HasFPowerSeriesOnBall (fun y => ∑' j, κ j * R j y) (series M κ a hκ hU) 0 ⊤ := by
  have ha0 : ∀ j, 0 ≤ a j := fun j => (abs_nonneg _).trans (hκ j)
  refine ⟨by rw [series_radius], ENNReal.zero_lt_top, fun {y} _ => ?_⟩
  rw [zero_add]
  set f : ℕ × ℕ → ℝ := fun q => κ q.1 * M q.1 q.2 (fun _ => y) with hf
  set g : ℕ × ℕ → ℝ := fun q => a q.1 * |M q.1 q.2 (fun _ => y)| with hg
  have hrow0 : ∀ j n, n ∉ Finset.range (2 * j + 3) → M j n (fun _ => y) = 0 := fun j n hn =>
    hZ j n y (by simpa using hn)
  have hgs : Summable g := by
    refine (summable_prod_of_nonneg (fun q => mul_nonneg (ha0 _) (abs_nonneg _))).2 ⟨fun j => ?_, ?_⟩
    · exact summable_of_ne_finset_zero (s := Finset.range (2 * j + 3)) fun n hn => by
        simp [hrow0 j n hn]
    · have he : ∀ j, ∑' n, g (j, n) = a j * ∑ n ∈ Finset.range (2 * j + 3), |M j n (fun _ => y)| :=
        fun j => by
          rw [tsum_eq_sum (s := Finset.range (2 * j + 3)) fun n hn => by
            show a j * |M j n (fun _ => y)| = 0
            rw [hrow0 j n hn, abs_zero, mul_zero], Finset.mul_sum]
      obtain ⟨K, hK⟩ := hTot y
      exact (summable_tsum_le_of_ofReal_le (fun j => mul_nonneg (ha0 j)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hK).1.congr fun j => (he j).symm
  have hfs : Summable f := Summable.of_norm_bounded hgs fun q => by
    simp only [hf, hg, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hκ _) (abs_nonneg _)
  -- rows over `n` give the functional
  have h1 : HasSum (fun j => ∑' n, f (j, n)) (∑' q, f q) :=
    hfs.hasSum.prod_fiberwise fun j => (hfs.prod_factor j).hasSum
  have hrowj : ∀ j, ∑' n, f (j, n) = κ j * R j y := fun j => by
    rw [tsum_eq_sum (s := Finset.range (2 * j + 3)) fun n hn => by
      simp only [hf, hrow0 j n hn, mul_zero], hR, Finset.mul_sum]
  simp_rw [hrowj] at h1
  -- rows over `j` give the coefficients
  have hfs' : Summable (f ∘ Prod.swap) := hfs.comp_injective Prod.swap_injective
  have h2 : HasSum (fun n => ∑' j, (f ∘ Prod.swap) (n, j)) (∑' q, f q) := by
    have hh : HasSum (f ∘ Prod.swap) (∑' q, f q) :=
      (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hfs.hasSum
    exact hh.prod_fiberwise fun n => (hfs'.prod_factor n).hasSum
  have hcoef : ∀ n, series M κ a hκ hU n (fun _ => y) = ∑' j, (f ∘ Prod.swap) (n, j) := fun n => by
    change coeffCMM M κ a hκ hU n (fun _ => y) = _
    rw [coeffCMM_apply]
    simp_rw [symCMM_diag]
    simp only [hf, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have : (n ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    field_simp
  simp_rw [hcoef]
  have hV : ∑' q, f q = ∑' j, κ j * R j y := h1.tsum_eq.symm
  rw [← hV]
  exact h2

end

end NlsGge.Signed.Periodic.ScalarTails
