import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# FP-10 clause (3): generic series lemmas (hard-chain, round 38)

Pure real-analysis helpers, no project definitions:
* `sum_le_of_tail_le`, `summable_of_tail_le`: an `ENNReal` tail bound `Σ_{j>J} x_j ≤ ε` controls finite sums
  beyond `J` and gives summability of a nonnegative real sequence (summability is PROVED before any `tsum`
  is used as a value).
* `hasFDerivAt_series`: if every `R_j` is Fréchet differentiable on an open set and the common-direction
  derivative tails `Σ_{j>J} a_j |DR_j(y)[h]|` are uniformly small for `y ∈ s`, `‖h‖ ≤ 1`, and `Σ_j κ_j R_j(y)`
  converges (`|κ_j| ≤ a_j`), then `y ↦ Σ'_j κ_j R_j(y)` is Fréchet differentiable on `s`, its derivative being
  the operator-norm limit of the partial derivative sums (uniform Cauchy criterion,
  `hasFDerivAt_of_tendstoUniformlyOn`).
-/

set_option autoImplicit false
open scoped ENNReal Topology
open Filter Finset

namespace NlsGge.Signed.Periodic.ScalarTails

theorem sum_le_of_tail_le {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) {J : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∑' j : ℕ, (if J < j then ENNReal.ofReal (x j) else 0) ≤ ENNReal.ofReal ε)
    (u : Finset ℕ) (hu : ∀ j ∈ u, J < j) : ∑ j ∈ u, x j ≤ ε := by
  rw [← ENNReal.ofReal_le_ofReal_iff hε, ENNReal.ofReal_sum_of_nonneg (fun j _ => hx j)]
  calc ∑ j ∈ u, ENNReal.ofReal (x j) = ∑ j ∈ u, (if J < j then ENNReal.ofReal (x j) else 0) :=
        Finset.sum_congr rfl fun j hj => by rw [if_pos (hu j hj)]
    _ ≤ ∑' j : ℕ, (if J < j then ENNReal.ofReal (x j) else 0) := ENNReal.sum_le_tsum _
    _ ≤ ENNReal.ofReal ε := h

theorem summable_of_tail_le {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) {J : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∑' j : ℕ, (if J < j then ENNReal.ofReal (x j) else 0) ≤ ENNReal.ofReal ε) : Summable x := by
  refine summable_of_sum_range_le hx (c := ∑ j ∈ range (J + 1), x j + ε) fun n => ?_
  rw [← Finset.sum_filter_add_sum_filter_not (range n) (fun j => j ≤ J)]
  refine add_le_add ?_ (sum_le_of_tail_le hx hε h _ fun j hj => by
    simp only [Finset.mem_filter, not_le] at hj; exact hj.2)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => hx j)
  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
  omega

/-- Termwise differentiation of `Σ_j κ_j R_j` under uniformly small common-direction derivative tails. -/
theorem hasFDerivAt_series {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℕ → E → ℝ) (R' : ℕ → E → E →L[ℝ] ℝ) (κ a : ℕ → ℝ) (hκ : ∀ j, |κ j| ≤ a j)
    (s : Set E) (hs : IsOpen s) (hR : ∀ j, ∀ y ∈ s, HasFDerivAt (R j) (R' j y) y)
    (hsum : ∀ y ∈ s, Summable fun j => κ j * R j y)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ y ∈ s, ∀ h : E, ‖h‖ ≤ 1 →
      ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j * |R' j y h|) else 0) ≤ ENNReal.ofReal ε) :
    ∃ G : E → E →L[ℝ] ℝ, (∀ y ∈ s, HasFDerivAt (fun y => ∑' j, κ j * R j y) (G y) y) ∧
      ∀ y ∈ s, ∀ h : E,
        Tendsto (fun n => ∑ j ∈ range n, κ j * R' j y h) atTop (𝓝 (G y h)) := by
  have ha0 : ∀ j, 0 ≤ a j := fun j => (abs_nonneg _).trans (hκ j)
  set F : ℕ → E → E →L[ℝ] ℝ := fun n y => ∑ j ∈ range n, κ j • R' j y with hF
  -- finite blocks beyond `J₀` are small in operator norm
  have hblock : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → n ≤ m → ∀ y ∈ s,
      ‖F m y - F n y‖ ≤ ε := by
    intro ε hε
    obtain ⟨J₀, hJ₀⟩ := htail ε hε
    refine ⟨J₀ + 1, fun n m hn hnm y hy => ?_⟩
    have hdiff : F m y - F n y = ∑ j ∈ Finset.Ico n m, κ j • R' j y := by
      simp only [hF]
      rw [← Finset.sum_range_add_sum_Ico _ hnm, add_sub_cancel_left]
    rw [hdiff]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hε.le fun h hh => ?_
    rw [ContinuousLinearMap.sum_apply, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∀ j ∈ Finset.Ico n m, |(κ j • R' j y) h| ≤ a j * |R' j y h| := fun j _ => by
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hκ j) (abs_nonneg _)
    refine (Finset.sum_le_sum hle).trans ?_
    exact sum_le_of_tail_le (fun j => mul_nonneg (ha0 j) (abs_nonneg _)) hε.le
      (hJ₀ (n - 1) (by omega) y hy h hh.le) _ fun j hj => by
        simp only [Finset.mem_Ico] at hj; omega
  have hUC : UniformCauchySeqOn F atTop s := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hblock (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn y hy => ?_⟩
    rw [dist_eq_norm]
    rcases le_total n m with hnm | hmn
    · exact lt_of_le_of_lt (hN n m hn hnm y hy) (by linarith)
    · rw [norm_sub_rev]; exact lt_of_le_of_lt (hN m n hm hmn y hy) (by linarith)
  have hconv : ∀ y ∈ s, ∃ G, Tendsto (fun n => F n y) atTop (𝓝 G) := fun y hy =>
    cauchySeq_tendsto_of_complete (hUC.cauchySeq hy)
  classical
  let G : E → E →L[ℝ] ℝ := fun y => if hy : y ∈ s then Classical.choose (hconv y hy) else 0
  have hG : ∀ y ∈ s, Tendsto (fun n => F n y) atTop (𝓝 (G y)) := fun y hy => by
    simp only [G, dif_pos hy]; exact Classical.choose_spec (hconv y hy)
  have hTU : TendstoUniformlyOn F G atTop s := hUC.tendstoUniformlyOn_of_tendsto hG
  refine ⟨G, fun y hy => ?_, fun y hy h => ?_⟩
  · refine hasFDerivAt_of_tendstoUniformlyOn (f := fun n y => ∑ j ∈ range n, κ j * R j y) hs hTU
      (fun n x hx => ?_) (fun x hx => (hsum x hx).hasSum.tendsto_sum_nat) hy
    simp only [hF]
    exact HasFDerivAt.fun_sum fun j _ => (hR j x hx).const_mul (κ j)
  · have hev := ((ContinuousLinearMap.apply ℝ ℝ h).continuous.tendsto (G y)).comp (hG y hy)
    refine hev.congr fun n => ?_
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, hF, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]

end NlsGge.Signed.Periodic.ScalarTails
