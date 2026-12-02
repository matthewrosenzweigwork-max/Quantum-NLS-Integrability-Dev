import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega

/-! The full nonnegative occupation-space Euler identity. This Mathlib-only
leaf isolates the finite-product/exhaustion argument from physical weight imports.
The ambient namespace keeps the archived physical candidate byte-for-byte intact. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Spectral.GenericOccupationPartition
open scoped ENNReal BigOperators

/-- Finite products of nonnegative series, with no summability assumption hidden
by real totalization. This is the finite geometric-product step of S5-002. -/
lemma ennreal_tsum_fin_product {α : Type*} (N : ℕ) (f : Fin N → α → ℝ≥0∞) :
    (∑' g : Fin N → α, ∏ i, f i (g i)) = ∏ i, ∑' a, f i a := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => α)).tsum_eq
      (fun g => ∏ i, f i (g i))]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod (f := fun (a : α) (g : Fin N → α) =>
      f 0 a * ∏ i, f i.succ (g i))]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ih]

lemma ennreal_tsum_fintype_product {ι α : Type*} [Fintype ι] (f : ι → α → ℝ≥0∞) :
    (∑' g : ι → α, ∏ i, f i (g i)) = ∏ i, ∑' a, f i a := by
  classical
  let e := Fintype.equivFin ι
  let eg := Equiv.arrowCongr e (Equiv.refl α)
  calc
    _ = ∑' g : Fin (Fintype.card ι) → α, ∏ i : ι, f i (g (e i)) :=
      (eg.symm.tsum_eq (fun g => ∏ i, f i (g i))).symm
    _ = ∑' g : Fin (Fintype.card ι) → α, ∏ j, f (e.symm j) (g j) := by
      apply tsum_congr
      intro g
      exact Fintype.prod_equiv e _ _ (fun i => by simp only [Equiv.symm_apply_apply])
    _ = ∏ j, ∑' a, f (e.symm j) a := ennreal_tsum_fin_product _ _
    _ = _ := (Fintype.prod_equiv e _ _ (fun i => by simp only [Equiv.symm_apply_apply])).symm

/-- Positive multiplicities enumerate the nonzero coordinates of a support exactly. -/
def positiveMultiplicityEquiv : ℕ ≃ {n : ℕ // n ≠ 0} where
  toFun n := ⟨n + 1, Nat.succ_ne_zero n⟩
  invFun n := n.1 - 1
  left_inv n := by simp only [Nat.add_sub_cancel]
  right_inv n := by apply Subtype.ext; have hn := n.2; dsimp; omega

/-- Regrouping the full Finsupp sum by its exact support is equivalent to
exhausting the occupation space by finite mode sets: every configuration occurs
once, with every positive multiplicity retained. -/
lemma ennreal_finsupp_sum_by_support (Q : ℤ → ℝ≥0∞) :
    (∑' n : ℤ →₀ ℕ, ∏ m ∈ n.support, Q m ^ n m) =
      ∑' s : Finset ℤ, ∏ m ∈ s, ∑' k : {n : ℕ // n ≠ 0}, Q m ^ k.1 := by
  classical
  let e : (ℤ →₀ ℕ) ≃ Σ s : Finset ℤ, (s → {n : ℕ // n ≠ 0}) :=
    finsuppEquivDFinsupp.trans DFinsupp.sigmaFinsetFunEquiv
  let F : (ℤ →₀ ℕ) → ℝ≥0∞ := fun n => ∏ m ∈ n.support, Q m ^ n m
  let G : (Σ s : Finset ℤ, (s → {n : ℕ // n ≠ 0})) → ℝ≥0∞ :=
    fun t => ∏ m : t.1, Q m.1 ^ (t.2 m).1
  have he (n : ℤ →₀ ℕ) : F n = G (e n) := by
    change (∏ m ∈ n.support, Q m ^ n m) =
      ∏ m : n.toDFinsupp.support, Q m.1 ^ n m.1
    rw [toDFinsupp_support]
    exact (Finset.prod_coe_sort n.support (fun m => Q m ^ n m)).symm
  have hreindex : (∑' n : ℤ →₀ ℕ, F n) = ∑' t, G t := by
    exact (tsum_congr he).trans (e.tsum_eq G)
  change (∑' n : ℤ →₀ ℕ, F n) = _
  rw [hreindex]
  change (∑' t : Σ s : Finset ℤ, (s → {n : ℕ // n ≠ 0}),
    ∏ m : t.1, Q m.1 ^ (t.2 m).1) = _
  rw [ENNReal.tsum_sigma (fun (s : Finset ℤ) (g : s → {n : ℕ // n ≠ 0}) =>
    ∏ m : s, Q m.1 ^ (g m).1)]
  apply tsum_congr
  intro s
  exact (ennreal_tsum_fintype_product
    (fun (m : s) (k : {n : ℕ // n ≠ 0}) => Q m.1 ^ k.1)).trans
      (Finset.prod_coe_sort s (fun m : ℤ => ∑' k : {n : ℕ // n ≠ 0}, Q m ^ k.1))

/-- The infinite geometric-product identity on exactly the full occupation
carrier. Both sides are nonnegative extended values before proving finiteness. -/
theorem ennreal_geometric_finsupp_product (Q : ℤ → ℝ≥0∞) :
    (∏' m : ℤ, (1 - Q m)⁻¹) = ∑' n : ℤ →₀ ℕ, ∏ m ∈ n.support, Q m ^ n m := by
  have hmode (m : ℤ) : 1 + (∑' k : {n : ℕ // n ≠ 0}, Q m ^ k.1) = (1 - Q m)⁻¹ := by
    rw [← positiveMultiplicityEquiv.tsum_eq (fun k => Q m ^ k.1)]
    change 1 + (∑' k : ℕ, Q m ^ (k + 1)) = (1 - Q m)⁻¹
    simpa only [pow_zero, ENNReal.tsum_geometric] using
      (tsum_eq_zero_add' (f := fun k : ℕ => Q m ^ k) ENNReal.summable).symm
  calc
    _ = ∏' m : ℤ, (1 + ∑' k : {n : ℕ // n ≠ 0}, Q m ^ k.1) :=
      tprod_congr (fun m => (hmode m).symm)
    _ = ∑' s : Finset ℤ, ∏ m ∈ s, ∑' k : {n : ℕ // n ≠ 0}, Q m ^ k.1 :=
      tprod_one_add ENNReal.summable
    _ = _ := (ennreal_finsupp_sum_by_support Q).symm

/-- The source elementary logarithm bound outside its finite exceptional set. -/
lemma neg_log_one_sub_le_twice {q : ℝ} (hq : 0 ≤ q) (hsmall : q ≤ 1 / 2) :
    0 ≤ -Real.log (1 - q) ∧ -Real.log (1 - q) ≤ 2 * q := by
  have hd : 0 < 1 - q := by linarith only [hsmall]
  constructor
  · exact neg_nonneg.mpr (Real.log_nonpos hd.le (by linarith only [hq]))
  · calc
      -Real.log (1 - q) ≤ (1 - q)⁻¹ - 1 := by
        simpa only [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
      _ = q / (1 - q) := by field_simp; ring
      _ ≤ 2 * q := (div_le_iff₀ hd).mpr (by nlinarith only [hq, hsmall])

/-- Explicit summable ratios fund the mode logarithms before product evaluation. -/
lemma summable_mode_log (q : ℤ → ℝ) (hq : ∀ m, 0 ≤ q m) (hs : Summable q) :
    Summable (fun m : ℤ => -Real.log (1 - q m)) := by
  apply (hs.mul_left 2).of_norm_bounded_eventually
  filter_upwards [hs.tendsto_cofinite_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with m hm
  have hb := neg_log_one_sub_le_twice (hq m) hm
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2

/-- The source ratio hypotheses give an actual finite nonnegative product;
no partition finiteness or occupation-sum conclusion is assumed. -/
theorem geometric_product_finite (q : ℤ → ℝ) (hq : ∀ m, 0 ≤ q m)
    (hlt : ∀ m, q m < 1) (hs : Summable q) :
    (∏' m : ℤ, ENNReal.ofReal ((1 - q m)⁻¹)) < ⊤ ∧
      1 ≤ ∏' m : ℤ, ENNReal.ofReal ((1 - q m)⁻¹) := by
  let f : ℤ → ℝ := fun m => (1 - q m)⁻¹
  have hfpos (m : ℤ) : 0 < f m := inv_pos.mpr (sub_pos.mpr (hlt m))
  have hfone (m : ℤ) : 1 ≤ f m :=
    (one_le_inv₀ (sub_pos.mpr (hlt m))).mpr (by linarith only [hq m])
  have hlogs : Summable (fun m => Real.log (f m)) := by
    simpa only [f, Real.log_inv] using summable_mode_log q hq hs
  have hp : Multipliable f := Real.multipliable_of_summable_log hfpos hlogs
  have hEone (m : ℤ) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (f m) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hfone m)
  have hpE : Multipliable (fun m => ENNReal.ofReal (f m)) :=
    ⟨_, hasProd_of_isLUB_of_one_le _ hEone isLUB_iSup⟩
  have hbound : (∏' m : ℤ, ENNReal.ofReal (f m)) ≤ ENNReal.ofReal (∏' m, f m) := by
    apply hpE.tprod_le_of_prod_le
    intro s
    rw [← ENNReal.ofReal_prod_of_nonneg (fun m _ => (hfpos m).le)]
    exact ENNReal.ofReal_le_ofReal (hp.prod_le_tprod_of_nonneg (s := s)
      (fun m _ => (hfpos m).le) (fun m _ => hfone m))
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top, one_le_tprod hEone⟩

/-- The exact full Finsupp occupation sum is finite for explicit summable
geometric ratios. This is the scalar core consumed by the physical Gaussian bound. -/
theorem geometric_finsupp_partition_finite (q : ℤ → ℝ) (hq : ∀ m, 0 ≤ q m)
    (hlt : ∀ m, q m < 1) (hs : Summable q) :
    (∏' m : ℤ, (1 - ENNReal.ofReal (q m))⁻¹) < ⊤ ∧
      (∑' n : ℤ →₀ ℕ, ∏ m ∈ n.support, ENNReal.ofReal (q m) ^ n m) < ⊤ := by
  have hf (m : ℤ) : ENNReal.ofReal ((1 - q m)⁻¹) =
      (1 - ENNReal.ofReal (q m))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (sub_pos.mpr (hlt m)),
      ENNReal.ofReal_sub _ (hq m), ENNReal.ofReal_one]
  have hp : (∏' m : ℤ, (1 - ENNReal.ofReal (q m))⁻¹) < ⊤ := by
    rw [← tprod_congr hf]
    exact (geometric_product_finite q hq hlt hs).1
  exact ⟨hp, (ennreal_geometric_finsupp_product (fun m => ENNReal.ofReal (q m))) ▸ hp⟩

end LiebLiniger.FixedPeriod.Spectral.GenericOccupationPartition
