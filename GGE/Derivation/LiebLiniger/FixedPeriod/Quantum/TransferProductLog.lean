import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Q1-019: the source power-series logarithm for the COMPLETE finite Bethe
transfer products, on either half-plane a fixed distance from the real axis.
No Bethe equation or root-location estimate is needed beyond real roots.
The logarithm is bound to its genuine HasSum Taylor series before any estimate
or product identification is used. This candidate is UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace LiebLiniger.FixedPeriod.Quantum

/-- `false` selects the plus product and `true` the minus product. -/
def transferLogSign (negative : Bool) : ℂ := if negative then -Complex.I else Complex.I

lemma norm_transferLogSign (negative : Bool) : ‖transferLogSign negative‖ = 1 := by
  cases negative <;> simp [transferLogSign]

/-- Literal local source increment ±i*epsilon/(zeta-k). -/
def transferLogIncrement (epsilon : ℝ) (root : ℝ) (zeta : ℂ) (negative : Bool) : ℂ :=
  transferLogSign negative * ((epsilon : ℂ) / (zeta - (root : ℂ)))

/-- The empirical Cauchy transform of ALL roots, with its actual epsilon mass. -/
def transferCauchySum {N : ℕ} (epsilon : ℝ) (roots : Fin N → ℝ) (zeta : ℂ) : ℂ :=
  ∑ a : Fin N, (epsilon : ℂ) / (zeta - (roots a : ℂ))

/-- The sum of local logarithms, never the principal log of the full product.
The spectral estimate below earns the branch's convergent Taylor HasSum. -/
def transferLogSum {N : ℕ} (epsilon : ℝ) (roots : Fin N → ℝ)
    (zeta : ℂ) (negative : Bool) : ℂ :=
  ∑ a : Fin N, Complex.log (1 + transferLogIncrement epsilon (roots a) zeta negative)

/-- The actual COMPLETE source finite product, including the empty product. -/
def transferRootProduct {N : ℕ} (epsilon : ℝ) (roots : Fin N → ℝ)
    (zeta : ℂ) (negative : Bool) : ℂ :=
  ∏ a : Fin N, (1 + transferLogIncrement epsilon (roots a) zeta negative)

/-- Real roots cannot approach a complex spectral point closer than its
imaginary height. This is uniform in every real root and both signs. -/
lemma norm_transferLogIncrement_le (epsilon eta root : ℝ) (zeta : ℂ)
    (negative : Bool) (hepsilon : 0 < epsilon) (heta : 0 < eta)
    (hzeta : eta ≤ |zeta.im|) :
    ‖transferLogIncrement epsilon root zeta negative‖ ≤ epsilon / eta := by
  have hd : eta ≤ ‖zeta - (root : ℂ)‖ := by
    apply hzeta.trans
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      Complex.abs_im_le_norm (zeta - (root : ℂ))
  rw [transferLogIncrement, norm_mul, norm_transferLogSign, one_mul, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hepsilon]
  exact div_le_div_of_nonneg_left hepsilon.le heta hd

/-- Explicit source branch identification. Every factor lies in the disk
|w|<1/2, where log(1+w) is exactly its convergent power series. -/
theorem transfer_log_powerSeries_and_exp_product {N : ℕ}
    (epsilon eta : ℝ) (roots : Fin N → ℝ) (zeta : ℂ) (negative : Bool)
    (heta : 0 < eta) (hepsilon : 0 < epsilon) (hsmall : epsilon < eta/2)
    (hzeta : eta ≤ |zeta.im|) :
    (∀ a : Fin N, HasSum
      (fun j : ℕ => (-1 : ℂ) ^ (j+1) *
        (transferLogIncrement epsilon (roots a) zeta negative) ^ j / (j : ℂ))
      (Complex.log (1 + transferLogIncrement epsilon (roots a) zeta negative))) ∧
    Complex.exp (transferLogSum epsilon roots zeta negative) =
      transferRootProduct epsilon roots zeta negative := by
  have hratio : epsilon / eta < 1/2 := (div_lt_iff₀ heta).mpr (by linarith)
  have hw (a : Fin N) : ‖transferLogIncrement epsilon (roots a) zeta negative‖ < 1 :=
    (norm_transferLogIncrement_le epsilon eta (roots a) zeta negative
      hepsilon heta hzeta).trans_lt (hratio.trans (by norm_num))
  refine ⟨fun a => Complex.hasSum_taylorSeries_log (hw a), ?_⟩
  rw [transferLogSum, transferRootProduct, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro a ha
  exact Complex.exp_log (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (hw a)))

/-- Scalar Taylor remainder on the earned half disk. The existing Mathlib
Taylor estimate is for the SAME power-series branch, by the preceding HasSum. -/
lemma norm_transferLog_remainder_le (epsilon eta root : ℝ) (zeta : ℂ)
    (negative : Bool) (heta : 0 < eta) (hepsilon : 0 < epsilon)
    (hsmall : epsilon < eta/2) (hzeta : eta ≤ |zeta.im|) :
    ‖Complex.log (1 + transferLogIncrement epsilon root zeta negative) -
      transferLogIncrement epsilon root zeta negative‖ ≤ 2 * (epsilon / eta) ^ 2 := by
  let w := transferLogIncrement epsilon root zeta negative
  have hn : ‖w‖ ≤ epsilon / eta :=
    norm_transferLogIncrement_le epsilon eta root zeta negative hepsilon heta hzeta
  have hratio : epsilon / eta < 1/2 := (div_lt_iff₀ heta).mpr (by linarith)
  have hw : ‖w‖ < 1 := hn.trans_lt (hratio.trans (by norm_num))
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (sub_pos.mpr hw) (by norm_num : (0 : ℝ) < 2)]
    linarith only [hn, hratio]
  have hmul : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ ≤ ‖w‖ ^ 2 * 2 :=
    mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
  have hsq : ‖w‖ ^ 2 ≤ (epsilon / eta) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg w) hn 2
  calc
    ‖Complex.log (1 + w) - w‖ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 :=
      Complex.norm_log_one_add_sub_self_le hw
    _ ≤ 2 * (epsilon / eta) ^ 2 := by nlinarith only [hmul, hsq, sq_nonneg (epsilon/eta)]

/-- Whole Q1-019 source estimate, with constant 2 fixed before every epsilon,
root family, mass, spectral point and sign. No compactness restriction beyond
the source imaginary-height separation is imposed; M may be zero. -/
theorem transfer_log_remainder {N : ℕ} (epsilon eta M : ℝ)
    (roots : Fin N → ℝ) (zeta : ℂ) (negative : Bool)
    (heta : 0 < eta) (hepsilon : 0 < epsilon) (hsmall : epsilon < eta/2)
    (hzeta : eta ≤ |zeta.im|) (hmass : epsilon * (N : ℝ) ≤ M) :
    ‖transferLogSum epsilon roots zeta negative -
      transferLogSign negative * transferCauchySum epsilon roots zeta‖ ≤
        2 * (epsilon / eta) ^ 2 * (N : ℝ) ∧
    2 * (epsilon / eta) ^ 2 * (N : ℝ) ≤ (2 / eta ^ 2) * epsilon * M := by
  have heq : transferLogSum epsilon roots zeta negative -
      transferLogSign negative * transferCauchySum epsilon roots zeta =
      ∑ a : Fin N, (Complex.log (1 + transferLogIncrement epsilon (roots a) zeta negative) -
        transferLogIncrement epsilon (roots a) zeta negative) := by
    simp only [transferLogSum, transferCauchySum, transferLogIncrement,
      Finset.mul_sum, Finset.sum_sub_distrib]
  constructor
  · rw [heq]
    calc
      ‖∑ a : Fin N, (Complex.log (1 + transferLogIncrement epsilon (roots a) zeta negative) -
          transferLogIncrement epsilon (roots a) zeta negative)‖ ≤
          ∑ a : Fin N, ‖Complex.log (1 + transferLogIncrement epsilon (roots a) zeta negative) -
            transferLogIncrement epsilon (roots a) zeta negative‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin N, 2 * (epsilon / eta) ^ 2 :=
        Finset.sum_le_sum fun a ha =>
          norm_transferLog_remainder_le epsilon eta (roots a) zeta negative
            heta hepsilon hsmall hzeta
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · have hC : 0 ≤ 2 * epsilon / eta ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) hepsilon.le) (sq_nonneg _)
    have h := mul_le_mul_of_nonneg_left hmass hC
    convert h using 1 <;> field_simp [heta.ne'] <;> ring

end LiebLiniger.FixedPeriod.Quantum
