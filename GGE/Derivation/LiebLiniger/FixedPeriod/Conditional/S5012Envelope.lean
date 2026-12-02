/-
`LLFP-S5-012` (CONDITIONAL node; support-only, no ledger credit), contract-free part: the integrable majorant `G_P`.

Source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.763-769 (`sp:eq:chargeenvelope`,
proof of `sp:cor:charges`): "For `j >= 1`, `eps sum_a |k_a|^(2j) <= 2^(2j-1) (sum_m |xi_m|^(2j) E_m + (4^j/L^j) M^(j+1))`;
for `j = 0` the bound is `M`.  The variables on the right have moments of every order.  Hence every polynomial in a fixed
finite vector has a common integrable majorant."

This module has NO Birkhoff contract: it builds
* `chargeBound L E j` (the envelope of the `j`-th even charge, with the weighted action sum
  `sum_m (1 + xi_m^2)^j E_m >= sum_m |xi_m|^(2j) E_m` as label energy),
* `polyMajorant P B = sum_nu |c_nu| prod_j B_j^(nu_j)` (absolute coefficients, nonnegative envelopes),
* the closure of "all finite moments under `P_W`" under sums, products, absolute values,
* `chargePolyEnvelope L P = polyMajorant P (chargeBound L E .)`: nonnegative everywhere, all moments of every finite order under
  `fullWeightActionLaw b L = P_W` (S4-020 `polynomial_actions_all_moments`, `mass_energy_fullWeight_all_moments`),
* the finite-`eps` bound `|P(q_eps(E))| <= G_P(E)` for EVERY admissible `E` and EVERY `eps > 0` (S5-011 `spectral_charge_envelope_*`).
Aux names `LLFPCond_aux_S5012_*`.
-/
import LiebLiniger.FixedPeriod.Spectral.ChargeEnvelope
import LiebLiniger.FixedPeriod.Spectral.ProbabilityEnvelope
import LiebLiniger.FixedPeriod.PhysicalQuantileCore
import Mathlib.Topology.Algebra.MvPolynomial

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

set_option linter.unusedSectionVars false

open MeasureTheory
open scoped BigOperators NNReal ENNReal
open LiebLiniger.FixedPeriod.Spectral NlsGge NlsGge.Weights

/-! ### "All finite moments" and its closure properties -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- `f` is measurable and `|f|^p` is integrable for every real `p >= 0` (finite moments of every order). -/
def S5012AllMoments (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∀ p : ℝ, 0 ≤ p → Integrable (fun x => |f x| ^ p) μ

variable {μ}

theorem S5012AllMoments.const (c : ℝ) : S5012AllMoments μ (fun _ : Ω => c) :=
  ⟨measurable_const, fun _ _ => integrable_const _⟩

theorem S5012AllMoments.abs {f : Ω → ℝ} (h : S5012AllMoments μ f) : S5012AllMoments μ (fun x => |f x|) :=
  ⟨h.1.abs, fun p hp => by simpa only [abs_abs] using h.2 p hp⟩

theorem S5012AllMoments.mul {f g : Ω → ℝ} (hf : S5012AllMoments μ f) (hg : S5012AllMoments μ g) :
    S5012AllMoments μ (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun p hp => ?_⟩
  have h2 := (hf.2 (2 * p) (by positivity)).add (hg.2 (2 * p) (by positivity))
  refine h2.mono' ((hf.1.mul hg.1).abs.pow_const p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hx : 0 ≤ |f x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  have hy : 0 ≤ |g x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  have ex : |f x| ^ (2 * p) = (|f x| ^ p) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (abs_nonneg _), Real.rpow_two]
  have ey : |g x| ^ (2 * p) = (|g x| ^ p) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (abs_nonneg _), Real.rpow_two]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  show |f x| ^ p * |g x| ^ p ≤ |f x| ^ (2 * p) + |g x| ^ (2 * p)
  rw [ex, ey]
  nlinarith [sq_nonneg (|f x| ^ p - |g x| ^ p), mul_nonneg hx hy]

theorem LLFPCond_aux_S5012_add_rpow_le (a b p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (add_nonneg ha hb) h1 hp
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha)] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _))
  have ha' : 0 ≤ a ^ p := Real.rpow_nonneg ha _
  have hb' : 0 ≤ b ^ p := Real.rpow_nonneg hb _
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

theorem S5012AllMoments.add {f g : Ω → ℝ} (hf : S5012AllMoments μ f) (hg : S5012AllMoments μ g) :
    S5012AllMoments μ (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun p hp => ?_⟩
  have h2 := ((hf.2 p hp).add (hg.2 p hp)).const_mul ((2 : ℝ) ^ p)
  refine h2.mono' ((hf.1.add hg.1).abs.pow_const p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp).trans
    (LLFPCond_aux_S5012_add_rpow_le _ _ p (abs_nonneg _) (abs_nonneg _) hp)

theorem S5012AllMoments.pow {f : Ω → ℝ} (hf : S5012AllMoments μ f) (n : ℕ) :
    S5012AllMoments μ (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using S5012AllMoments.const (μ := μ) (1 : ℝ)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem S5012AllMoments.sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (h : ∀ i ∈ s, S5012AllMoments μ (f i)) : S5012AllMoments μ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using S5012AllMoments.const (μ := μ) (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem S5012AllMoments.prod {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (h : ∀ i ∈ s, S5012AllMoments μ (f i)) : S5012AllMoments μ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using S5012AllMoments.const (μ := μ) (1 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A nonnegative-valued measurable `G` with all moments: the genuine moments `G^p`. -/
theorem S5012AllMoments.integrable_rpow {f : Ω → ℝ} (hf : S5012AllMoments μ f) (h0 : ∀ x, 0 ≤ f x)
    (p : ℝ) (hp : 0 ≤ p) : Integrable (fun x => f x ^ p) μ := by
  refine (hf.2 p hp).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [abs_of_nonneg (h0 x)]

end Moments

/-! ### The polynomial majorant -/

section Majorant

variable {σ : Type*} [Fintype σ]

/-- `sum_nu |c_nu| prod_j B_j^(nu_j)`: the polynomial with absolute coefficients evaluated at the nonnegative envelopes. -/
def polyMajorant (P : MvPolynomial σ ℂ) (B : σ → ℝ) : ℝ :=
  ∑ ν ∈ P.support, ‖P.coeff ν‖ * ∏ i, B i ^ (ν i)

theorem polyMajorant_nonneg (P : MvPolynomial σ ℂ) (B : σ → ℝ) (hB : ∀ i, 0 ≤ B i) :
    0 ≤ polyMajorant P B :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hB i) _)

/-- Replacing absolute coefficients and nonnegative envelopes: `|P(x)| <= sum_nu |c_nu| prod B_i^(nu_i)` when `|x_i| <= B_i`. -/
theorem norm_eval_le_polyMajorant (P : MvPolynomial σ ℂ) (x : σ → ℂ) (B : σ → ℝ)
    (hx : ∀ i, ‖x i‖ ≤ B i) : ‖MvPolynomial.eval x P‖ ≤ polyMajorant P B := by
  rw [MvPolynomial.eval_eq']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_) (norm_nonneg _)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _

theorem polyMajorant_allMoments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : MvPolynomial σ ℂ) (B : σ → Ω → ℝ) (hB : ∀ i, S5012AllMoments μ (B i)) :
    S5012AllMoments μ (fun x => polyMajorant P (fun i => B i x)) := by
  unfold polyMajorant
  refine S5012AllMoments.sum _ fun ν _ => ?_
  exact (S5012AllMoments.const _).mul (S5012AllMoments.prod _ fun i _ => (hB i).pow _)

end Majorant

/-! ### The envelope of the `j`-th even charge -/

section Charge

/-- Total mass `M = sum_m E_m` (real `tsum`; finite on the admissible set). -/
def chargeMass (E : ℤ → ℝ) : ℝ := ∑' m : ℤ, E m

/-- Label energy with the weight `(1 + xi_m^2)^j >= |xi_m|^(2j)`: `sum_m (1 + xi_m^2)^j E_m`. -/
def chargeLabelSum (L : ℝ) (j : ℕ) (E : ℤ → ℝ) : ℝ :=
  realWeightedActionSum (polynomialActionCoefficients L (j : ℝ)) E

/-- The source envelope of the `j`-th even charge `eps sum_a k_a^(2j)`: `M` for `j = 0`, and for `j >= 1`
`2^(2j-1) (sum_m (1 + xi_m^2)^j E_m + (4^j/L^j) M^(j+1))`; absolute values make it nonnegative for every `E`
(they are the identity on the admissible nonnegative `E`). -/
def chargeBound (L : ℝ) (E : ℤ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then |chargeMass E|
  else (2 : ℝ) ^ (2 * j - 1) * (|chargeLabelSum L j E| + (4 : ℝ) ^ j / L ^ j * |chargeMass E| ^ (j + 1))

theorem chargeBound_nonneg {L : ℝ} (hL : 0 < L) (E : ℤ → ℝ) (j : ℕ) : 0 ≤ chargeBound L E j := by
  unfold chargeBound
  split_ifs
  · exact abs_nonneg _
  · positivity

/-- `P_W`-moments of the mass and label energy: all finite orders, by S4-020. -/
theorem chargeMass_allMoments {c : ℕ → ℝ} (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L) :
    S5012AllMoments (fullWeightActionLaw b L) (chargeMass) := by
  have hfun : chargeMass = realWeightedActionSum massActionCoefficients := by
    funext E
    unfold chargeMass realWeightedActionSum massActionCoefficients
    simp
  rw [hfun]
  refine ⟨realWeightedActionSum_measurable _, fun p hp => ?_⟩
  refine (weighted_actions_all_moments b L _ (mass_action_ratio_summable b L hL) p hp).congr ?_
  filter_upwards [realWeightedActionSum_nonnegative_ae b L massActionCoefficients] with E hE
  simp only [abs_of_nonneg hE]

theorem chargeLabelSum_allMoments {c : ℕ → ℝ} (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L) (j : ℕ) :
    S5012AllMoments (fullWeightActionLaw b L) (chargeLabelSum L j) := by
  refine ⟨realWeightedActionSum_measurable _, fun p hp => ?_⟩
  refine (weighted_actions_all_moments b L _ (polynomial_action_ratio_summable b L hL (j : ℝ)) p hp).congr ?_
  filter_upwards [realWeightedActionSum_nonnegative_ae b L (polynomialActionCoefficients L (j : ℝ))] with E hE
  simp only [chargeLabelSum, abs_of_nonneg hE]

theorem chargeBound_allMoments {c : ℕ → ℝ} (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L) (j : ℕ) :
    S5012AllMoments (fullWeightActionLaw b L) (fun E => chargeBound L E j) := by
  have hM := chargeMass_allMoments b L hL
  have hS := chargeLabelSum_allMoments b L hL j
  unfold chargeBound
  by_cases hj : j = 0
  · simpa only [hj, ite_true] using hM.abs
  · simp only [hj, ite_false]
    exact (S5012AllMoments.const _).mul (hS.abs.add ((S5012AllMoments.const _).mul (hM.abs.pow _)))

end Charge

/-! ### The majorant `G_P` -/

section Envelope

variable {c : ℕ → ℝ} (b : CoefficientBounds c) (L : ℝ) (F : Finset ℕ)

/-- `G_P(E) = sum_nu |c_nu| prod_{j in F} B_j(E)^(nu_j)`: absolute coefficients, nonnegative envelopes of the charges. -/
def chargePolyEnvelope (P : MvPolynomial F ℂ) (E : ℤ → ℝ) : ℝ :=
  polyMajorant P (fun j : F => chargeBound L E j)

theorem chargePolyEnvelope_nonneg (hL : 0 < L) (P : MvPolynomial F ℂ) (E : ℤ → ℝ) :
    0 ≤ chargePolyEnvelope L F P E :=
  polyMajorant_nonneg P _ fun j => chargeBound_nonneg hL E j

/-- `G_P` has finite moments of every order under `P_W` (S4-020 + closure; the Hölder step is the product closure). -/
theorem chargePolyEnvelope_moments (hL : 0 < L) (P : MvPolynomial F ℂ) (p : ℝ) (hp : 0 ≤ p) :
    Integrable (fun E => chargePolyEnvelope L F P E ^ p) (fullWeightActionLaw b L) :=
  (polyMajorant_allMoments P (fun (j : F) (E : ℤ → ℝ) => chargeBound L E j)
    fun j => chargeBound_allMoments b L hL j).integrable_rpow (chargePolyEnvelope_nonneg L F hL P) p hp

end Envelope

/-! ### The finite-`eps` bound -/

section FiniteEps

open LiebLiniger.FixedPeriod.PhysicalQuantiles

/-- The admissible action data of the node (`E >= 0`, `S_W(E) < oo`). -/
def admissibleActions (L : ℝ) (hL : 0 < L) {c : ℕ → ℝ} (b : CoefficientBounds c) (E : ℤ → ℝ)
    (hE : ∀ m, 0 ≤ E m)
    (hS : Summable (fun m : ℤ => weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))) : Actions :=
  ⟨L, hL, c, b, E, hE, hS⟩

/-- The finite-`eps` even charge `q_eps(E)_j = eps sum_{a=1}^{N_eps} k_a^(2j)` over the exact ordered Bethe roots
(`Actions.roots`, the S1-010 canonical roots of the floor-occupation configuration). -/
def quantumCharge (D : Actions) (j : ℕ) (ε : ℝ) (hε : 0 < ε) : ℝ :=
  ε * ∑ a : Fin (D.count ε), (D.roots ε hε a) ^ (2 * j)

theorem quantumCharge_nonneg (D : Actions) (j : ℕ) (ε : ℝ) (hε : 0 < ε) : 0 ≤ quantumCharge D j ε hε :=
  mul_nonneg hε.le (Finset.sum_nonneg fun a _ => by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)

/-- Single-charge envelope: `eps sum_a k_a^(2j) <= chargeBound` for every admissible `E`, every `eps > 0` (S5-011). -/
theorem quantumCharge_le_chargeBound (L : ℝ) (hL : 0 < L) {c : ℕ → ℝ} (b : CoefficientBounds c) (E : ℤ → ℝ)
    (hE : ∀ m, 0 ≤ E m)
    (hS : Summable (fun m : ℤ => weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    |quantumCharge (admissibleActions L hL b E hE hS) j ε hε| ≤ chargeBound L E j := by
  rw [abs_of_nonneg (quantumCharge_nonneg _ _ _ _)]
  have hM0 : 0 ≤ chargeMass E := tsum_nonneg hE
  unfold chargeBound
  by_cases hj : j = 0
  · simp only [hj, ite_true]
    have h := spectral_charge_envelope_zero b L hL E hE hS ε hε
    dsimp only at h
    refine le_trans ?_ (le_abs_self _)
    unfold quantumCharge
    simpa only [hj, mul_zero, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] using (show ε * ∑ a : Fin ((admissibleActions L hL b E hE hS).count ε),
        |(admissibleActions L hL b E hE hS).roots ε hε a| ^ (2 * 0) ≤ chargeMass E from h)
  · simp only [hj, ite_false]
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have h := spectral_charge_envelope_pos b L hL E hE hS ε hε j hj1
    dsimp only at h
    have hlab : (∑' m : ℤ, (2 * Real.pi * (m : ℝ) / L) ^ (2 * j) * E m) ≤ chargeLabelSum L j E := by
      have hsum := Spectral.admissible_polynomial_moments b L hL E hE hS (j : ℝ)
      have hnn : ∀ m : ℤ, 0 ≤ (2 * Real.pi * (m : ℝ) / L) ^ (2 * j) := fun m => by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hle : ∀ m : ℤ, (2 * Real.pi * (m : ℝ) / L) ^ (2 * j) * E m ≤
          (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ (j : ℝ) * E m := by
        intro m
        refine mul_le_mul_of_nonneg_right ?_ (hE m)
        rw [Real.rpow_natCast, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) j
      have hsum' : Summable (fun m : ℤ => (2 * Real.pi * (m : ℝ) / L) ^ (2 * j) * E m) :=
        hsum.of_nonneg_of_le (fun m => mul_nonneg (hnn m) (hE m)) hle
      exact hsum'.tsum_le_tsum hle hsum
    have hS0 : 0 ≤ chargeLabelSum L j E := by
      refine tsum_nonneg fun m => mul_nonneg ?_ (hE m)
      exact NNReal.coe_nonneg _
    have habs : ∀ k : ℝ, |k| ^ (2 * j) = k ^ (2 * j) := fun k => (even_two_mul j).pow_abs k
    simp only [habs] at h
    unfold quantumCharge
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : (∑' m : ℤ, (2 * Real.pi * (m : ℝ) / L) ^ (2 * j) * E m) ≤ |chargeLabelSum L j E| :=
      hlab.trans (le_abs_self _)
    have h2 : (4 : ℝ) ^ j / L ^ j * chargeMass E ^ (j + 1) ≤ (4 : ℝ) ^ j / L ^ j * |chargeMass E| ^ (j + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_left₀ hM0 (le_abs_self _) _
    exact add_le_add h1 h2

/-- **Finite-`eps` envelope of a polynomial in the charge coordinates**: for every admissible `E` and every `eps > 0`,
`|P(q_eps(E))| <= G_P(E)`.  No Birkhoff contract. -/
theorem LLFPS5012_quantum_envelope (L : ℝ) (hL : 0 < L) {c : ℕ → ℝ} (b : CoefficientBounds c) (E : ℤ → ℝ)
    (hE : ∀ m, 0 ≤ E m)
    (hS : Summable (fun m : ℤ => weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (F : Finset ℕ) (P : MvPolynomial F ℂ) (ε : ℝ) (hε : 0 < ε) :
    ‖MvPolynomial.eval (fun j : F =>
        ((quantumCharge (admissibleActions L hL b E hE hS) j ε hε : ℝ) : ℂ)) P‖ ≤ chargePolyEnvelope L F P E :=
  norm_eval_le_polyMajorant P _ _ fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact quantumCharge_le_chargeBound L hL b E hE hS j ε hε

end FiniteEps

end LiebLiniger.FixedPeriod.Conditional
