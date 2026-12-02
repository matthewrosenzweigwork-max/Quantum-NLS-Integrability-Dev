import LiebLiniger.FixedPeriod.Conditional.F0007Chain
import NlsGge.Weights.Entire

/-!
# LLFP-NLS-003 (conditional node, contract-free): exact period scaling of the full Gibbs weight

SUPPORT-ONLY, CONDITIONAL-CLOSED CANDIDATE. No coverage count changes by itself.

## Original statement (atomic record, source l.255-264 and `sp:eq:classicaltrace` l.408-412)

For `q(y) = L u(L y)`, `Q_(2j)(q) = L^(2j+1) Q_(2j)(u)`. Therefore the unit-period weight representing the same
physical exponent is `Wtilde(r) = L^(-1) W(r/L)`, whose numerator coefficients are `ctilde_j = c_j L^(-(2j+1))`. For
`L > 1` these tend to zero, and for `0 < L < 1` they are unbounded; unless `L = 1` they need not satisfy the frozen
unit-period coefficient class. Prove this precise obstruction to direct theorem instantiation.

## Carriers

* `W` is the repo weight `NlsGge.Weights.weight c`, `W(r) = sum_j (c_j/(j!)^4) r^(2j)`, with the repo structure
  `NlsGge.CoefficientBounds c` (`0 < lower <= c_j <= upper`) as the frozen unit-period coefficient class; `rescaledCoeff`
  is the proposed `ctilde_j = c_j * L^(-(2j+1))` (real power, as in the record).
* `Q_(2j)(q)` for the unit-period `q = S_L u` is the repo `localCharge`; `Q_(2j)(u)` at period `L` is
  `periodLocalCharge L` of `F0007Chain` (reading DD1; smooth `U`), exactly the objects of `LLFPF0007_charge_scaling`.

## Provider fields and open graph parents

NO Birkhoff (or any provider) contract field is used or assumed. The only open graph parent is LLFP-F0-007
(CONDITIONAL-CLOSED through F0-006, itself conditional on EXT-BIRKHOFF), whose theorem `LLFPF0007_charge_scaling`
(a Birkhoff-free statement) is imported. Nothing else is assumed.

## What is proved

* `rescaled_weight_coefficients` (record's proposed head), `rescaledCoeff_eq_inv_pow`, `coefficient_rescaledCoeff`.
* Weight: `weightTerm`, `partialWeight` (every `m`) and `weight` identities `Wtilde(r) = L^(-1) W(r/L)`; the
  `tsum` identity needs no summability (termwise equal totalized sums); `weight_summable_iff` ties summability.
* Exponent: `coefficient ctilde_j * Q_(2j)(q) = coefficient c_j * Q_(2j)(u)` for all `j`; hence equal finite partial sums and
  equal (totalized and `Summable`-iff) full series.
* Obstruction (for `c` in the class `CoefficientBounds`): geometric two-sided bounds; `L > 1`: `ctilde_j -> 0` and
  no positive lower bound; `0 < L < 1`: `ctilde_j -> +infinity` and no upper bound (`not BddAbove`);
  `Nonempty (CoefficientBounds ctilde) <-> L = 1`.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.NLS003

open NlsGge NlsGge.Weights Filter Topology
open scoped ContDiff
open LiebLiniger.FixedPeriod.TraceIdentities
open LiebLiniger.FixedPeriod.Conditional.F0007Chain

/-- The rescaled numerator coefficients `ctilde_j = c_j L^(-(2j+1))` of the unit-period weight `Wtilde`. -/
def rescaledCoeff (L : ℝ) (c : ℕ → ℝ) (j : ℕ) : ℝ := c j * L ^ (-(2 * (j : ℝ) + 1))

/-- The record's proposed head. -/
theorem rescaled_weight_coefficients (L : ℝ) (c : ℕ → ℝ) (j : ℕ) :
    rescaledCoeff L c j = c j * L ^ (-(2 * (j : ℝ) + 1)) := rfl

theorem rpow_neg_two_mul_add_one (L : ℝ) (hL : 0 < L) (j : ℕ) :
    L ^ (-(2 * (j : ℝ) + 1)) = (L ^ (2 * j + 1))⁻¹ := by
  rw [Real.rpow_neg hL.le]
  congr 1
  have h : (2 * (j : ℝ) + 1) = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h, Real.rpow_natCast]

theorem rescaledCoeff_eq_inv_pow (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (j : ℕ) :
    rescaledCoeff L c j = c j * (L ^ (2 * j + 1))⁻¹ := by
  rw [rescaled_weight_coefficients, rpow_neg_two_mul_add_one L hL]

theorem inv_pow_two_mul_add_one (L : ℝ) (j : ℕ) :
    (L ^ (2 * j + 1))⁻¹ = L⁻¹ * (L⁻¹ ^ 2) ^ j := by
  rw [← pow_mul, pow_succ, mul_inv, ← inv_pow]
  ring

theorem rescaledCoeff_eq_geometric (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (j : ℕ) :
    rescaledCoeff L c j = c j * (L⁻¹ * (L⁻¹ ^ 2) ^ j) := by
  rw [rescaledCoeff_eq_inv_pow L hL, inv_pow_two_mul_add_one]

/-- The source coefficient `beta_j = c_j/(j!)^4` of the rescaled weight. -/
theorem coefficient_rescaledCoeff (L : ℝ) (c : ℕ → ℝ) (j : ℕ) :
    coefficient (rescaledCoeff L c) j = coefficient c j * L ^ (-(2 * (j : ℝ) + 1)) := by
  unfold coefficient rescaledCoeff
  ring

/-! ### The weight `Wtilde(r) = L^(-1) W(r/L)` -/

theorem weightTerm_rescaled (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (r : ℝ) (j : ℕ) :
    weightTerm (rescaledCoeff L c) r j = L⁻¹ * weightTerm c (r / L) j := by
  unfold weightTerm
  rw [coefficient_rescaledCoeff, rpow_neg_two_mul_add_one L hL, div_pow, pow_succ]
  field_simp

theorem partialWeight_rescaled (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (m : ℕ) (r : ℝ) :
    partialWeight (rescaledCoeff L c) m r = L⁻¹ * partialWeight c m (r / L) := by
  unfold partialWeight
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => weightTerm_rescaled L hL c r j)

/-- `Wtilde(r) = L^(-1) W(r/L)` for the full totalized series (termwise; no summability needed). -/
theorem weight_rescaled (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (r : ℝ) :
    weight (rescaledCoeff L c) r = L⁻¹ * weight c (r / L) := by
  unfold weight
  rw [← tsum_mul_left]
  exact tsum_congr (fun j => weightTerm_rescaled L hL c r j)

theorem weight_summable_iff (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (r : ℝ) :
    Summable (weightTerm (rescaledCoeff L c) r) ↔ Summable (weightTerm c (r / L)) := by
  have hfun : weightTerm (rescaledCoeff L c) r = fun j => L⁻¹ * weightTerm c (r / L) j :=
    funext (weightTerm_rescaled L hL c r)
  rw [hfun]
  exact summable_mul_left_iff (inv_ne_zero hL.ne')

/-- At period one nothing changes. -/
theorem rescaledCoeff_one (c : ℕ → ℝ) : rescaledCoeff 1 c = c := by
  funext j
  simp [rescaledCoeff]

/-! ### The same physical exponent: `beta_j Q_(2j)(u) = betatilde_j Q_(2j)(q)` -/

/-- Charge scaling (imported from F0-007), rewritten for the exponent: the unit-period weight coefficient times the
unit-period charge of `q = L U(L .)` equals the period-`L` coefficient times the period-`L` charge of `U`. -/
theorem exponent_term_eq (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (j : ℕ) :
    coefficient (rescaledCoeff L c) j * localCharge (fun y : ℝ => (L : ℂ) * U (L * y)) j =
      coefficient c j * periodLocalCharge L U j := by
  rw [LLFPF0007_charge_scaling L hL U hU j, coefficient_rescaledCoeff,
    rpow_neg_two_mul_add_one L hL]
  have h : L ^ (2 * j + 1) ≠ 0 := (pow_pos hL _).ne'
  field_simp

theorem exponent_partial_sum_eq (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
        coefficient (rescaledCoeff L c) j * localCharge (fun y : ℝ => (L : ℂ) * U (L * y)) j =
      ∑ j ∈ Finset.range (m + 1), coefficient c j * periodLocalCharge L U j :=
  Finset.sum_congr rfl (fun j _ => exponent_term_eq L hL c U hU j)

theorem exponent_tsum_eq (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) :
    (∑' j : ℕ, coefficient (rescaledCoeff L c) j * localCharge (fun y : ℝ => (L : ℂ) * U (L * y)) j) =
      ∑' j : ℕ, coefficient c j * periodLocalCharge L U j :=
  tsum_congr (fun j => exponent_term_eq L hL c U hU j)

theorem exponent_summable_iff (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) :
    Summable (fun j : ℕ => coefficient (rescaledCoeff L c) j *
        localCharge (fun y : ℝ => (L : ℂ) * U (L * y)) j) ↔
      Summable (fun j : ℕ => coefficient c j * periodLocalCharge L U j) := by
  have hfun : (fun j : ℕ => coefficient (rescaledCoeff L c) j *
        localCharge (fun y : ℝ => (L : ℂ) * U (L * y)) j) =
      fun j : ℕ => coefficient c j * periodLocalCharge L U j :=
    funext (exponent_term_eq L hL c U hU)
  rw [hfun]

/-! ### The obstruction to direct instantiation -/

section Obstruction

variable {L : ℝ} {c : ℕ → ℝ}

theorem rescaledCoeff_le (hL : 0 < L) (hc : CoefficientBounds c) (j : ℕ) :
    rescaledCoeff L c j ≤ hc.upper * (L⁻¹ * (L⁻¹ ^ 2) ^ j) := by
  rw [rescaledCoeff_eq_geometric L hL]
  exact mul_le_mul_of_nonneg_right (hc.le_upper j) (by positivity)

theorem le_rescaledCoeff (hL : 0 < L) (hc : CoefficientBounds c) (j : ℕ) :
    hc.lower * (L⁻¹ * (L⁻¹ ^ 2) ^ j) ≤ rescaledCoeff L c j := by
  rw [rescaledCoeff_eq_geometric L hL]
  exact mul_le_mul_of_nonneg_right (hc.lower_le j) (by positivity)

theorem rescaledCoeff_pos (hL : 0 < L) (hc : CoefficientBounds c) (j : ℕ) :
    0 < rescaledCoeff L c j :=
  lt_of_lt_of_le (mul_pos hc.lower_pos (by positivity)) (le_rescaledCoeff hL hc j)

/-- `L > 1`: the rescaled coefficients tend to zero (geometrically). -/
theorem rescaledCoeff_tendsto_zero (hL : 1 < L) (hc : CoefficientBounds c) :
    Tendsto (rescaledCoeff L c) atTop (𝓝 0) := by
  have hL0 : 0 < L := lt_trans one_pos hL
  have hr : (L⁻¹ ^ 2) < 1 := by
    have h1 : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL
    have h0 : 0 ≤ L⁻¹ := by positivity
    calc L⁻¹ ^ 2 < 1 ^ 2 := by gcongr
      _ = 1 := one_pow 2
  have hg : Tendsto (fun j : ℕ => hc.upper * (L⁻¹ * (L⁻¹ ^ 2) ^ j)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ L⁻¹ ^ 2) hr).const_mul L⁻¹
    simpa using this.const_mul hc.upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun j => (rescaledCoeff_pos hL0 hc j).le) (rescaledCoeff_le hL0 hc)

/-- `0 < L < 1`: the rescaled coefficients tend to `+infinity`. -/
theorem rescaledCoeff_tendsto_atTop (hL0 : 0 < L) (hL : L < 1) (hc : CoefficientBounds c) :
    Tendsto (rescaledCoeff L c) atTop atTop := by
  have hr : 1 < L⁻¹ ^ 2 := by
    have h1 : 1 < L⁻¹ := one_lt_inv_iff₀.2 ⟨hL0, hL⟩
    calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
      _ < L⁻¹ ^ 2 := by gcongr
  have hg : Tendsto (fun j : ℕ => hc.lower * (L⁻¹ * (L⁻¹ ^ 2) ^ j)) atTop atTop := by
    have h1 := (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop (by positivity : 0 < L⁻¹)
    exact h1.const_mul_atTop hc.lower_pos
  exact tendsto_atTop_mono (le_rescaledCoeff hL0 hc) hg

/-- `L > 1`: no positive lower bound survives. -/
theorem no_positive_lower_bound (hL : 1 < L) (hc : CoefficientBounds c) (lo : ℝ) (hlo : 0 < lo) :
    ¬ ∀ j, lo ≤ rescaledCoeff L c j := by
  intro h
  have := (rescaledCoeff_tendsto_zero hL hc).eventually (gt_mem_nhds hlo)
  obtain ⟨j, hj⟩ := this.exists
  exact absurd (h j) (not_le.2 hj)

/-- `0 < L < 1`: no upper bound survives. -/
theorem no_upper_bound (hL0 : 0 < L) (hL : L < 1) (hc : CoefficientBounds c) (up : ℝ) :
    ¬ ∀ j, rescaledCoeff L c j ≤ up := by
  intro h
  have := (rescaledCoeff_tendsto_atTop hL0 hL hc).eventually (eventually_gt_atTop up)
  obtain ⟨j, hj⟩ := this.exists
  exact absurd (h j) (not_le.2 hj)

theorem not_bddAbove_of_lt_one (hL0 : 0 < L) (hL : L < 1) (hc : CoefficientBounds c) :
    ¬ BddAbove (Set.range (rescaledCoeff L c)) := by
  rintro ⟨up, hup⟩
  exact no_upper_bound hL0 hL hc up (fun j => hup ⟨j, rfl⟩)

/-- The exact obstruction: the rescaled numerator coefficients lie in the frozen unit-period class iff `L = 1`. -/
theorem nonempty_coefficientBounds_rescaled_iff (hL : 0 < L) (hc : CoefficientBounds c) :
    Nonempty (CoefficientBounds (rescaledCoeff L c)) ↔ L = 1 := by
  constructor
  · rintro ⟨b⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact no_upper_bound hL hlt hc b.upper b.le_upper
    · exact no_positive_lower_bound hgt hc b.lower b.lower_pos b.lower_le
  · rintro rfl
    rw [rescaledCoeff_one]
    exact ⟨hc⟩

end Obstruction

/-! ### Headline bundle -/

/-- **LLFP-NLS-003** (contract-free; open graph parent F0-007 only).
For `L > 0` and a coefficient sequence in the frozen unit-period class:
(1) `Q_(2j)(q) = L^(2j+1) Q_(2j)(u)` for every smooth `U` and `j` (F0-007);
(2) `ctilde_j = c_j L^(-(2j+1))`;
(3) `Wtilde(r) = L^(-1) W(r/L)` for the complete series and every partial sum;
(4) `beta_j Q_(2j)(u) = betatilde_j Q_(2j)(q)` termwise (same physical exponent), hence equal partial sums and full series;
(5) `L > 1`: `ctilde_j -> 0`; `0 < L < 1`: `ctilde_j -> +infinity`, unbounded;
(6) `ctilde` lies in the frozen class iff `L = 1`. -/
theorem LLFPNLS003_statement (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    (∀ (U : ℝ → ℂ), ContDiff ℝ ∞ U → ∀ j : ℕ,
      localCharge (fun y : ℝ => (L : ℂ) * U (L * y)) j = L ^ (2 * j + 1) * periodLocalCharge L U j) ∧
    (∀ j : ℕ, rescaledCoeff L c j = c j * L ^ (-(2 * (j : ℝ) + 1))) ∧
    (∀ r : ℝ, weight (rescaledCoeff L c) r = L⁻¹ * weight c (r / L)) ∧
    (∀ (m : ℕ) (r : ℝ), partialWeight (rescaledCoeff L c) m r = L⁻¹ * partialWeight c m (r / L)) ∧
    (∀ (U : ℝ → ℂ), ContDiff ℝ ∞ U → ∀ j : ℕ,
      coefficient (rescaledCoeff L c) j * localCharge (fun y : ℝ => (L : ℂ) * U (L * y)) j =
        coefficient c j * periodLocalCharge L U j) ∧
    (∀ (U : ℝ → ℂ), ContDiff ℝ ∞ U →
      (∑' j : ℕ, coefficient (rescaledCoeff L c) j *
          localCharge (fun y : ℝ => (L : ℂ) * U (L * y)) j) =
        ∑' j : ℕ, coefficient c j * periodLocalCharge L U j) ∧
    (1 < L → Tendsto (rescaledCoeff L c) atTop (𝓝 0)) ∧
    (L < 1 → Tendsto (rescaledCoeff L c) atTop atTop ∧ ¬ BddAbove (Set.range (rescaledCoeff L c))) ∧
    (Nonempty (CoefficientBounds (rescaledCoeff L c)) ↔ L = 1) :=
  ⟨fun U hU j => LLFPF0007_charge_scaling L hL U hU j,
    fun j => rescaled_weight_coefficients L c j,
    weight_rescaled L hL c,
    partialWeight_rescaled L hL c,
    fun U hU j => exponent_term_eq L hL c U hU j,
    fun U hU => exponent_tsum_eq L hL c U hU,
    fun h => rescaledCoeff_tendsto_zero h hc,
    fun h => ⟨rescaledCoeff_tendsto_atTop hL h hc, not_bddAbove_of_lt_one hL h hc⟩,
    nonempty_coefficientBounds_rescaled_iff hL hc⟩

end LiebLiniger.FixedPeriod.Conditional.NLS003
