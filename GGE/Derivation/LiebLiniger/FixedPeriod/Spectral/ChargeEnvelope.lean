import LiebLiniger.FixedPeriod.Spectral.FullWeight
import LiebLiniger.FixedPeriod.Spectral.OccupationConfiguration
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import Mathlib.Algebra.Order.Ring.Basic

/-! LLFP-S5-011, frozen source lines 763–769. Exact deterministic envelope
for the SAME canonical roots and literal floor occupations. The source full
weight and original admissibility are retained. All action moments and mass
summability are proved before any real tsum is used as a finite moment.
UNCOMPILED; intended canonical module Spectral.ChargeEnvelope. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace LiebLiniger.FixedPeriod.Spectral
open NlsGge NlsGge.Weights

private lemma charge_action_moment_summable {c : ℕ → ℝ}
    (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hS : Summable (fun m : ℤ =>
      weight c (2*Real.pi*(m:ℝ)/L)*E m /
        (Real.sqrt (1+(m:ℝ)^2))^(3/2:ℝ))) (j : ℕ) :
    Summable (fun m : ℤ => |2*Real.pi*(m:ℝ)/L|^(2*j)*E m) := by
  have hs : Summable (fun m : ℤ => (1+(2*Real.pi*(m:ℝ)/L)^2)^j*E m) := by
    simpa only [Real.rpow_natCast] using
      admissible_polynomial_moments b L hL E hE hS (j : ℝ)
  apply hs.of_nonneg_of_le
    (fun m => mul_nonneg (pow_nonneg (abs_nonneg _) _) (hE m))
  intro m
  apply mul_le_mul_of_nonneg_right _ (hE m)
  rw [pow_mul, sq_abs]
  exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) j

private lemma scaled_configuration_moment_le (L : ℝ) (E : ℤ → ℝ)
    (hE : ∀ m, 0 ≤ E m) (hs : Summable E) {ε : ℝ} (hε : 0 < ε)
    (j : ℕ) (hJ : Summable (fun m : ℤ => |2*Real.pi*(m:ℝ)/L|^(2*j)*E m)) :
    ε * ∑ a : Fin (configurationSize (occupationConfiguration E hE hs ε)),
      |configurationLabels L (occupationConfiguration E hE hs ε) a|^(2*j) ≤
      ∑' m : ℤ, |2*Real.pi*(m:ℝ)/L|^(2*j)*E m := by
  have hn : Summable (fun m : ℤ =>
      (occupation ε E m : ℝ)*|2*Real.pi*(m:ℝ)/L|^(2*j)) := by
    apply summable_of_hasFiniteSupport
    apply (occupation_finite_support_all E hE hs ε).subset
    intro m hm hz
    apply hm
    change (occupation ε E m : ℝ)*|2*Real.pi*(m:ℝ)/L|^(2*j) = 0
    rw [hz, Nat.cast_zero, zero_mul]
  change ε * ∑ a : Fin (configurationSize (occupationConfiguration E hE hs ε)),
    |2*Real.pi*(configurationMode (occupationConfiguration E hE hs ε) a : ℝ)/L|^(2*j) ≤ _
  rw [occupationConfiguration_sum E hE hs ε
    (fun m : ℤ => |2*Real.pi*(m:ℝ)/L|^(2*j)), ← hn.tsum_mul_left ε]
  apply (hn.mul_left ε).tsum_le_tsum _ hJ
  intro m
  have hm := mul_le_mul_of_nonneg_right
    (scaled_floor_bounds (hE m) hε).2.1
    (pow_nonneg (abs_nonneg (2*Real.pi*(m:ℝ)/L)) (2*j))
  simpa only [occupation, mul_assoc, mul_comm, mul_left_comm] using hm

/-- Exact source even-charge envelope for every positive index. The
constant is uniform over every nonnegative admissible E and every ε>0.
No assumed root bound, cutoff, extra coefficient restriction or moment
hypothesis is supplied by the caller. -/
theorem spectral_charge_envelope_pos {c : ℕ → ℝ}
    (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hS : Summable (fun m : ℤ =>
      weight c (2*Real.pi*(m:ℝ)/L)*E m /
        (Real.sqrt (1+(m:ℝ)^2))^(3/2:ℝ)))
    (ε : ℝ) (hε : 0 < ε) (j : ℕ) (hj : 1 ≤ j) :
    let hs := (admissible_mass_energy_summable b L hL E hE hS).1
    let n := occupationConfiguration E hE hs ε
    let p := configurationLabels L n
    let k := auxiliaryRoots L ε hL hε p (configurationLabels_monotone L hL n)
    let M : ℝ := ∑' m : ℤ, E m
    ε * ∑ a : Fin (configurationSize n), |k a|^(2*j) ≤
      (2:ℝ)^(2*j-1) * ((∑' m : ℤ, |2*Real.pi*(m:ℝ)/L|^(2*j)*E m) +
        ((4:ℝ)^j/L^j)*M^(j+1)) := by
  classical
  let hs := (admissible_mass_energy_summable b L hL E hE hS).1
  let n := occupationConfiguration E hE hs ε
  let p := configurationLabels L n
  let k := auxiliaryRoots L ε hL hε p (configurationLabels_monotone L hL n)
  let M : ℝ := ∑' m : ℤ, E m
  let C : ℝ := 2*Real.sqrt (M/L)
  let A : ℝ := (2:ℝ)^(2*j-1)
  have hM : 0 ≤ M := tsum_nonneg hE
  have hML : 0 ≤ M/L := div_nonneg hM hL.le
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hA : 0 ≤ A := pow_nonneg (by norm_num) _
  have hmass : ε * (configurationSize n : ℝ) ≤ M :=
    occupationConfiguration_mass_le E hE hs hε
  have hdisp : ∀ a : Fin (configurationSize n), |k a-p a| ≤ C := by
    intro a
    have hb := (auxiliary_root_localization L ε hL hε p
      (configurationLabels_monotone L hL n)).1 a
    exact hb.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hmass hL.le)) (by norm_num))
  have hpoint : ∀ a : Fin (configurationSize n),
      |k a|^(2*j) ≤ A*(|p a|^(2*j)+C^(2*j)) := by
    intro a
    have hk : |k a| ≤ |p a|+C := by
      calc
        |k a| = |(k a-p a)+p a| := by rw [sub_add_cancel]
        _ ≤ |k a-p a|+|p a| := abs_add_le _ _
        _ ≤ C+|p a| := add_le_add (hdisp a) (le_refl |p a|)
        _ = |p a|+C := add_comm _ _
    exact (pow_le_pow_left₀ (abs_nonneg _) hk (2*j)).trans
      (add_pow_le (abs_nonneg (p a)) hC (2*j))
  have hsum : (∑ a : Fin (configurationSize n), |k a|^(2*j)) ≤
      A*((∑ a : Fin (configurationSize n), |p a|^(2*j)) +
        (configurationSize n : ℝ)*C^(2*j)) := by
    calc
      _ ≤ ∑ a : Fin (configurationSize n), A*(|p a|^(2*j)+C^(2*j)) :=
        Finset.sum_le_sum (fun a _ => hpoint a)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlabel := scaled_configuration_moment_le L E hE hs hε j
    (charge_action_moment_summable b L hL E hE hS j)
  have hCsq : C^2 = 4*(M/L) := by
    dsimp only [C]
    rw [mul_pow, Real.sq_sqrt hML]
    norm_num
  have hterm : M*C^(2*j) = ((4:ℝ)^j/L^j)*M^(j+1) := by
    rw [pow_mul, hCsq, mul_pow, div_pow, pow_succ]
    ring
  calc
    ε * (∑ a : Fin (configurationSize n), |k a|^(2*j)) ≤
        ε*(A*((∑ a : Fin (configurationSize n), |p a|^(2*j)) +
          (configurationSize n : ℝ)*C^(2*j))) :=
      mul_le_mul_of_nonneg_left hsum hε.le
    _ = A*(ε*(∑ a : Fin (configurationSize n), |p a|^(2*j)) +
        (ε*(configurationSize n : ℝ))*C^(2*j)) := by ring
    _ ≤ A*((∑' m : ℤ, |2*Real.pi*(m:ℝ)/L|^(2*j)*E m)+M*C^(2*j)) :=
      mul_le_mul_of_nonneg_left (add_le_add hlabel
        (mul_le_mul_of_nonneg_right hmass (pow_nonneg hC _))) hA
    _ = _ := by rw [hterm]

/-- Source j=0 envelope, including the vacuum. It is exactly the actual
floor-configuration mass bound, with no normalized quantile construction. -/
theorem spectral_charge_envelope_zero {c : ℕ → ℝ}
    (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hS : Summable (fun m : ℤ =>
      weight c (2*Real.pi*(m:ℝ)/L)*E m /
        (Real.sqrt (1+(m:ℝ)^2))^(3/2:ℝ))) (ε : ℝ) (hε : 0 < ε) :
    let hs := (admissible_mass_energy_summable b L hL E hE hS).1
    let n := occupationConfiguration E hE hs ε
    let p := configurationLabels L n
    let k := auxiliaryRoots L ε hL hε p (configurationLabels_monotone L hL n)
    ε * ∑ a : Fin (configurationSize n), |k a|^(2*0) ≤ ∑' m : ℤ, E m := by
  simpa only [mul_zero, pow_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using
    occupationConfiguration_mass_le E hE
      (admissible_mass_energy_summable b L hL E hE hS).1 hε

end LiebLiniger.FixedPeriod.Spectral
