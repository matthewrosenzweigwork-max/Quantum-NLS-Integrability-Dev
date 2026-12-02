/-
`LLFP-Q5-007` (support-only, not rooted, no ledger credit): "The character polynomial has a strictly positive amplitude on
the torus".  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.1175-1176:
on `K_E`, `F_ell` is the positive constant `prod_n (I_n^E)^(|ell_n|/2)` times the character `e^(i sum_n ell_n theta_n)`,
for `ell` supported on positive actions.

The statement is the ORIGINAL one and needs NO contract field: the angle map `theta -> Phi_L^{-1}((sqrt(E_{-n}) theta_n)_n)`
(F0-019 object `LLFPAngleMap`, defined from the unit-period `Phi`) satisfies `Phi_L (Phi_L^{-1} y) = y` DEFINITIONALLY
(`LLFPCond_aux_F6_right_inv`, a hypothesis-free F0-006 identity), so `F_ell` (Q5-006 object `LLFPBirkhoffCharacter`) on `K_E`
is an explicit finite product of coordinates `sqrt(E_{-n}) theta_n`.  The theorems here therefore carry no `hB`; they rest on
the OPEN graph parents only through the definitions of `K_E`/`LLFPAngleMap`/`LLFPBirkhoffCharacter` (F0-006, F0-019, Q5-006).
The one corollary that uses the Q3-007 phase homeomorphism of `K_E` needs `hB` (it is used there: continuity of `Phi_L^{-1}`).

Aux names `LLFPCond_aux_Q5007_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.Q3007Conditional
import LiebLiniger.FixedPeriod.Conditional.Q5006Character

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot
open LiebLiniger.FixedPeriod.FiniteRotations
open scoped ComplexConjugate

/-! ### Definitions -/

/-- The **phase character** `e^(i sum_n ell_n theta_n) = prod_n theta_n^(ell_n)` on the active phase product
`ActionPhases I = (prod_{n : I_n > 0} S^1)`.  The product runs over the finite support of `ell`; an inactive index
(`I_n = 0`, no phase) is omitted, i.e. contributes `1` (the node's hazard: no division by a zero action).  Under the
hypothesis `0 < I_n` on `supp ell` no index is omitted. -/
def LLFPPhaseCharacter (I : ℤ → ℝ) (ell : ℤ →₀ ℤ) (θ : ActionPhases I) : ℂ :=
  ∏ n ∈ ell.support, if h : 0 < I n then ((θ ⟨n, h⟩ : Circle) : ℂ) ^ (ell n) else 1

/-- The **amplitude** `C_ell = prod_{n in supp ell} (I_n)^(|ell_n|/2)` (real power, `|ell_n|` as a natural number). -/
def LLFPCharacterAmplitude (I : ℤ → ℝ) (ell : ℤ →₀ ℤ) : ℝ :=
  ∏ n ∈ ell.support, (I n) ^ (((ell n).natAbs : ℝ) / 2)

/-! ### One factor -/

/-- The single-coordinate computation: `(sqrt I theta)^(k^+) conj(sqrt I theta)^(k^-) = I^(|k|/2) theta^k`
(`conj theta = theta^(-1)` on the circle). -/
theorem LLFPCond_aux_Q5007_factor (I : ℝ) (hI : 0 < I) (θ : Circle) (k : ℤ) :
    (((Real.sqrt I : ℝ) : ℂ) * (θ : ℂ)) ^ k.toNat *
        (starRingEnd ℂ (((Real.sqrt I : ℝ) : ℂ) * (θ : ℂ))) ^ (-k).toNat =
      ((I ^ ((k.natAbs : ℝ) / 2) : ℝ) : ℂ) * (θ : ℂ) ^ k := by
  have hsq : ∀ n : ℕ, I ^ ((n : ℝ) / 2) = (Real.sqrt I) ^ n := by
    intro n
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hI.le]
    congr 1; ring
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simp only [Int.toNat_natCast, Int.natAbs_natCast, zpow_natCast]
    have h0 : (-(n : ℤ)).toNat = 0 := by omega
    rw [h0, pow_zero, mul_one, hsq n]
    push_cast
    rw [mul_pow]
  · have h0 : (-(n : ℤ)).toNat = 0 := by omega
    have h1 : (-(-(n : ℤ))).toNat = n := by simp
    have h2 : (-(n : ℤ)).natAbs = n := by simp
    rw [h0, h1, h2, pow_zero, one_mul, hsq n]
    have hc : starRingEnd ℂ (θ : ℂ) = ((θ : ℂ))⁻¹ := (Circle.coe_inv_eq_conj θ).symm
    rw [map_mul, Complex.conj_ofReal, hc, mul_pow, zpow_neg, zpow_natCast]
    push_cast
    rw [inv_pow]

/-! ### The character on the torus -/

section Core

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
  (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E)

/-- The amplitude is strictly positive when every index in the support is active. -/
theorem LLFPCond_aux_Q5007_amplitude_pos (ell : ℤ →₀ ℤ)
    (hactive : ∀ n ∈ ell.support, 0 < LLFPF19_action E n) :
    0 < LLFPCharacterAmplitude (LLFPF19_action E) ell :=
  Finset.prod_pos fun n hn => Real.rpow_pos_of_pos (hactive n hn) _

/-- **`LLFP-Q5-007` (core identity, no contract)**: on the angle parametrization of `K_E`, for `ell` supported on
positive actions, `F_ell(Phi_L^{-1}((sqrt(E_{-n}) theta_n)_n)) = C_ell * prod_n theta_n^(ell_n)`. -/
theorem LLFPQ5007_birkhoffCharacter_angleMap (ell : ℤ →₀ ℤ)
    (hactive : ∀ n ∈ ell.support, 0 < LLFPF19_action E n) (θ : ActionPhases (LLFPF19_action E)) :
    LLFPBirkhoffCharacter L Φ ell (LLFPAngleMap L Φ E hE0 hE θ) =
      ((LLFPCharacterAmplitude (LLFPF19_action E) ell : ℝ) : ℂ) *
        LLFPPhaseCharacter (LLFPF19_action E) ell θ := by
  unfold LLFPBirkhoffCharacter LLFPAngleMap LLFPCharacterAmplitude LLFPPhaseCharacter
  rw [LLFPCond_aux_F6_right_inv, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n hn => ?_
  have h := hactive n hn
  rw [dite_eq_left h]
  have hc : ((actionPhaseMap (LLFPF19_action E) (LLFPCond_aux_F19_action_nonneg hE0)
      (LLFPCond_aux_F19_action_summable hE) θ : RotationL2) : ℤ → ℂ) n =
      ((Real.sqrt (LLFPF19_action E n) : ℝ) : ℂ) * ((θ ⟨n, h⟩ : Circle) : ℂ) := by
    simp [actionPhaseMap_apply, actionPhaseCoordinate, dite_eq_left h]
  rw [hc, LLFPCond_aux_Q5007_factor _ h]

end Core

/-! ### Headlines -/

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
  (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E)

/-- **`LLFP-Q5-007`**: on `K_E` (parametrized by the phases `theta`, via the angle map `theta ↦ Phi_L^{-1}((sqrt(E_{-n}) theta_n)_n)`),
if `ell` has support in positive actions `I_n^E = E_{-n} > 0`, then `F_ell = C_ell * prod_n theta_n^(ell_n)` with the explicit
`C_ell = prod_{n in supp ell} (E_{-n})^(|ell_n|/2) > 0`.  The packet shape `∃ C > 0, ∀ theta, F(angle theta) = C * character theta`. -/
theorem LLFPQ5007_birkhoffCharacter_on_torus (ell : ℤ →₀ ℤ)
    (hactive : ∀ n ∈ ell.support, 0 < LLFPF19_action E n) :
    ∃ C : ℝ, 0 < C ∧
      C = ∏ n ∈ ell.support, (E (-n)) ^ (((ell n).natAbs : ℝ) / 2) ∧
      ∀ θ : ActionPhases (LLFPF19_action E),
        LLFPBirkhoffCharacter L Φ ell (LLFPAngleMap L Φ E hE0 hE θ) =
          (C : ℂ) * LLFPPhaseCharacter (LLFPF19_action E) ell θ :=
  ⟨LLFPCharacterAmplitude (LLFPF19_action E) ell,
    LLFPCond_aux_Q5007_amplitude_pos E ell hactive, rfl,
    fun θ => LLFPQ5007_birkhoffCharacter_angleMap L Φ E hE0 hE ell hactive θ⟩

/-- The same on the set `K_E = {Phi_L^{-1} z : |z_{-m}|^2 = E_m}` itself: every `u ∈ K_E` has a UNIQUE phase vector
`theta` with `u = Phi_L^{-1}((sqrt(E_{-n}) theta_n)_n)`, and `F_ell(u) = C_ell * prod_n theta_n^(ell_n)`. -/
theorem LLFPQ5007_birkhoffCharacter_on_actionTorus (ell : ℤ →₀ ℤ)
    (hactive : ∀ n ∈ ell.support, 0 < LLFPF19_action E n) :
    ∃ C : ℝ, 0 < C ∧
      C = ∏ n ∈ ell.support, (E (-n)) ^ (((ell n).natAbs : ℝ) / 2) ∧
      ∀ u ∈ LLFPActionTorus L Φ E,
        ∃! θ : ActionPhases (LLFPF19_action E), LLFPAngleMap L Φ E hE0 hE θ = u ∧
          LLFPBirkhoffCharacter L Φ ell u = (C : ℂ) * LLFPPhaseCharacter (LLFPF19_action E) ell θ := by
  refine ⟨LLFPCharacterAmplitude (LLFPF19_action E) ell,
    LLFPCond_aux_Q5007_amplitude_pos E ell hactive, rfl, fun u hu => ?_⟩
  rw [LLFPActionTorus_eq_range L Φ E hE0 hE] at hu
  obtain ⟨θ, rfl⟩ := hu
  refine ⟨θ, ⟨rfl, LLFPQ5007_birkhoffCharacter_angleMap L Φ E hE0 hE ell hactive θ⟩, ?_⟩
  rintro φ ⟨hφ, -⟩
  exact LLFPF19_angleMap_injective L Φ E hE0 hE hφ

variable (hB : LLFPExtBirkhoffContract Φ)

include hB hE0 hE in
/-- Conditional corollary on the Q3-007 phase homeomorphism `e : phases ≃ₜ K_E` (contract `hB`, used for `e`):
`F_ell(e theta) = C_ell * prod_n theta_n^(ell_n)` for every `theta`; so on `K_E` the character polynomial is the positive
constant `C_ell` times the continuous character of the compact phase torus. -/
theorem LLFPQ5007Conditional_character_via_phaseHomeomorph (ell : ℤ →₀ ℤ)
    (hactive : ∀ n ∈ ell.support, 0 < LLFPF19_action E n) :
    ∃ e : ActionPhases (LLFPF19_action E) ≃ₜ ↥(LLFPActionTorus L Φ E), ∃ C : ℝ, 0 < C ∧
      ∀ θ, LLFPBirkhoffCharacter L Φ ell ((e θ : ↥(LLFPActionTorus L Φ E)) : LLFPPeriodPhysicalL2 L) =
        (C : ℂ) * LLFPPhaseCharacter (LLFPF19_action E) ell θ := by
  obtain ⟨e, he⟩ := (LLFPQ3007Conditional_actionTorus_phase_homeomorphism L Φ hB E hE0 hE).2.1
  refine ⟨e, LLFPCharacterAmplitude (LLFPF19_action E) ell,
    LLFPCond_aux_Q5007_amplitude_pos E ell hactive, fun θ => ?_⟩
  rw [he θ]
  exact LLFPQ5007_birkhoffCharacter_angleMap L Φ E hE0 hE ell hactive θ

end Headline

end LiebLiniger.FixedPeriod.Conditional
