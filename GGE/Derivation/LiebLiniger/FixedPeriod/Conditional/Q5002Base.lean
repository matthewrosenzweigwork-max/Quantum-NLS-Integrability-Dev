/-
LLFP-Q5-002, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (support-only, not rooted, no ledger credit): base layer.
See `Q5002Conditional.lean` (headline) and `Q5002.NOTES.md`.

Contents.
* `LLFPActionShift`, `LLFPInKE`: the action sequence `I^E + s ell` and the torus `K_E`.
* `LLFPTransferOfActions`: `tau_zeta` as a function of an action sequence `I` (value `tau_zeta(u)` at any `u` with
  `I_m(u) = |Phi_L(u)_m|^2 = I_m`, `0` if there is none); well defined by the conditional F0-017 (torus invariance of the
  discriminant) and Q1-009 (`tau_zeta(u) = Delta_u(-zeta/2)`, exact `transferSymbolSeries_eq_rawDiscriminant`).
* `LLFPTransferActionDerivative`: `partial_{I_n} tau_zeta (I^E)`, the derivative at `s = 0` of `s ↦ tau(I^E + s e_n)`.
* the derivative of the Q5-001 path `z(s)` and of the action sequence of `Phi_L^{-1}(z(s))`.
-/
import LiebLiniger.FixedPeriod.Conditional.Q5001Conditional
import LiebLiniger.FixedPeriod.Conditional.F0017Conditional
import LiebLiniger.FixedPeriod.Quantum.TransferSymbolRawDiscriminant

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal

section Defs

/-- The action sequence `I^E + s ell` (`I^E_m = E_{-m}`): `m ↦ E_{-m} + s ell_m`. -/
def LLFPActionShift (E : ℤ → ℝ) (ell : ℤ → ℤ) (s : ℝ) : ℤ → ℝ :=
  fun m => E (-m) + s * (ell m : ℝ)

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- `K_E = {u : I_n(u) = E_{-n} for all n}` (`I_n(u) = |Phi_L(u)_n|^2`). -/
def LLFPInKE (E : ℤ → ℝ) (u : LLFPPeriodPhysicalL2 L) : Prop :=
  ∀ n : ℤ, LLFPBirkhoffAction L Φ n u = E (-n)

open Classical in
/-- `tau_zeta` as a function of an action sequence: `tau_zeta(u)` for a (any, by F0-017) `u` with `I_m(u) = I m` for all
`m`; the junk value `0` when no such `u` exists.  Phase independence is `LLFPTransferOfActions_eq`. -/
def LLFPTransferOfActions (ζ : ℂ) (I : ℤ → ℝ) : ℂ :=
  if h : ∃ u : LLFPPeriodPhysicalL2 L, ∀ m, LLFPBirkhoffAction L Φ m u = I m
  then transferSymbolSeries L ζ h.choose else 0

/-- `partial_{I_n} tau_zeta (I^E)`: derivative at `s = 0` of `s ↦ tau_zeta(I^E + s e_n)`, i.e. varying only the `n`-th
action (the one-coordinate radial Birkhoff path realizes it, `LLFPQ5002_conditional`). -/
def LLFPTransferActionDerivative (ζ : ℂ) (E : ℤ → ℝ) (n : ℤ) : ℂ :=
  deriv (fun s : ℝ => LLFPTransferOfActions L Φ ζ (LLFPActionShift E (Pi.single n 1) s)) 0

end Defs

/-! ### Torus invariance and Q1-009: `tau_zeta` depends on the actions only -/

/-- (F0-017 forward half through the conditional contract, Q1-009.)  `tau_zeta(u) = tau_zeta(v)` when `u`, `v` have the same
actions `|Phi_L(.)_n|^2`. -/
theorem LLFPTransfer_eq_of_actions_eq (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (u v : LLFPPeriodPhysicalL2 L)
    (h : ∀ n, LLFPBirkhoffAction L Φ n u = LLFPBirkhoffAction L Φ n v) :
    transferSymbolSeries L ζ u = transferSymbolSeries L ζ v := by
  have hΔ := (F0017.LLFPF0017_conditional_birkhoff L Φ hB u v).2 (fun n => h n) (-ζ / 2)
  rw [transferSymbolSeries_eq_rawDiscriminant, transferSymbolSeries_eq_rawDiscriminant]
  exact hΔ

theorem LLFPTransferOfActions_eq (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (I : ℤ → ℝ) (u : LLFPPeriodPhysicalL2 L)
    (hu : ∀ m, LLFPBirkhoffAction L Φ m u = I m) :
    LLFPTransferOfActions L Φ ζ I = transferSymbolSeries L ζ u := by
  have hex : ∃ u : LLFPPeriodPhysicalL2 L, ∀ m, LLFPBirkhoffAction L Φ m u = I m := ⟨u, hu⟩
  simp only [LLFPTransferOfActions, hex, dite_true]
  exact LLFPTransfer_eq_of_actions_eq L Φ hB ζ _ _ (fun m => (hex.choose_spec m).trans (hu m).symm)

/-! ### The Q5-001 path: derivative and actions -/

section Path

variable (E : ℤ → ℝ) (ell : ℤ → ℤ) (hfin : (Function.support ell).Finite) (θ : ℤ → ℝ)
  (z0 : LLFPBirkhoffCoordinates)

/-- The velocity of the `n`-th radial coordinate at `s = 0` per unit `ell_n`:
`exp(i theta_n) / (2 sqrt(E_{-n}))` times the basis vector `e_n`. -/
def LLFPRadialDirection (n : ℤ) : LLFPBirkhoffCoordinates :=
  (((1 / (2 * Real.sqrt (E (-n))) : ℝ) : ℂ) * Complex.exp ((θ n : ℂ) * Complex.I)) •
    (lp.single 2 n (1 : ℂ) : lp (fun _ : ℤ => ℂ) 2)

theorem LLFPActionVariationPath_hasDerivAt (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) :
    HasDerivAt (LLFPActionVariationPath E ell hfin θ z0)
      (∑ n ∈ hfin.toFinset, (ell n : ℝ) • LLFPRadialDirection E θ n) 0 := by
  have hterm : ∀ n ∈ hfin.toFinset,
      HasDerivAt (fun s : ℝ => (LLFPActionVariationCurve E ell θ n s - (z0 : ℤ → ℂ) n) •
          (lp.single 2 n (1 : ℂ) : lp (fun _ : ℤ => ℂ) 2))
        ((ell n : ℝ) • LLFPRadialDirection E θ n) 0 := by
    intro n hn
    have hn' : ell n ≠ 0 := by simpa using hn
    have hE : 0 < E (-n) := hactive n hn'
    have hlin : HasDerivAt (fun s : ℝ => E (-n) + s * (ell n : ℝ)) (ell n : ℝ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ell n : ℝ)).const_add (E (-n))
    have hsq := hlin.sqrt (by simpa using hE.ne')
    have hc : HasDerivAt (fun s : ℝ => LLFPActionVariationCurve E ell θ n s)
        ((((ell n : ℝ) / (2 * Real.sqrt (E (-n) + 0 * (ell n : ℝ))) : ℝ) : ℂ) *
          Complex.exp ((θ n : ℂ) * Complex.I)) 0 := by
      unfold LLFPActionVariationCurve
      exact hsq.ofReal_comp.mul_const _
    have h2 := (hc.sub_const ((z0 : ℤ → ℂ) n)).smul_const (lp.single 2 n (1 : ℂ) : lp (fun _ : ℤ => ℂ) 2)
    refine h2.congr_deriv ?_
    unfold LLFPRadialDirection
    have : ((((ell n : ℝ) / (2 * Real.sqrt (E (-n) + 0 * (ell n : ℝ))) : ℝ) : ℂ) *
          Complex.exp ((θ n : ℂ) * Complex.I)) =
        ((ell n : ℝ) : ℂ) * ((((1 / (2 * Real.sqrt (E (-n))) : ℝ) : ℂ) *
          Complex.exp ((θ n : ℂ) * Complex.I))) := by
      simp only [zero_mul, add_zero]
      push_cast
      ring
    rw [this, mul_smul, Complex.coe_smul]
    rfl
  exact HasDerivAt.const_add z0 (HasDerivAt.fun_sum hterm)

end Path

end LiebLiniger.FixedPeriod.Conditional
