/-
LLFP-Q5-004, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (support-only, not rooted, no ledger credit): a vanishing transfer
derivative gives a vanishing discriminant derivative.  Source l.1162, first sentence of the proof of Lemma
`fld:lem:separation`:

  "If (eq:h) vanished identically, (eq:tauDelta) would give `D Delta_{u(0)}(lambda)[u'(0)] = 0` for every
   `lambda in C`."

Here `h_ell(zeta) = sum_n ell_n partial_{I_n} tau_zeta(I^E)`, the path is the Q5-001 path
`u(s) = Phi_L^{-1}(z(s))`, `z_n(s) = sqrt(I^E_n + s ell_n) e^{i theta_n}`, and `Delta_u(lambda)` is the actual raw
spectral discriminant `periodRawDiscriminant`.  The proof is: Q5-002 (finite chain rule) identifies
`D tau_zeta (u(0))[u'(0)] = h_ell(zeta)`; Q1-009 (`tau_zeta(u) = Delta_u(-zeta/2)`) with `zeta = -2 lambda` identifies
`u ↦ Delta_u(lambda)` with `tau_{-2 lambda}`.
-/
import LiebLiniger.FixedPeriod.Conditional.Q5002Headline

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- `h_ell(zeta) = sum_n ell_n partial_{I_n} tau_zeta(I^E)` (source eq:h), the sum over the (finite) support of `ell`. -/
def LLFPHEll (E : ℤ → ℝ) (ell : ℤ → ℤ) (hfin : (Function.support ell).Finite) (ζ : ℂ) : ℂ :=
  ∑ n ∈ hfin.toFinset, (ell n : ℂ) * LLFPTransferActionDerivative L Φ ζ E n

/-- `Delta_u(lambda)` as a function of `u` is the transfer symbol at `zeta = -2 lambda` (Q1-009). -/
theorem LLFPQ5004_discriminant_eq_transfer (lam : ℂ) :
    (fun u : LLFPPeriodPhysicalL2 L => periodRawDiscriminant L u lam) = transferSymbolSeries L (-2 * lam) := by
  funext u
  rw [transferSymbolSeries_eq_rawDiscriminant]
  congr 1
  ring

/-- **`LLFP-Q5-004`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (via the conditional Q5-002 and its parents; shared
contract `LLFPExtBirkhoffContract Φ`, no further hypothesis).  If `h_ell` vanishes identically, then for the Q5-001
path `u(s) = Phi_L^{-1}(z(s))` (base point `u0 ∈ K_E`, finite nonzero `ell` supported in `{E_{-n} > 0}`, any phases)
and every complex `lambda`, `D Delta_{u(0)}(lambda)[u'(0)] = 0`. -/
theorem LLFPQ5004_conditional (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (u0 : LLFPPeriodPhysicalL2 L)
    (hK : LLFPInKE L Φ E u0) (ell : ℤ → ℤ) (hfin : (Function.support ell).Finite) (hne : ell ≠ 0)
    (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) (θ : ℤ → ℝ)
    (hh : ∀ ζ : ℂ, LLFPHEll L Φ E ell hfin ζ = 0) :
    ∀ lam : ℂ,
      fderiv ℝ (fun u : LLFPPeriodPhysicalL2 L => periodRawDiscriminant L u lam)
        (LLFPBirkhoffPeriodMapInv L Φ (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) 0))
        (deriv (fun s : ℝ => LLFPBirkhoffPeriodMapInv L Φ
          (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s)) 0) = 0 := by
  intro lam
  rw [LLFPQ5004_discriminant_eq_transfer]
  have h := (LLFPQ5002_chainRule L Φ hB (-2 * lam) E u0 hK ell hfin hne hactive θ).2
  rw [h]
  exact hh (-2 * lam)

/-- Companion (not part of the source sentence): the zero is not a totalization artifact.  The discriminant is
differentiable at `u(0)` and the scalar curve `s ↦ Delta_{u(s)}(lambda)` has derivative `0` at `0`. -/
theorem LLFPQ5004_companion (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (u0 : LLFPPeriodPhysicalL2 L)
    (hK : LLFPInKE L Φ E u0) (ell : ℤ → ℤ) (hfin : (Function.support ell).Finite) (hne : ell ≠ 0)
    (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) (θ : ℤ → ℝ)
    (hh : ∀ ζ : ℂ, LLFPHEll L Φ E ell hfin ζ = 0) (lam : ℂ) :
    DifferentiableAt ℝ (fun u : LLFPPeriodPhysicalL2 L => periodRawDiscriminant L u lam)
      (LLFPBirkhoffPeriodMapInv L Φ (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) 0)) ∧
    HasDerivAt (fun s : ℝ => periodRawDiscriminant L (LLFPBirkhoffPeriodMapInv L Φ
        (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s)) lam) 0 0 := by
  have e : ∀ u : LLFPPeriodPhysicalL2 L, periodRawDiscriminant L u lam = transferSymbolSeries L (-2 * lam) u :=
    fun u => congrFun (LLFPQ5004_discriminant_eq_transfer L lam) u
  refine ⟨?_, ?_⟩
  · rw [LLFPQ5004_discriminant_eq_transfer]
    exact ((transferSymbolSeries_contDiff_real L (-2 * lam)).differentiable (by simp)).differentiableAt
  have h := (LLFPQ5002_chainRule L Φ hB (-2 * lam) E u0 hK ell hfin hne hactive θ).1
  have h0 : (∑ n ∈ hfin.toFinset, (ell n : ℂ) * LLFPTransferActionDerivative L Φ (-2 * lam) E n) = 0 :=
    hh (-2 * lam)
  rw [h0] at h
  simp only [e]
  exact h

end LiebLiniger.FixedPeriod.Conditional
