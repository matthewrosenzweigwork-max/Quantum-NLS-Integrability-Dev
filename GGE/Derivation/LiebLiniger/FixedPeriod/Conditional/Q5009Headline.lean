/-
LLFP-Q5-009, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (support-only, not rooted, no ledger credit): "Poisson bracket with a finite
Birkhoff character" (frozen source l.1176-1182, `fld:eq:characterbracket`).  See `Q5009.NOTES.md`.

On `K_E`, `{tau_zeta, F_ell}(u) = i h_ell(zeta) F_ell(u)` with `h_ell(zeta) = sum_n ell_n d_{I_n} tau_zeta(I^E)`.

Proof (record skeleton): the bracket is a derivation in its second slot (`Q5009Bracket`), the two coordinate brackets
`{tau, z_n} = i d_{I_n}tau z_n`, `{tau, conj z_n} = -i d_{I_n}tau conj z_n` are `Q5009Core` (canonicity + angle independence = Q5-008),
so each active factor `z_n^{ell_n^+} conj(z_n)^{ell_n^-}` contributes `i (ell_n^+ - ell_n^-) d_{I_n}tau = i ell_n d_{I_n}tau`
times itself; the product over the finite support gives `i sum_n ell_n d_{I_n}tau * F_ell`.
-/
import LiebLiniger.FixedPeriod.Conditional.Q5009Core

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Conditional.F0015
open LiebLiniger.FixedPeriod.Conditional.Q5009
open scoped ComplexConjugate ENNReal

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`h_ell(zeta) = sum_n ell_n d_{I_n} tau_zeta(I^E)`** (source `fld:eq:h`, l.1150) for a finitely supported integer
sequence `ell`: the sum over the finite support of `ell`, with `d_{I_n} tau_zeta(I^E)` the Q5-002 action derivative
(`LLFPTransferActionDerivative`, `I^E_n = E_{-n}`). -/
def LLFPhEll (ζ : ℂ) (E : ℤ → ℝ) (ell : ℤ →₀ ℤ) : ℂ :=
  ∑ n ∈ ell.support, (ell n : ℂ) * LLFPTransferActionDerivative L Φ ζ E n

/-- One active factor `z_n^{ell_n^+} conj(z_n)^{ell_n^-}` of the character: `{tau, .} = i ell_n d_{I_n}tau * .`. -/
theorem LLFPQ5009_poisson_factor (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (n : ℤ) (k m : ℕ)
    (u : LLFPPeriodPhysicalL2 L) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ)
        (fun v => birkhoffCoord L Φ n v ^ k * starRingEnd ℂ (birkhoffCoord L Φ n v) ^ m) u =
      (Complex.I * ((k : ℂ) - (m : ℂ)) * LLFPPartialAction L Φ ζ n (LLFPBirkhoffPeriodMap L Φ u)) *
        (birkhoffCoord L Φ n u ^ k * starRingEnd ℂ (birkhoffCoord L Φ n u) ^ m) := by
  have hz : DifferentiableAt ℝ (birkhoffCoord L Φ n) u := differentiableAt_coord L hB.toCanonicalMap n u
  have hzc : DifferentiableAt ℝ (fun v => starRingEnd ℂ (birkhoffCoord L Φ n v)) u :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp u hz
  have h1 := LLFPCond_aux_Q5009_logd_pow (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ)
    (birkhoffCoord L Φ n) u _ hz (LLFPQ5009_poisson_coord L Φ hB ζ n u) k
  have h2 := LLFPCond_aux_Q5009_logd_pow (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ)
    (fun v => starRingEnd ℂ (birkhoffCoord L Φ n v)) u _ hzc (LLFPQ5009_poisson_coord_conj L Φ hB ζ n u) m
  rw [LLFPCond_aux_Q5009_logd_mul (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ)
    (fun v => birkhoffCoord L Φ n v ^ k) (fun v => starRingEnd ℂ (birkhoffCoord L Φ n v) ^ m) u _ _
    (hz.pow k) (hzc.pow m) h1 h2]
  ring

/-- **The bracket with the character at an arbitrary point**: `{tau_zeta, F_ell}(u) = i (sum_{n in supp ell} ell_n d_{I_n} tau_zeta)
F_ell(u)`, with `d_{I_n} tau_zeta` taken at the actions `|Phi_L(u)_m|^2` of `u` itself (no torus hypothesis). -/
theorem LLFPQ5009_poisson_character (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (ell : ℤ →₀ ℤ)
    (u : LLFPPeriodPhysicalL2 L) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ)
        (LLFPBirkhoffCharacter L Φ ell) u =
      (∑ n ∈ ell.support, Complex.I * (ell n : ℂ) *
        LLFPPartialAction L Φ ζ n (LLFPBirkhoffPeriodMap L Φ u)) * LLFPBirkhoffCharacter L Φ ell u := by
  classical
  have hchar : LLFPBirkhoffCharacter L Φ ell = fun v => ∏ n ∈ ell.support,
      (birkhoffCoord L Φ n v ^ (ell n).toNat * starRingEnd ℂ (birkhoffCoord L Φ n v) ^ (-ell n).toNat) := rfl
  have hd : ∀ n ∈ ell.support, DifferentiableAt ℝ
      (fun v => birkhoffCoord L Φ n v ^ (ell n).toNat * starRingEnd ℂ (birkhoffCoord L Φ n v) ^ (-ell n).toNat) u := by
    intro n _
    have hz : DifferentiableAt ℝ (birkhoffCoord L Φ n) u := differentiableAt_coord L hB.toCanonicalMap n u
    have hzc : DifferentiableAt ℝ (fun v => starRingEnd ℂ (birkhoffCoord L Φ n v)) u :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp u hz
    exact (hz.pow _).mul (hzc.pow _)
  have hb : ∀ n ∈ ell.support, q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
      (transferSymbolSeries L ζ)
      (fun v => birkhoffCoord L Φ n v ^ (ell n).toNat * starRingEnd ℂ (birkhoffCoord L Φ n v) ^ (-ell n).toNat) u =
      (Complex.I * (ell n : ℂ) * LLFPPartialAction L Φ ζ n (LLFPBirkhoffPeriodMap L Φ u)) *
        (birkhoffCoord L Φ n u ^ (ell n).toNat * starRingEnd ℂ (birkhoffCoord L Φ n u) ^ (-ell n).toNat) := by
    intro n _
    rw [LLFPQ5009_poisson_factor L Φ hB ζ n _ _ u]
    have : ((ell n).toNat : ℂ) - (((-ell n).toNat : ℕ) : ℂ) = (ell n : ℂ) := by
      exact_mod_cast Int.toNat_sub_toNat_neg (ell n)
    rw [this]
  rw [hchar]
  obtain ⟨-, hprod⟩ := LLFPCond_aux_Q5009_logd_prod (volume : Measure (AddCircle L))
    (transferSymbolSeries L ζ) (fun n v => birkhoffCoord L Φ n v ^ (ell n).toNat *
      starRingEnd ℂ (birkhoffCoord L Φ n v) ^ (-ell n).toNat) u _ ell.support hd hb
  exact hprod

/-- **LLFP-Q5-009 (headline, CONDITIONAL on `LLFP-EXT-BIRKHOFF`).**  Poisson bracket of the transfer symbol with a finite
Birkhoff character: for every `u` on the action torus `K_E`,
`{tau_zeta, F_ell}(u) = i h_ell(zeta) F_ell(u)`.  The bracket is the repo's canonical physical bracket
`q4001CanonicalRealPoisson` of `L^2(T_L; C)`; `F_ell = LLFPBirkhoffCharacter` (Q5-006); `h_ell = LLFPhEll`. -/
theorem LLFPQ5009_conditional (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (E : ℤ → ℝ) (ell : ℤ →₀ ℤ)
    (u : LLFPPeriodPhysicalL2 L) (hu : LLFPInKE L Φ E u) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ)
        (LLFPBirkhoffCharacter L Φ ell) u =
      Complex.I * LLFPhEll L Φ ζ E ell * LLFPBirkhoffCharacter L Φ ell u := by
  rw [LLFPQ5009_poisson_character L Φ hB ζ ell u]
  have hsum : ∑ n ∈ ell.support, Complex.I * (ell n : ℂ) *
      LLFPPartialAction L Φ ζ n (LLFPBirkhoffPeriodMap L Φ u) = Complex.I * LLFPhEll L Φ ζ E ell := by
    unfold LLFPhEll
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [LLFPPartialAction_eq, LLFPActionsE_of_KE L Φ E u hu]
    ring
  rw [hsum]

end Headline

end LiebLiniger.FixedPeriod.Conditional
