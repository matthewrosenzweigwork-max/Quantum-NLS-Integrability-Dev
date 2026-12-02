/-
CONDITIONAL `LLFP-Q5-006` (support-only, not rooted, no ledger credit): "The Birkhoff character polynomial is
globally C1".  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`
l.1169-1175 (`fld:eq:characterpoly`, inside the proof of `fld:prop:Haar`):
`F_ell(u) = prod_n Phi_L(u)_n^(ell_n^+) conj(Phi_L(u)_n)^(ell_n^-)`, `ell_n^+ = max(ell_n, 0)`,
`ell_n^- = max(-ell_n, 0)`, for a finite integer sequence `ell`, is a globally real-C^1 function of `u in L^2(T_L; C)`.

The statement is the ORIGINAL one: no extra hypothesis beyond the shared provider contract
`hB : LLFPExtBirkhoffContract Φ` (EXT-BIRKHOFF stays OPEN), which enters only through the CONDITIONAL parent theorem
`LLFPF0006Conditional_normalization` (F0-006): the period-`L` map `Phi_L = LLFPBirkhoffPeriodMap L Φ`
(`Phi_L(u) = L^(-1/2) Phi_1(L u(L .))`, DEFINED, never assumed) is real-analytic on all of `L^2(T_L)`.  Of the
contract only the BK1 field `analytic` is used (through F0-006), not `sobolev`, `action`, `mass`, the brackets or
`fderiv_zero` directly.

Aux names `LLFPCond_aux_Q5006_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.F0006Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot
open scoped ComplexConjugate

/-- **The Birkhoff character polynomial** `F_ell` of source l.1169-1175 (`fld:eq:characterpoly`) for the period-`L`
Birkhoff coordinates `Phi_L = LLFPBirkhoffPeriodMap L Φ`: for a finitely supported integer sequence `ell`,
`F_ell(u) = prod_{n in supp ell} Phi_L(u)_n ^ (max (ell_n, 0)) * conj (Phi_L(u)_n) ^ (max (-ell_n, 0))`
(`Int.toNat` is `max (.) 0`).  The product runs over the finite support of `ell`; every other index would
contribute the factor `1` (see `LLFPQ5006_birkhoffCharacter_eq_prod_of_support_subset`). -/
def LLFPBirkhoffCharacter (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (ell : ℤ →₀ ℤ) (u : LLFPPeriodPhysicalL2 L) : ℂ :=
  ∏ n ∈ ell.support,
    ((LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n) ^ (ell n).toNat *
      (starRingEnd ℂ ((LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n)) ^ (-ell n).toNat

/-- Exponent zero contributes `1`: the character polynomial may be computed over ANY finite index set containing
the support of `ell` (third step of the proof skeleton). -/
theorem LLFPQ5006_birkhoffCharacter_eq_prod_of_support_subset (L : ℝ) [Fact (0 < L)]
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (ell : ℤ →₀ ℤ) (s : Finset ℤ) (hs : ell.support ⊆ s)
    (u : LLFPPeriodPhysicalL2 L) :
    LLFPBirkhoffCharacter L Φ ell u =
      ∏ n ∈ s, ((LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n) ^ (ell n).toNat *
        (starRingEnd ℂ ((LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n)) ^ (-ell n).toNat := by
  unfold LLFPBirkhoffCharacter
  apply Finset.prod_subset hs
  intro n _ hn
  have h0 : ell n = 0 := by simpa using hn
  simp [h0]

/-- Each coordinate `u ↦ Phi_L(u)_n` is real-analytic on `L^2(T_L)` (from the conditional F0-006 theorem, field
`analytic`; the coordinate functional is a bounded linear map `ell^2 → C`). -/
theorem LLFPCond_aux_Q5006_coord_analytic (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (n : ℤ) :
    AnalyticOnNhd ℝ (fun u : LLFPPeriodPhysicalL2 L => (LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n) Set.univ :=
  ((ContinuousLinearMap.analyticOnNhd ((LLFPCond_aux_F6_coord n).restrictScalars ℝ) _).comp
    (LLFPF0006Conditional_normalization L Φ hB).analytic (Set.mapsTo_univ _ _))

/-- Each conjugated coordinate `u ↦ conj Phi_L(u)_n` is real-analytic. -/
theorem LLFPCond_aux_Q5006_coord_conj_analytic (L : ℝ) [Fact (0 < L)]
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (hB : LLFPExtBirkhoffContract Φ) (n : ℤ) :
    AnalyticOnNhd ℝ
      (fun u : LLFPPeriodPhysicalL2 L => starRingEnd ℂ ((LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n))
      Set.univ :=
  (ContinuousLinearMap.analyticOnNhd (Complex.conjCLE : ℂ →L[ℝ] ℂ) _).comp
    (LLFPCond_aux_Q5006_coord_analytic L Φ hB n) (Set.mapsTo_univ _ _)

/-- **`LLFP-Q5-006`, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (through the conditional `LLFP-F0-006`)**: for every
`L > 0`, every unit-period map `Phi` satisfying the shared contract, and every finitely supported integer sequence
`ell`, the Birkhoff character polynomial `F_ell` is a globally real-`C^1` complex-valued function on
`H = L^2(T_L; C)`. -/
theorem LLFPQ5006Conditional_birkhoffCharacter_C1 (L : ℝ) [Fact (0 < L)]
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (hB : LLFPExtBirkhoffContract Φ) (ell : ℤ →₀ ℤ) :
    ContDiff ℝ 1 (LLFPBirkhoffCharacter L Φ ell) := by
  unfold LLFPBirkhoffCharacter
  refine contDiff_prod (fun n _ => ?_)
  exact ((LLFPCond_aux_Q5006_coord_analytic L Φ hB n).contDiff.pow _).mul
    ((LLFPCond_aux_Q5006_coord_conj_analytic L Φ hB n).contDiff.pow _)

/-- Strengthening (not needed by the source): `F_ell` is real-analytic, hence `C^n` for every `n` (including `ω`). -/
theorem LLFPQ5006Conditional_birkhoffCharacter_analytic (L : ℝ) [Fact (0 < L)]
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (hB : LLFPExtBirkhoffContract Φ) (ell : ℤ →₀ ℤ) :
    AnalyticOnNhd ℝ (LLFPBirkhoffCharacter L Φ ell) Set.univ := by
  unfold LLFPBirkhoffCharacter
  intro u hu
  have h : AnalyticAt ℝ (fun v : LLFPPeriodPhysicalL2 L => ∏ n ∈ ell.support,
      ((LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) n) ^ (ell n).toNat *
        (starRingEnd ℂ ((LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) n)) ^ (-ell n).toNat) u :=
    Finset.analyticAt_fun_prod _ (fun n _ =>
      (((LLFPCond_aux_Q5006_coord_analytic L Φ hB n) u hu).pow _).mul
        (((LLFPCond_aux_Q5006_coord_conj_analytic L Φ hB n) u hu).pow _))
  exact h

end LiebLiniger.FixedPeriod.Conditional
