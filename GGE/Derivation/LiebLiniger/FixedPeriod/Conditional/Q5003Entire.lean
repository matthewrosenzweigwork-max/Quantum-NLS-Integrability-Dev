/-
LLFP-Q5-003, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (support-only, not rooted, no ledger credit):
the finite action-direction transfer derivative is entire.  See `Q5003.NOTES.md`.

For a finite integer sequence `ell` supported on positive actions (`ell n ≠ 0 → 0 < E_{-n}`), the function
`h_ell(zeta) = sum_n ell_n partial_{I_n} tau_zeta (I^E)` is entire in `zeta`.

Proof (the source skeleton).  If `K_E` is empty every `tau_zeta(I^E + s e_n)` is the junk value `0` (no realizing field), so
every `partial_{I_n} tau_zeta (I^E) = 0` and `h_ell = 0`.  Otherwise take `u0 ∈ K_E`: the finite chain rule of the conditional
Q5-002 writes `h_ell(zeta) = D tau_zeta (u(0)) [u'(0)]` along ONE fixed Q5-001 path `u(s) = Phi_L^{-1}(z(s))` that does not
depend on `zeta`, and Q1-025 (`transferMonodromy_and_realDirection_entire`, with `tau_zeta = trace of the centered monodromy`,
Q1-007) says that `zeta ↦ D tau_zeta (u) [h]` is entire for fixed `u`, `h`.
-/
import LiebLiniger.FixedPeriod.Conditional.Q5002Headline
import LiebLiniger.FixedPeriod.Quantum.TransferMonodromyEntire
import LiebLiniger.FixedPeriod.Quantum.TransferMonodromyTheorem

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot MeasureTheory
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal

section Entire

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- (Q1-025 in the form needed here.)  For FIXED `u`, `h`, `zeta ↦ D_u tau_zeta (u) [h]` is entire, where
`tau_zeta = transferSymbolSeries L zeta`. -/
theorem LLFPQ5003_direction_entire (u h : LLFPPeriodPhysicalL2 L) :
    Differentiable ℂ (fun ζ : ℂ => fderiv ℝ (transferSymbolSeries L ζ) u h) := by
  have hfun : ∀ ζ : ℂ, transferSymbolSeries L ζ =
      fun v : LLFPPeriodPhysicalL2 L => Matrix.trace (transferDysonCentered L ζ v (L / 2)) := fun ζ =>
    funext fun v => ((transferMonodromy_wellPosed_and_series L ζ v).2.2.2.2).symm
  simp only [hfun]
  exact (transferMonodromy_and_realDirection_entire L u h).2.1

/-- If `K_E` is empty, every `partial_{I_n} tau_zeta (I^E)` with `E_{-n} > 0` is `0` (the totalized value). -/
theorem LLFPQ5003_actionDerivative_eq_zero (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (E : ℤ → ℝ) (n : ℤ)
    (hn : 0 < E (-n)) (hK : ¬ ∃ u0 : LLFPPeriodPhysicalL2 L, LLFPInKE L Φ E u0) :
    LLFPTransferActionDerivative L Φ ζ E n = 0 := by
  have hfin := LLFPQ5002_single_finite n
  have hact := LLFPQ5002_single_active E n hn
  have hzero : ∀ s : ℝ, LLFPTransferOfActions L Φ ζ (LLFPActionShift E (Pi.single n 1) s) = 0 := by
    intro s
    have hno : ¬ ∃ u : LLFPPeriodPhysicalL2 L,
        ∀ m, LLFPBirkhoffAction L Φ m u = LLFPActionShift E (Pi.single n 1) s m := by
      rintro ⟨u1, hu1⟩
      refine hK ⟨LLFPBirkhoffPeriodMapInv L Φ
        (LLFPActionVariationPath E (Pi.single n 1) hfin (fun _ => 0) (LLFPBirkhoffPeriodMap L Φ u1) 0), ?_⟩
      refine LLFPQ5002_pathAction_zero L Φ E (Pi.single n 1) hfin (fun _ => 0) hB u1 ?_ hact
      intro m hm
      have := hu1 m
      simpa [LLFPActionShift, hm] using this
    simp only [LLFPTransferOfActions, hno, dite_false]
  unfold LLFPTransferActionDerivative
  rw [show (fun s : ℝ => LLFPTransferOfActions L Φ ζ (LLFPActionShift E (Pi.single n 1) s)) = fun _ => 0 from
    funext hzero]
  simp

/-- **`h_ell` is entire** (finite-support-set form): for a finite `ell` supported on positive actions,
`zeta ↦ sum_n ell_n partial_{I_n} tau_zeta (I^E)` is entire. -/
theorem LLFPQ5003_entire_of_finite (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (ell : ℤ → ℤ)
    (hfin : (Function.support ell).Finite) (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) :
    Differentiable ℂ (fun ζ : ℂ =>
      ∑ n ∈ hfin.toFinset, (ell n : ℂ) * LLFPTransferActionDerivative L Φ ζ E n) := by
  by_cases hK : ∃ u0 : LLFPPeriodPhysicalL2 L, LLFPInKE L Φ E u0
  · obtain ⟨u0, hu0⟩ := hK
    by_cases hne : ell = 0
    · subst hne
      simp
    · -- one fixed path, independent of `zeta`
      set w := LLFPActionVariationPath E ell hfin (fun _ => 0) (LLFPBirkhoffPeriodMap L Φ u0) with hw
      have hfun : (fun ζ : ℂ => ∑ n ∈ hfin.toFinset, (ell n : ℂ) * LLFPTransferActionDerivative L Φ ζ E n) =
          fun ζ : ℂ => fderiv ℝ (transferSymbolSeries L ζ) (LLFPBirkhoffPeriodMapInv L Φ (w 0))
            (deriv (fun s : ℝ => LLFPBirkhoffPeriodMapInv L Φ (w s)) 0) :=
        funext fun ζ => (LLFPQ5002_chainRule L Φ hB ζ E u0 hu0 ell hfin hne hactive (fun _ => 0)).2.symm
      rw [hfun]
      exact LLFPQ5003_direction_entire L _ _
  · have hz : ∀ ζ : ℂ, ∑ n ∈ hfin.toFinset, (ell n : ℂ) * LLFPTransferActionDerivative L Φ ζ E n = 0 := by
      intro ζ
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn' : ell n ≠ 0 := by simpa using hn
      rw [LLFPQ5003_actionDerivative_eq_zero L Φ hB ζ E n (hactive n hn') hK, mul_zero]
    simp only [hz]
    exact differentiable_const _

end Entire

/-- **`LLFP-Q5-003`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (through the conditional Q5-002, F0-017, Q5-001, F0-006;
shared contract `LLFPExtBirkhoffContract Φ`).  For a finitely supported integer sequence `ell` supported on positive
actions (`ell.support ⊆ {n | 0 < E_{-n}}`, `I^E_n = E_{-n}`), the function
`h_ell(zeta) = sum_{n ∈ ell.support} ell_n partial_{I_n} tau_zeta (I^E)` is entire in `zeta`. -/
theorem LLFPQ5003_conditional (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (ell : ℤ →₀ ℤ) (hactive : ∀ n ∈ ell.support, 0 < E (-n)) :
    Differentiable ℂ (fun ζ : ℂ =>
      ∑ n ∈ ell.support, (ell n : ℂ) * LLFPTransferActionDerivative L Φ ζ E n) := by
  have hfin : (Function.support (ell : ℤ → ℤ)).Finite :=
    ell.support.finite_toSet.subset fun n hn => by simpa using hn
  have := LLFPQ5003_entire_of_finite L Φ hB E ell hfin
    (fun n hn => hactive n (Finsupp.mem_support_iff.mpr hn))
  have hts : hfin.toFinset = ell.support := by
    ext n
    simp
  rw [hts] at this
  exact this

end LiebLiniger.FixedPeriod.Conditional
