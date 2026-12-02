/-
CONDITIONAL `LLFP-S4-014` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Classical label majorant and absolute convergence".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.670-674 (the sentence after
`sp:eq:fixedlabelremainder`: "It also passes the majorant in `sp:eq:tailbound` to `r_m^cl`. ... proves absolute convergence of the
classical remainder series"), `A(E) = C exp(c M^{1/4}) (1 + M + sqrt H)` of `sp:thm:rootlimit`/S4-011:

  `|r_m^cl(E)| <= A(E) a_m E_m / <m>^(3/2)` for every `m`,  hence  `sum_m |r_m^cl(E)| <= A(E) S_W(E) < infinity`.

Proof (record skeleton): the accepted S4-012 (`Spectral.quantum_label_remainder_bound`) gives the bound `|r_m^eps(E)| <= A a_m E_m/<m>^(3/2)`
for EVERY `eps > 0` with `C, kappa` depending only on `(c, bounds, L)`; the conditional S4-013 (`LLFPS4013_conditional`) gives
`r_m^eps -> r_m^cl`; closedness of `<=` along `nhdsWithin 0 (Ioi 0)` passes the bound to the limit (contract-free core
`abs_le_of_tendsto_nhdsGT_of_bound`); summation of the nonnegative bounds uses the source admissibility `S_W(E) < infinity`
(`D.admissible`, `Summable (a_m E_m / <m>^(3/2))`; contract-free core `summable_abs_tsum_le`).
Contract fields used: none of its own; `LLFPExtBirkhoffContract` (BK5, BK6) is consumed only through `LLFPS4013_conditional`.  See `S4014.NOTES.md`.
-/
import LiebLiniger.FixedPeriod.Conditional.S4013Conditional
import LiebLiniger.FixedPeriod.Spectral.QuantumRemainderBounds

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal BoundedContinuousFunction

section Core

/-- Contract-free core 1 (closedness of the order relation): if `f eps -> r` as `eps ↓ 0` and `|f eps| <= B` for every `eps > 0`,
then `|r| <= B`. -/
theorem abs_le_of_tendsto_nhdsGT_of_bound {f : ℝ → ℝ} {r B : ℝ}
    (h : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 r)) (hB : ∀ ε : ℝ, 0 < ε → |f ε| ≤ B) : |r| ≤ B :=
  le_of_tendsto h.abs (by filter_upwards [self_mem_nhdsWithin] with ε hε using hB ε hε)

/-- Contract-free core 2 (summation of the majorant): a summable majorant makes `|r|` summable and bounds its sum. -/
theorem summable_abs_tsum_le {r b : ℤ → ℝ} (hb : Summable b) (h : ∀ m, |r m| ≤ b m) :
    Summable (fun m => |r m|) ∧ ∑' m, |r m| ≤ ∑' m, b m := by
  have hs : Summable (fun m => |r m|) := Summable.of_nonneg_of_le (fun m => abs_nonneg _) h hb
  exact ⟨hs, hs.tsum_le_tsum h hb⟩

end Core

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S4-014` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (BK5 `sobolev`, BK6 `action`, only through S4-013; no new field).
Fix `L > 0` and coefficient bounds `b` for `c` (`beta_j = c_j/(j!)^4`, `W = weight c`).  There are constants `C, kappa > 0`, depending only on
`(c, b, L)` and chosen BEFORE the action sequence, such that for every nonnegative admissible `E : ℤ → ℝ` (`hadm` is the source admissibility
`S_W(E) = sum_m a_m E_m/<m>^(3/2) < infinity` as `Summable`, `a_m = W(2 pi m/L)`) and every phases `theta`, with `D` the action carrier built from
`(L, c, b, E)`, `M = sum E`, `H = sum xi_m^2 E_m`, `A(E) = C exp(kappa M^(1/4)) (1 + M + sqrt H)`:
* `|r_m^cl(E)| <= A(E) a_m E_m/<m>^(3/2)` for every `m`;
* `sum_m |r_m^cl(E)|` is summable;
* `sum_m |r_m^cl(E)| <= A(E) S_W(E)`  (`< infinity`). -/
theorem LLFPS4014_conditional (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
        (hadm : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))) (θ : ℤ → ℝ),
        let D : Actions := ⟨L, hL, c, b, E, hE, hadm⟩
        let M := ∑' k : ℤ, E k
        let H := ∑' k : ℤ, (2 * Real.pi * (k : ℝ) / L) ^ 2 * E k
        let A := C * Real.exp (κ * M ^ (1 / 4 : ℝ)) * (1 + M + Real.sqrt H)
        (∀ m : ℤ, |classicalLabelRemainder Φ D θ m| ≤
          A * NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
            (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) ∧
        Summable (fun m : ℤ => |classicalLabelRemainder Φ D θ m|) ∧
        ∑' m : ℤ, |classicalLabelRemainder Φ D θ m| ≤
          A * ∑' m : ℤ, NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
            (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, κ, hκ, h12⟩ := Spectral.quantum_label_remainder_bound b L hL
  refine ⟨C, hC, κ, hκ, ?_⟩
  intro E hE hadm θ D M H A
  have hmem : E ∈ Spectral.admissibleActionSet c L := actions_mem_admissibleActionSet D
  have hm : ∀ m : ℤ, |classicalLabelRemainder Φ D θ m| ≤
      A * NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
    intro m
    refine abs_le_of_tendsto_nhdsGT_of_bound (LLFPS4013_conditional Φ D hB θ m) ?_
    intro ε hε
    have h := h12 E hmem ε hε m
    simp only [quantumLabelRemainder, dif_pos hε]
    exact h.1.trans h.2
  have hb : Summable (fun m : ℤ => A * (NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))) := hadm.mul_left A
  have hm' : ∀ m : ℤ, |classicalLabelRemainder Φ D θ m| ≤
      A * (NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) := fun m => by
    rw [← mul_div_assoc, ← mul_assoc]; exact hm m
  obtain ⟨hs, htsum⟩ := summable_abs_tsum_le hb hm'
  refine ⟨hm, hs, ?_⟩
  rw [tsum_mul_left] at htsum
  exact htsum

/-- The same headline for an arbitrary action carrier `D : Actions` (`D.admissible` is `S_W(D.E) < ∞`): the constants `C, kappa` are those of
the accepted S4-012 for `(D.bounds, D.L)`, hence do not depend on `D.E`, `eps` or `m`. -/
theorem LLFPS4014_conditional_carrier (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ κ : ℝ, 0 < κ ∧
      let M := ∑' k : ℤ, D.E k
      let H := ∑' k : ℤ, (2 * Real.pi * (k : ℝ) / D.L) ^ 2 * D.E k
      let A := C * Real.exp (κ * M ^ (1 / 4 : ℝ)) * (1 + M + Real.sqrt H)
      (∀ m : ℤ, |classicalLabelRemainder Φ D θ m| ≤
        A * NlsGge.Weights.weight D.c (2 * Real.pi * (m : ℝ) / D.L) * D.E m /
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) ∧
      Summable (fun m : ℤ => |classicalLabelRemainder Φ D θ m|) ∧
      ∑' m : ℤ, |classicalLabelRemainder Φ D θ m| ≤
        A * ∑' m : ℤ, NlsGge.Weights.weight D.c (2 * Real.pi * (m : ℝ) / D.L) * D.E m /
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, κ, hκ, h⟩ := LLFPS4014_conditional Φ hB D.bounds D.L D.period_pos
  exact ⟨C, hC, κ, hκ, h D.E D.nonnegative D.admissible θ⟩

end Headline

end LiebLiniger.FixedPeriod.Conditional
