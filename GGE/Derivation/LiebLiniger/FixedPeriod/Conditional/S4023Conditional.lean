/-
CONDITIONAL `LLFP-S4-023` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Almost-sure and finite-Lp full-weight convergence".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.682-701 (`sp:eq:gaussianmgf`, `sp:eq:majorant`):

  the `l1` label discrepancy `sum_m |r_m^eps - r_m^cl|` converges to `0` `P_W`-almost surely and in `L^p(P_W)` for every finite `1 <= p`;
  consequently `R_eps -> R_cl` almost surely and in every such `L^p`.

Proof (record skeleton): (1) `P_W`-a.e. `E` is admissible (accepted `Spectral.admissibleActionSet_ae`); (2) on the admissible set the deterministic
`l1` convergence is the conditional S4-015 (`LLFPS4015_conditional_carrier`); (3) the zero-extended discrepancy is measurable (conditional S4-024) and
bounded by `2 A S_W = 2 * fullRemainderEnvelope` (per-label majorants: accepted S4-012 `quantum_label_remainder_bound` for `r^eps`, its limit
along `eps_n = 1/(n+1)` for `r^cl`), the envelope lies in `L^p(P_W)` for every `1 <= p < ∞` (accepted S4-022 `remainder_envelope_memLp`), so contract-free
dominated convergence in `L^p` (`S4023Core.tendsto_eLpNorm_zero_of_dominated`, along the countably generated filter `𝓝[>] 0`) applies;
(4) `|R_eps - R_cl| <= sum_m |r_m^eps - r_m^cl|` (accepted S4-017 `quantumRemainderExtended_eq_tsum` and absolute summability).
Contract fields used: none of its own; `LLFPExtBirkhoffContract` (BK5, BK6) is consumed only through the conditional S4-015 / S4-024 (hence S4-013 / S4-014).
Open graph parents: EXT-BIRKHOFF (via S4-013/014/015/024), NLS-UNIT (via the F0-006..F0-010 chain below S4-013).  See `S4023.NOTES.md`.
-/
import LiebLiniger.FixedPeriod.Conditional.S4024Conditional
import LiebLiniger.FixedPeriod.Conditional.S4023Core
import LiebLiniger.FixedPeriod.Spectral.ProbabilityEnvelope

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

namespace S4023

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.PhysicalQuantiles
open LiebLiniger.FixedPeriod.Conditional.S4024
open scoped Topology ENNReal BoundedContinuousFunction

section Definitions

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The zero-extended `l1` discrepancy as a function of `ε : ℝ` (value `0` for `ε ≤ 0`, where no roots exist; only `ε > 0` matters for the
filter `𝓝[>] 0`). -/
def discFn {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) (ε : ℝ) (E : ℤ → ℝ) : ℝ := by
  classical
  exact if h : 0 < ε then labelDiscrepancyExt Φ b L hL θ ε h E else 0

variable {Φ}

/-- The finite quantum remainder `R_ε = ∑_m r_m^ε` (accepted S4-017 `quantumRemainderExtended`, zero off the admissible set) as a function of
`ε : ℝ` (value `0` for `ε ≤ 0`). -/
def quantumRemainderFn {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (ε : ℝ) (E : ℤ → ℝ) : ℝ := by
  classical
  exact if h : 0 < ε then Spectral.quantumRemainderExtended b L ε hL h E else 0

theorem discFn_of_pos {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) {ε : ℝ} (hε : 0 < ε) (E : ℤ → ℝ) :
    discFn Φ b L hL θ ε E = labelDiscrepancyExt Φ b L hL θ ε hε E := by
  simp only [discFn, dite_eq_left hε]

theorem quantumRemainderFn_of_pos {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) (E : ℤ → ℝ) :
    quantumRemainderFn b L hL ε E = Spectral.quantumRemainderExtended b L ε hL hε E := by
  simp only [quantumRemainderFn, dite_eq_left hε]

end Definitions

section Majorant

variable {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

/-- The real summand of the source admissibility sum `S_W(E)`. -/
def wt {c : ℕ → ℝ} (L : ℝ) (E : ℤ → ℝ) (m : ℤ) : ℝ :=
  NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m / (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)

/-- `A(E) = C exp(κ M^(1/4)) (1 + M + √H)` with `M = ∑ E`, `H = ∑ ξ_m² E_m`. -/
def envA (L C κ : ℝ) (E : ℤ → ℝ) : ℝ :=
  C * Real.exp (κ * (∑' k : ℤ, E k) ^ (1 / 4 : ℝ)) *
    (1 + (∑' k : ℤ, E k) + Real.sqrt (∑' k : ℤ, (2 * Real.pi * (k : ℝ) / L) ^ 2 * E k))

/-- The accepted S4-022 envelope `C exp(κ M^(1/4)) (1 + M + √H) S_W` equals `∑_m A(E) a_m E_m/<m>^(3/2)` (real sums). -/
theorem envelope_eq {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L C κ : ℝ) (E : ℤ → ℝ) :
    Spectral.fullRemainderEnvelope b L C κ E = ∑' m : ℤ, envA L C κ E * wt (c := c) L E m := by
  have h1 : Spectral.realWeightedActionSum Spectral.massActionCoefficients E = ∑' k : ℤ, E k := by
    unfold Spectral.realWeightedActionSum
    exact tsum_congr (fun k => by simp [Spectral.massActionCoefficients])
  have h2 : Spectral.realWeightedActionSum (Spectral.energyActionCoefficients L) E =
      ∑' k : ℤ, (2 * Real.pi * (k : ℝ) / L) ^ 2 * E k := by
    unfold Spectral.realWeightedActionSum
    exact tsum_congr (fun k => rfl)
  have h3 := Spectral.realFullWeightActionSum_eq b L E
  rw [tsum_mul_left]
  unfold Spectral.fullRemainderEnvelope envA wt
  rw [h1, h2, h3]

/-- Per-label majorants (S4-012 for `r^ε`; its `ε_n`-limit for `r^cl`) with constants chosen before `E`, `ε`, `m`, and the envelope identity. -/
theorem label_majorants (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ E : ℤ → ℝ, E ∈ Spectral.admissibleActionSet c L →
      Summable (fun m : ℤ => envA L C κ E * wt (c := c) L E m) ∧
      (∀ (ε : ℝ) (hε : 0 < ε) (m : ℤ),
        |Spectral.quantumLabelRemainderExtended b L ε hL hε m E| ≤ envA L C κ E * wt (c := c) L E m) ∧
      (∀ m : ℤ, |classicalLabelRemainderExt Φ b L hL θ m E| ≤ envA L C κ E * wt (c := c) L E m) := by
  obtain ⟨C, hC, κ, hκ, h12⟩ := Spectral.quantum_label_remainder_bound b L hL
  refine ⟨C, hC, κ, hκ, ?_⟩
  intro E hE
  have hadm : Summable (wt (c := c) L E) := (Spectral.fullWeightActionSum_ne_top_iff b L E hE.1).1 hE.2.ne
  have hq : ∀ (ε : ℝ) (hε : 0 < ε) (m : ℤ),
      |Spectral.quantumLabelRemainderExtended b L ε hL hε m E| ≤ envA L C κ E * wt (c := c) L E m := by
    intro ε hε m
    have h := h12 E hE ε hε m
    have h2 := h.1.trans h.2
    unfold envA wt
    rw [← mul_div_assoc, ← mul_assoc]
    exact h2
  refine ⟨hadm.mul_left _, hq, fun m => ?_⟩
  have hlim := (classicalLabelRemainderExt_tendsto Φ hB b L hL θ m E).abs
  exact le_of_tendsto' hlim (fun n => hq _ (eps_pos n) m)

end Majorant

section Deterministic

variable {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

/-- `|R_ε - R_cl| ≤ ∑_m |r_m^ε - r_m^cl|` at EVERY `E` (zero extensions): `R_ε = ∑ r_m^ε` (accepted S4-017 `quantumRemainderExtended_eq_tsum`),
`R_cl = ∑ r_m^cl` (absolutely summable), and the discrepancy series is summable. -/
theorem abs_remainder_sub_le (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (θ : ℤ → ℝ) {ε : ℝ} (hε : 0 < ε) (E : ℤ → ℝ) :
    |Spectral.quantumRemainderExtended b L ε hL hε E - classicalRemainderExt Φ b L hL θ E| ≤
      labelDiscrepancyExt Φ b L hL θ ε hε E := by
  obtain ⟨hqs, hqeq⟩ := Spectral.quantumRemainderExtended_eq_tsum b L ε hL hε E
  have hcs : Summable (fun m : ℤ => classicalLabelRemainderExt Φ b L hL θ m E) :=
    (classicalLabelRemainderExt_summable_abs Φ hB b L hL θ E).of_abs
  have hds := labelDiscrepancyExt_summable Φ hB b L hL θ hε E
  have hsub : Spectral.quantumRemainderExtended b L ε hL hε E - classicalRemainderExt Φ b L hL θ E =
      ∑' m : ℤ, (Spectral.quantumLabelRemainderExtended b L ε hL hε m E - classicalLabelRemainderExt Φ b L hL θ m E) := by
    rw [hqeq, classicalRemainderExt, hqs.tsum_sub hcs]
  rw [hsub]
  have := norm_tsum_le_tsum_norm (f := fun m : ℤ =>
    Spectral.quantumLabelRemainderExtended b L ε hL hε m E - classicalLabelRemainderExt Φ b L hL θ m E)
    (by simpa only [Real.norm_eq_abs] using hds)
  simpa only [Real.norm_eq_abs, labelDiscrepancyExt] using this

/-- (CONDITIONAL, S4-015) Deterministic convergence on the admissible set, in the zero-extended form along `𝓝[>] 0`. -/
theorem discFn_tendsto_of_mem (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (θ : ℤ → ℝ) {E : ℤ → ℝ} (hE : E ∈ Spectral.admissibleActionSet c L) :
    Tendsto (fun ε : ℝ => discFn Φ b L hL θ ε E) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, hC, κ, hκ, hh⟩ := LLFPS4015_conditional_carrier Φ (actionsOfAdmissible b L hL E hE) hB θ
  refine hh.2.1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [discFn_of_pos b L hL θ (Set.mem_Ioi.1 hε) E, labelDiscrepancyExt_of_mem b L hL θ (Set.mem_Ioi.1 hε) hE]

/-- (CONDITIONAL) The discrepancy tends to `0` at EVERY `E` (off the admissible set both the zero extension and the discrepancy vanish). -/
theorem discFn_tendsto (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (θ : ℤ → ℝ) (E : ℤ → ℝ) :
    Tendsto (fun ε : ℝ => discFn Φ b L hL θ ε E) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  by_cases h : E ∈ Spectral.admissibleActionSet c L
  · exact discFn_tendsto_of_mem hB b L hL θ h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [discFn_of_pos b L hL θ (Set.mem_Ioi.1 hε) E, labelDiscrepancyExt_of_not_mem b L hL θ (Set.mem_Ioi.1 hε) h]

/-- (CONDITIONAL) `R_ε → R_cl` at EVERY `E` along `𝓝[>] 0`. -/
theorem quantumRemainderFn_tendsto (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (θ : ℤ → ℝ) (E : ℤ → ℝ) :
    Tendsto (fun ε : ℝ => quantumRemainderFn b L hL ε E) (𝓝[>] (0 : ℝ)) (𝓝 (classicalRemainderExt Φ b L hL θ E)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (discFn_tendsto hB b L hL θ E)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' := Set.mem_Ioi.1 hε
  rw [quantumRemainderFn_of_pos b L hL hε', discFn_of_pos b L hL θ hε', Real.norm_eq_abs]
  exact abs_remainder_sub_le hB b L hL θ hε' E

end Deterministic

section Core

/-- Contract-free core (summation of a majorant, signed form): `|∑ f| ≤ ∑ g` when `|f m| ≤ g m` and `g` is summable. -/
theorem abs_tsum_le_of_bound {f g : ℤ → ℝ} (hg : Summable g) (h : ∀ m, |f m| ≤ g m) : |∑' m, f m| ≤ ∑' m, g m := by
  have hs : Summable (fun m => |f m|) := Summable.of_nonneg_of_le (fun m => abs_nonneg _) h hg
  have := norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hs)
  rw [Real.norm_eq_abs] at this
  exact this.trans (hs.tsum_le_tsum h hg)

end Core

section Probabilistic

variable {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

theorem labelDiscrepancyExt_nonneg {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (E : ℤ → ℝ) : 0 ≤ labelDiscrepancyExt Φ b L hL θ ε hε E :=
  tsum_nonneg (fun _ => abs_nonneg _)

/-- (CONDITIONAL) The envelope domination on the admissible set, with constants `C, κ > 0` chosen before `E` and `ε`: for every admissible `E`,
`ε > 0`: `∑_m |r_m^ε - r_m^cl| ≤ 2 Env(E)`, `|R_ε| ≤ Env(E)`, `|R_cl| ≤ Env(E)`, where `Env = A S_W` is the accepted S4-022 envelope
`Spectral.fullRemainderEnvelope b L C κ`. -/
theorem admissible_bounds (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ E : ℤ → ℝ, E ∈ Spectral.admissibleActionSet c L →
      (∀ (ε : ℝ) (hε : 0 < ε), labelDiscrepancyExt Φ b L hL θ ε hε E ≤ 2 * Spectral.fullRemainderEnvelope b L C κ E) ∧
      (∀ (ε : ℝ) (hε : 0 < ε), |Spectral.quantumRemainderExtended b L ε hL hε E| ≤ Spectral.fullRemainderEnvelope b L C κ E) ∧
      |classicalRemainderExt Φ b L hL θ E| ≤ Spectral.fullRemainderEnvelope b L C κ E := by
  obtain ⟨C, hC, κ, hκ, hmaj⟩ := label_majorants hB b L hL θ
  refine ⟨C, hC, κ, hκ, fun E hE => ?_⟩
  obtain ⟨hs, hq, hcl⟩ := hmaj E hE
  rw [envelope_eq b L C κ E]
  refine ⟨fun ε hε => ?_, fun ε hε => ?_, ?_⟩
  · have hds := labelDiscrepancyExt_summable Φ hB b L hL θ hε E
    have hle : ∀ m : ℤ, |Spectral.quantumLabelRemainderExtended b L ε hL hε m E - classicalLabelRemainderExt Φ b L hL θ m E| ≤
        2 * (envA L C κ E * wt (c := c) L E m) := fun m => by
      calc _ ≤ |Spectral.quantumLabelRemainderExtended b L ε hL hε m E| + |classicalLabelRemainderExt Φ b L hL θ m E| := abs_sub _ _
        _ ≤ envA L C κ E * wt (c := c) L E m + envA L C κ E * wt (c := c) L E m := add_le_add (hq ε hε m) (hcl m)
        _ = _ := by ring
    have := hds.tsum_le_tsum hle (hs.mul_left 2)
    rw [tsum_mul_left] at this
    exact this
  · rw [(Spectral.quantumRemainderExtended_eq_tsum b L ε hL hε E).2]
    exact abs_tsum_le_of_bound hs (hq ε hε)
  · exact abs_tsum_le_of_bound hs hcl

/-- (CONDITIONAL, `L^p`) For every real `1 ≤ p`: the discrepancy, `R_ε` and `R_cl` lie in `L^p(P_W)` (`ε > 0`), the discrepancy and `R_ε - R_cl`
tend to `0` in `eLpNorm` along `𝓝[>] 0`. -/
theorem Lp_part (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    (∀ (ε : ℝ) (hε : 0 < ε),
      MemLp (labelDiscrepancyExt Φ b L hL θ ε hε) (ENNReal.ofReal p) (Spectral.fullWeightActionLaw b L)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (discFn Φ b L hL θ ε) (ENNReal.ofReal p) (Spectral.fullWeightActionLaw b L))
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    MemLp (classicalRemainderExt Φ b L hL θ) (ENNReal.ofReal p) (Spectral.fullWeightActionLaw b L) ∧
    (∀ (ε : ℝ) (hε : 0 < ε),
      MemLp (Spectral.quantumRemainderExtended b L ε hL hε) (ENNReal.ofReal p) (Spectral.fullWeightActionLaw b L)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (fun E => quantumRemainderFn b L hL ε E - classicalRemainderExt Φ b L hL θ E)
      (ENNReal.ofReal p) (Spectral.fullWeightActionLaw b L)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, hC, κ, hκ, hb⟩ := admissible_bounds hB b L hL θ
  have hae := Spectral.admissibleActionSet_ae b L
  have hG := Spectral.remainder_envelope_memLp b L hL C κ hκ p hp
  have hG2 : MemLp (fun E => 2 * Spectral.fullRemainderEnvelope b L C κ E) (ENNReal.ofReal p) (Spectral.fullWeightActionLaw b L) :=
    hG.const_mul 2
  have hdisc : ∀ (ε : ℝ) (hε : 0 < ε), ∀ᵐ E ∂Spectral.fullWeightActionLaw b L,
      ‖labelDiscrepancyExt Φ b L hL θ ε hε E‖ ≤ ‖2 * Spectral.fullRemainderEnvelope b L C κ E‖ := by
    intro ε hε
    filter_upwards [hae] with E hE
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (labelDiscrepancyExt_nonneg b L hL θ hε E)]
    exact ((hb E hE).1 ε hε).trans (le_abs_self _)
  have hdiscMeas : ∀ (ε : ℝ) (hε : 0 < ε), Measurable (labelDiscrepancyExt Φ b L hL θ ε hε) :=
    fun ε hε => labelDiscrepancyExt_measurable Φ hB b L hL θ hε
  refine ⟨fun ε hε => hG2.of_le (hdiscMeas ε hε).aestronglyMeasurable (hdisc ε hε), ?_, ?_, ?_, ?_⟩
  · refine (S4023Core.tendsto_eLpNorm_zero_of_dominated (G := fun E => 2 * Spectral.fullRemainderEnvelope b L C κ E) hp hG2 ?_ ?_
      (Eventually.of_forall (discFn_tendsto hB b L hL θ))).1
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' := Set.mem_Ioi.1 hε
      have : discFn Φ b L hL θ ε = labelDiscrepancyExt Φ b L hL θ ε hε' := funext (discFn_of_pos b L hL θ hε')
      rw [this]; exact hdiscMeas ε hε'
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' := Set.mem_Ioi.1 hε
      filter_upwards [hdisc ε hε'] with E hE
      rwa [discFn_of_pos b L hL θ hε']
  · refine hG.of_le (classicalRemainderExt_measurable Φ hB b L hL θ).aestronglyMeasurable ?_
    filter_upwards [hae] with E hE
    exact (((hb E hE).2.2).trans (le_abs_self _)).trans_eq' (Real.norm_eq_abs _)
  · intro ε hε
    refine hG.of_le (Spectral.quantumRemainderExtended_measurable b L ε hL hε).aestronglyMeasurable ?_
    filter_upwards [hae] with E hE
    exact (((hb E hE).2.1 ε hε).trans (le_abs_self _)).trans_eq' (Real.norm_eq_abs _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (S4023Core.tendsto_eLpNorm_zero_of_dominated (G := fun E => 2 * Spectral.fullRemainderEnvelope b L C κ E) hp hG2 ?_ ?_
        (Eventually.of_forall (discFn_tendsto hB b L hL θ))).1
      (Eventually.of_forall fun _ => zero_le) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' := Set.mem_Ioi.1 hε
      have : discFn Φ b L hL θ ε = labelDiscrepancyExt Φ b L hL θ ε hε' := funext (discFn_of_pos b L hL θ hε')
      rw [this]; exact hdiscMeas ε hε'
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' := Set.mem_Ioi.1 hε
      filter_upwards [hdisc ε hε'] with E hE
      rwa [discFn_of_pos b L hL θ hε']
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' := Set.mem_Ioi.1 hε
      refine eLpNorm_mono_ae ?_ (Eventually.of_forall fun E => ?_)
      · have hm : Measurable (fun E => quantumRemainderFn b L hL ε E - classicalRemainderExt Φ b L hL θ E) := by
          have : quantumRemainderFn b L hL ε = Spectral.quantumRemainderExtended b L ε hL hε' :=
            funext (quantumRemainderFn_of_pos b L hL hε')
          rw [this]
          exact (Spectral.quantumRemainderExtended_measurable b L ε hL hε').sub (classicalRemainderExt_measurable Φ hB b L hL θ)
        exact hm.aestronglyMeasurable
      · rw [quantumRemainderFn_of_pos b L hL hε', discFn_of_pos b L hL θ hε', Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (labelDiscrepancyExt_nonneg b L hL θ hε' E)]
        exact abs_remainder_sub_le hB b L hL θ hε' E

end Probabilistic

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S4-023` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (BK5 `sobolev`, BK6 `action`, only through S4-013/S4-014/S4-015/S4-024; no
new field).  Fix `L > 0`, coefficient bounds `b` for `c` (`W = weight c`), phases `θ`; `P_W = Spectral.fullWeightActionLaw b L` (countable product
of exponential laws of rates `a_m = W(ξ_m)`); `ℤ → ℝ` carries the product sigma-algebra; all objects are the zero extensions off
`Spectral.admissibleActionSet c L` (the source admissible set `S_W(E) < ∞`), `discFn ε E = ∑_m |r_m^ε(E) - r_m^cl(E)|` and
`quantumRemainderFn ε E = R_ε(E)` (`0` for `ε ≤ 0`, irrelevant for `𝓝[>] 0`); `R_cl = classicalRemainderExt`.
* (a) `P_W`-a.e. `E` is admissible;
* (b) deterministic: for every admissible `E`, `discFn ε E → 0` and `R_ε(E) → R_cl(E)` as `ε → 0+` (`𝓝[>] 0`, the full continuum);
* (c) almost sure: for `P_W`-a.e. `E`, the same two limits (along `𝓝[>] 0`);
* (d) `L^p(P_W)`, every real `1 ≤ p` (genuine `MemLp`/`eLpNorm` at `ENNReal.ofReal p`): for each `ε > 0` the discrepancy, `R_ε`, and `R_cl`
  are in `L^p(P_W)`, `eLpNorm (discFn ε) → 0` and `eLpNorm (R_ε - R_cl) → 0` along `𝓝[>] 0`. -/
theorem LLFPS4023_conditional (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (θ : ℤ → ℝ) :
    (∀ᵐ E ∂Spectral.fullWeightActionLaw b L, E ∈ Spectral.admissibleActionSet c L) ∧
    (∀ E : ℤ → ℝ, E ∈ Spectral.admissibleActionSet c L →
      Tendsto (fun ε : ℝ => discFn Φ b L hL θ ε E) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => quantumRemainderFn b L hL ε E) (𝓝[>] (0 : ℝ)) (𝓝 (classicalRemainderExt Φ b L hL θ E))) ∧
    (∀ᵐ E ∂Spectral.fullWeightActionLaw b L,
      Tendsto (fun ε : ℝ => discFn Φ b L hL θ ε E) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => quantumRemainderFn b L hL ε E) (𝓝[>] (0 : ℝ)) (𝓝 (classicalRemainderExt Φ b L hL θ E))) ∧
    (∀ p : ℝ, 1 ≤ p →
      (∀ (ε : ℝ) (hε : 0 < ε),
        MemLp (labelDiscrepancyExt Φ b L hL θ ε hε) (ENNReal.ofReal p) (Spectral.fullWeightActionLaw b L)) ∧
      Tendsto (fun ε : ℝ => eLpNorm (discFn Φ b L hL θ ε) (ENNReal.ofReal p) (Spectral.fullWeightActionLaw b L))
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      MemLp (classicalRemainderExt Φ b L hL θ) (ENNReal.ofReal p) (Spectral.fullWeightActionLaw b L) ∧
      (∀ (ε : ℝ) (hε : 0 < ε),
        MemLp (Spectral.quantumRemainderExtended b L ε hL hε) (ENNReal.ofReal p) (Spectral.fullWeightActionLaw b L)) ∧
      Tendsto (fun ε : ℝ => eLpNorm (fun E => quantumRemainderFn b L hL ε E - classicalRemainderExt Φ b L hL θ E)
        (ENNReal.ofReal p) (Spectral.fullWeightActionLaw b L)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :=
  ⟨Spectral.admissibleActionSet_ae b L,
    fun E _ => ⟨discFn_tendsto hB b L hL θ E, quantumRemainderFn_tendsto hB b L hL θ E⟩,
    Eventually.of_forall fun E => ⟨discFn_tendsto hB b L hL θ E, quantumRemainderFn_tendsto hB b L hL θ E⟩,
    fun _ hp => Lp_part hB b L hL θ hp⟩

/-- The same statement along the sequence `ε_n = 1/(n+1)` of the record's proof skeleton, with the exact (non-totalized) objects
`labelDiscrepancyExt` and `Spectral.quantumRemainderExtended`. -/
theorem LLFPS4023_conditional_eps_seq (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (θ : ℤ → ℝ) :
    (∀ᵐ E ∂Spectral.fullWeightActionLaw b L,
      Tendsto (fun n : ℕ => labelDiscrepancyExt Φ b L hL θ (1 / ((n : ℝ) + 1)) (eps_pos n) E) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => Spectral.quantumRemainderExtended b L (1 / ((n : ℝ) + 1)) hL (eps_pos n) E) atTop
        (𝓝 (classicalRemainderExt Φ b L hL θ E))) ∧
    (∀ p : ℝ, 1 ≤ p →
      Tendsto (fun n : ℕ => eLpNorm (labelDiscrepancyExt Φ b L hL θ (1 / ((n : ℝ) + 1)) (eps_pos n)) (ENNReal.ofReal p)
        (Spectral.fullWeightActionLaw b L)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun E => Spectral.quantumRemainderExtended b L (1 / ((n : ℝ) + 1)) hL (eps_pos n) E -
        classicalRemainderExt Φ b L hL θ E) (ENNReal.ofReal p) (Spectral.fullWeightActionLaw b L)) atTop (𝓝 0)) := by
  obtain ⟨-, -, hae, hLp⟩ := LLFPS4023_conditional Φ hB b L hL θ
  refine ⟨?_, fun p hp => ?_⟩
  · filter_upwards [hae] with E hE
    refine ⟨(hE.1.comp tendsto_eps_nhdsGT).congr (fun n => discFn_of_pos b L hL θ (eps_pos n) E),
      (hE.2.comp tendsto_eps_nhdsGT).congr (fun n => quantumRemainderFn_of_pos b L hL (eps_pos n) E)⟩
  · obtain ⟨-, h2, -, -, h5⟩ := hLp p hp
    refine ⟨(h2.comp tendsto_eps_nhdsGT).congr (fun n => ?_), (h5.comp tendsto_eps_nhdsGT).congr (fun n => ?_)⟩
    · have : discFn Φ b L hL θ (1 / ((n : ℝ) + 1)) = labelDiscrepancyExt Φ b L hL θ (1 / ((n : ℝ) + 1)) (eps_pos n) :=
        funext (discFn_of_pos b L hL θ (eps_pos n))
      simp only [Function.comp, this]
    · have : quantumRemainderFn b L hL (1 / ((n : ℝ) + 1)) = Spectral.quantumRemainderExtended b L (1 / ((n : ℝ) + 1)) hL (eps_pos n) :=
        funext (quantumRemainderFn_of_pos b L hL (eps_pos n))
      simp only [Function.comp, this]

end Headline

end S4023

end LiebLiniger.FixedPeriod.Conditional
