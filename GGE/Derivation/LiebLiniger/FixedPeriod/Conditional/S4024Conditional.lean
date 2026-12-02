/-
CONDITIONAL `LLFP-S4-024` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Classical remainder and label-discrepancy measurability".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.687-701:

  every classical per-label remainder `r_m^cl`, its absolutely convergent total `R_cl = sum_m r_m^cl`, and the `l1` quantum-classical
  discrepancy `sum_m |r_m^eps - r_m^cl|` are measurable functions of `E` (product sigma-algebra on `ℤ → ℝ`) after zero extension
  off the admissible set `Spectral.admissibleActionSet c L`.

Proof (record skeleton): with `eps_n = 1/(n+1)` the conditional S4-013 (`LLFPS4013_conditional`) gives, for every `E`, `r_{m}^{eps_n}(E) -> r_m^cl(E)`
(admissible `E`) while both sides are `0` off the admissible set (accepted S4-017 `quantumLabelRemainderExtended_eq_zero`); every
`E ↦ r_m^{eps_n}(E)` (zero extended) is measurable (accepted S4-017 `quantumLabelRemainderExtended_measurable`), hence so is the pointwise
limit (`measurable_of_tendsto_metrizable`).  The admissible set is measurable (accepted `admissibleActionSet_measurable`, used inside S4-017).
The total and the `l1` discrepancy are countable (`ℤ`-indexed) sums of measurable functions, summable at EVERY `E` (S4-014 / S4-015 for admissible
`E`, `0 = 0` off the admissible set); countable sums are measurable (contract-free core `measurable_tsum_int_of_summable`: limit of the measurable
partial sums over `Finset.Icc (-R) R`).
Contract fields used: none of its own; `LLFPExtBirkhoffContract` (BK5, BK6) is consumed only through `LLFPS4013_conditional`,
`LLFPS4014_conditional_carrier`, `LLFPS4015_conditional_carrier`.  See `S4024.NOTES.md`.
-/
import LiebLiniger.FixedPeriod.Conditional.S4015Conditional
import LiebLiniger.FixedPeriod.Spectral.RemainderBounds

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

namespace S4024

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal BoundedContinuousFunction

section Core

/-- Contract-free core 1 (countable sums of measurable functions are measurable): if every `f m` is measurable and `m ↦ f m x` is summable
for every `x`, then `x ↦ ∑' m, f m x` is measurable.  (`ℤ`-indexed; limit of the measurable finite partial sums over `Finset.Icc (-R) R`.) -/
theorem measurable_tsum_int_of_summable {α : Type*} [MeasurableSpace α] {f : ℤ → α → ℝ}
    (hf : ∀ m, Measurable (f m)) (hs : ∀ x, Summable (fun m => f m x)) :
    Measurable (fun x => ∑' m, f m x) := by
  have hT : Tendsto (fun R : ℕ => (Finset.Icc (-(R : ℤ)) (R : ℤ))) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun R S hRS => ?_) (fun x => ?_)
    · intro y hy
      rw [Finset.mem_Icc] at hy ⊢
      have : (R : ℤ) ≤ S := by exact_mod_cast hRS
      omega
    · refine ⟨x.natAbs, ?_⟩
      rw [Finset.mem_Icc]
      omega
  refine measurable_of_tendsto_metrizable (f := fun (R : ℕ) x => ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), f m x)
    (fun R => Finset.measurable_sum _ (fun m _ => hf m)) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact (hs x).hasSum.comp hT

/-- The sequence `eps_n = 1/(n+1)` is positive. -/
theorem eps_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity

/-- Contract-free core 2: `eps_n = 1/(n+1) -> 0` from the right. -/
theorem tendsto_eps_nhdsGT : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => eps_pos n⟩

/-- Contract-free core 3 (sequential limit): a pointwise limit of measurable real functions along `ℕ` is measurable. -/
theorem measurable_of_pointwise_tendsto_nat {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Measurable (f n)) (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : Measurable g :=
  measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 hlim)

end Core

section Definitions

/-- The action carrier `Actions` built from a point of the source admissible set `admissibleActionSet c L` (nonnegative `E` with
`S_W(E) < ∞`, the latter read in the extended nonnegative reals). -/
def actionsOfAdmissible {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ)
    (hE : E ∈ Spectral.admissibleActionSet c L) : Actions :=
  ⟨L, hL, c, b, E, hE.1, (Spectral.fullWeightActionSum_ne_top_iff b L E hE.1).1 hE.2.ne⟩

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The zero extension of the classical per-label remainder `r_m^cl(E) = ∫_{G_m} (W - a_m) dσ_E` (S4-013 `classicalLabelRemainder`) off the
admissible set: `r_m^cl(E)` for `E ∈ admissibleActionSet c L`, `0` otherwise (phases `θ` fixed). -/
def classicalLabelRemainderExt {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) (m : ℤ)
    (E : ℤ → ℝ) : ℝ := by
  classical
  exact if h : E ∈ Spectral.admissibleActionSet c L then classicalLabelRemainder Φ (actionsOfAdmissible b L hL E h) θ m else 0

/-- The zero extension of the classical total `R_cl(E) = ∑_m r_m^cl(E)`. -/
def classicalRemainderExt {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) (E : ℤ → ℝ) : ℝ :=
  ∑' m : ℤ, classicalLabelRemainderExt Φ b L hL θ m E

/-- The zero extension of the `l1` quantum-classical discrepancy `∑_m |r_m^ε(E) - r_m^cl(E)|` (`r_m^ε` the accepted S4-017 zero-extended
quantum label remainder `quantumLabelRemainderExtended`). -/
def labelDiscrepancyExt {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (E : ℤ → ℝ) : ℝ :=
  ∑' m : ℤ, |Spectral.quantumLabelRemainderExtended b L ε hL hε m E - classicalLabelRemainderExt Φ b L hL θ m E|

variable {Φ}

theorem classicalLabelRemainderExt_of_mem {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ)
    (m : ℤ) {E : ℤ → ℝ} (h : E ∈ Spectral.admissibleActionSet c L) :
    classicalLabelRemainderExt Φ b L hL θ m E = classicalLabelRemainder Φ (actionsOfAdmissible b L hL E h) θ m := by
  simp only [classicalLabelRemainderExt, dite_eq_left h]

theorem classicalLabelRemainderExt_of_not_mem {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ)
    (m : ℤ) {E : ℤ → ℝ} (h : E ∉ Spectral.admissibleActionSet c L) :
    classicalLabelRemainderExt Φ b L hL θ m E = 0 := by
  simp only [classicalLabelRemainderExt, dite_eq_right h]

/-- On the admissible set the accepted S4-017 zero extension `r_m^ε` is the S4-013 object `quantumLabelRemainder`. -/
theorem quantumLabelRemainderExtended_of_mem {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) {ε : ℝ}
    (hε : 0 < ε) (m : ℤ) {E : ℤ → ℝ} (h : E ∈ Spectral.admissibleActionSet c L) :
    Spectral.quantumLabelRemainderExtended b L ε hL hε m E = quantumLabelRemainder (actionsOfAdmissible b L hL E h) m ε := by
  simp only [quantumLabelRemainder, dite_eq_left hε, actionsOfAdmissible]

/-- On the admissible set the zero-extended `l1` discrepancy is the S4-015 quantity `∑_m |r_m^ε - r_m^cl|`. -/
theorem labelDiscrepancyExt_of_mem {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) {ε : ℝ}
    (hε : 0 < ε) {E : ℤ → ℝ} (h : E ∈ Spectral.admissibleActionSet c L) :
    labelDiscrepancyExt Φ b L hL θ ε hε E =
      ∑' m : ℤ, |quantumLabelRemainder (actionsOfAdmissible b L hL E h) m ε -
        classicalLabelRemainder Φ (actionsOfAdmissible b L hL E h) θ m| := by
  unfold labelDiscrepancyExt
  refine tsum_congr (fun m => ?_)
  rw [quantumLabelRemainderExtended_of_mem b L hL hε m h, classicalLabelRemainderExt_of_mem b L hL θ m h]

/-- `r^cl` is `0` for every label off the admissible set, so the total and discrepancy sums are `0 = 0` there. -/
theorem labelDiscrepancyExt_of_not_mem {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) {ε : ℝ}
    (hε : 0 < ε) {E : ℤ → ℝ} (h : E ∉ Spectral.admissibleActionSet c L) :
    labelDiscrepancyExt Φ b L hL θ ε hε E = 0 := by
  unfold labelDiscrepancyExt
  simp [Spectral.quantumLabelRemainderExtended_eq_zero b L ε hL hε _ E h, classicalLabelRemainderExt_of_not_mem b L hL θ _ h]

end Definitions

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- (CONDITIONAL, S4-013) For EVERY `E` (admissible or not) the zero-extended quantum label remainders along `eps_n = 1/(n+1)` converge to the
zero-extended classical label remainder. -/
theorem classicalLabelRemainderExt_tendsto (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) (m : ℤ) (E : ℤ → ℝ) :
    Tendsto (fun n : ℕ => Spectral.quantumLabelRemainderExtended b L (1 / ((n : ℝ) + 1)) hL (eps_pos n) m E) atTop
      (𝓝 (classicalLabelRemainderExt Φ b L hL θ m E)) := by
  by_cases h : E ∈ Spectral.admissibleActionSet c L
  · rw [classicalLabelRemainderExt_of_mem b L hL θ m h]
    refine ((LLFPS4013_conditional Φ (actionsOfAdmissible b L hL E h) hB θ m).comp tendsto_eps_nhdsGT).congr (fun n => ?_)
    exact (quantumLabelRemainderExtended_of_mem b L hL (eps_pos n) m h).symm
  · rw [classicalLabelRemainderExt_of_not_mem b L hL θ m h]
    refine tendsto_const_nhds.congr (fun n => ?_)
    exact (Spectral.quantumLabelRemainderExtended_eq_zero b L _ hL (eps_pos n) m E h).symm

/-- (CONDITIONAL, S4-014) Absolute summability of the zero-extended classical label remainders, at EVERY `E`. -/
theorem classicalLabelRemainderExt_summable_abs (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) (E : ℤ → ℝ) :
    Summable (fun m : ℤ => |classicalLabelRemainderExt Φ b L hL θ m E|) := by
  by_cases h : E ∈ Spectral.admissibleActionSet c L
  · obtain ⟨C, hC, κ, hκ, hh⟩ := LLFPS4014_conditional_carrier Φ (actionsOfAdmissible b L hL E h) hB θ
    simp only [classicalLabelRemainderExt_of_mem b L hL θ _ h]
    exact hh.2.1
  · simp [classicalLabelRemainderExt_of_not_mem b L hL θ _ h]

/-- (CONDITIONAL, S4-015) Summability of the `l1` discrepancy terms, at EVERY `E` and `eps > 0`. -/
theorem labelDiscrepancyExt_summable (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) {ε : ℝ} (hε : 0 < ε) (E : ℤ → ℝ) :
    Summable (fun m : ℤ =>
      |Spectral.quantumLabelRemainderExtended b L ε hL hε m E - classicalLabelRemainderExt Φ b L hL θ m E|) := by
  by_cases h : E ∈ Spectral.admissibleActionSet c L
  · obtain ⟨C, hC, κ, hκ, hh⟩ := LLFPS4015_conditional_carrier Φ (actionsOfAdmissible b L hL E h) hB θ
    simp only [quantumLabelRemainderExtended_of_mem b L hL hε _ h, classicalLabelRemainderExt_of_mem b L hL θ _ h]
    exact (hh.1 ε hε).2
  · simp [Spectral.quantumLabelRemainderExtended_eq_zero b L ε hL hε _ E h, classicalLabelRemainderExt_of_not_mem b L hL θ _ h]

/-- Measurability of the zero-extended classical per-label remainder. -/
theorem classicalLabelRemainderExt_measurable (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) (m : ℤ) :
    Measurable (classicalLabelRemainderExt Φ b L hL θ m) :=
  measurable_of_pointwise_tendsto_nat
    (f := fun n => Spectral.quantumLabelRemainderExtended b L (1 / ((n : ℝ) + 1)) hL (eps_pos n) m)
    (fun n => Spectral.quantumLabelRemainderExtended_measurable b L _ hL (eps_pos n) m)
    (classicalLabelRemainderExt_tendsto Φ hB b L hL θ m)

/-- Measurability of the zero-extended classical total `R_cl`. -/
theorem classicalRemainderExt_measurable (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) :
    Measurable (classicalRemainderExt Φ b L hL θ) :=
  measurable_tsum_int_of_summable (classicalLabelRemainderExt_measurable Φ hB b L hL θ)
    (fun E => (classicalLabelRemainderExt_summable_abs Φ hB b L hL θ E).of_abs)

/-- Measurability of the zero-extended absolute classical total `∑_m |r_m^cl|`. -/
theorem classicalAbsRemainderExt_measurable (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) :
    Measurable (fun E : ℤ → ℝ => ∑' m : ℤ, |classicalLabelRemainderExt Φ b L hL θ m E|) :=
  measurable_tsum_int_of_summable (fun m => (classicalLabelRemainderExt_measurable Φ hB b L hL θ m).abs)
    (classicalLabelRemainderExt_summable_abs Φ hB b L hL θ)

/-- Measurability of the zero-extended `l1` quantum-classical discrepancy at each `eps > 0`. -/
theorem labelDiscrepancyExt_measurable (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Measurable (labelDiscrepancyExt Φ b L hL θ ε hε) :=
  measurable_tsum_int_of_summable
    (fun m => ((Spectral.quantumLabelRemainderExtended_measurable b L ε hL hε m).sub
      (classicalLabelRemainderExt_measurable Φ hB b L hL θ m)).abs)
    (labelDiscrepancyExt_summable Φ hB b L hL θ hε)

/-- **`LLFP-S4-024` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (BK5 `sobolev`, BK6 `action`, only through S4-013/S4-014/S4-015; no new
field).  Fix `L > 0`, coefficient bounds `b` for `c` (`W = weight c`) and phases `θ`.  With `ℤ → ℝ` carrying the product sigma-algebra and the
zero extension off `Spectral.admissibleActionSet c L` (the source admissible set `S_W(E) < ∞`):
* (a) for every `m`, `E ↦ r_m^cl(E)` is measurable;
* (b) `E ↦ R_cl(E) = ∑_m r_m^cl(E)` is measurable (the series is absolutely summable at every `E`: (e));
* (c) for every `ε > 0`, `E ↦ ∑_m |r_m^ε(E) - r_m^cl(E)|` is measurable (summable at every `E`: (f)), hence also along `ε_n = 1/(n+1)`;
* (d) `E ↦ ∑_m |r_m^cl(E)|` is measurable;
* (e), (f) the supporting summabilities (so no `tsum` above is junk). -/
theorem LLFPS4024_conditional (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) :
    (∀ m : ℤ, Measurable (classicalLabelRemainderExt Φ b L hL θ m)) ∧
    Measurable (classicalRemainderExt Φ b L hL θ) ∧
    (∀ (ε : ℝ) (hε : 0 < ε), Measurable (labelDiscrepancyExt Φ b L hL θ ε hε)) ∧
    Measurable (fun E : ℤ → ℝ => ∑' m : ℤ, |classicalLabelRemainderExt Φ b L hL θ m E|) ∧
    (∀ E : ℤ → ℝ, Summable (fun m : ℤ => |classicalLabelRemainderExt Φ b L hL θ m E|)) ∧
    (∀ (ε : ℝ) (hε : 0 < ε) (E : ℤ → ℝ), Summable (fun m : ℤ =>
      |Spectral.quantumLabelRemainderExtended b L ε hL hε m E - classicalLabelRemainderExt Φ b L hL θ m E|)) :=
  ⟨classicalLabelRemainderExt_measurable Φ hB b L hL θ, classicalRemainderExt_measurable Φ hB b L hL θ,
    fun _ hε => labelDiscrepancyExt_measurable Φ hB b L hL θ hε, classicalAbsRemainderExt_measurable Φ hB b L hL θ,
    classicalLabelRemainderExt_summable_abs Φ hB b L hL θ, fun _ hε => labelDiscrepancyExt_summable Φ hB b L hL θ hε⟩

/-- The `l1` discrepancy is measurable along `eps_n = 1/(n+1)` (the sequence of the record's proof skeleton). -/
theorem LLFPS4024_conditional_eps_seq (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) (n : ℕ) :
    Measurable (labelDiscrepancyExt Φ b L hL θ (1 / ((n : ℝ) + 1)) (eps_pos n)) :=
  labelDiscrepancyExt_measurable Φ hB b L hL θ (eps_pos n)

end Headline

end S4024

end LiebLiniger.FixedPeriod.Conditional
