/-
CONDITIONAL `LLFP-S5-006` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Classical remainder nonnegativity".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.735-742 (`sp:eq:classicaldensity` and the sentence
"The spectral remainder ... is also nonnegative, either from the classical convex comparison or as the limit just proved"):

  `R_cl(E) = sum_m r_m^cl(E) >= 0` for every admissible `E`; after zero extension this holds `P_W`-almost surely.

Proof (record skeleton): for every `eps > 0`, `R_eps(E) = sum_m r_m^eps(E) >= 0` (accepted S5-001 `Spectral.quantum_remainder_nonnegative`
together with the accepted S4-017 identity `quantumRemainderExtended_eq_tsum`); the conditional S4-015 gives `sum_m |r_m^eps - r_m^cl| -> 0`, so
`R_eps -> R_cl` (`|sum f - sum g| <= sum |f - g|`); the closed half-line `[0, oo)` is closed (contract-free core
`nonneg_of_tendsto_nhdsGT`).  `R_cl` is retained as the sum over labels of the gap differences `int_{G_m} (W - a_m) d sigma_E`.
Contract fields used: none of its own; `LLFPExtBirkhoffContract` (BK5, BK6) is consumed only through `LLFPS4015_conditional_carrier`
(-> S4-013/S4-014).  See `S5006.NOTES.md`.
-/
import LiebLiniger.FixedPeriod.Conditional.S4015Conditional
import LiebLiniger.FixedPeriod.Spectral.ConvexBetheComparison

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal BoundedContinuousFunction

section Core

/-- Contract-free core (closure of the nonnegative half-line): a limit along `nhdsWithin 0 (Ioi 0)` of functions that are `>= 0` for
every `eps > 0` is `>= 0`. -/
theorem nonneg_of_tendsto_nhdsGT {f : ℝ → ℝ} {x : ℝ} (hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 x))
    (hf : ∀ ε : ℝ, 0 < ε → 0 ≤ f ε) : 0 ≤ x := by
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using hf ε hε

/-- Contract-free core (`l1` convergence gives convergence of the sums): if `f i`, `g` are summable and `sum_m |f i m - g m| -> 0`, then
`sum_m f i m -> sum_m g m`. -/
theorem tendsto_tsum_of_tendsto_tsum_abs_sub {ι : Type*} {l : Filter ι} {f : ι → ℤ → ℝ} {g : ℤ → ℝ}
    (hf : ∀ i, Summable (f i)) (hg : Summable g)
    (h : Tendsto (fun i => ∑' m, |f i m - g m|) l (𝓝 0)) :
    Tendsto (fun i => ∑' m, f i m) l (𝓝 (∑' m, g m)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) h
  have h1 : ∑' m, f i m - ∑' m, g m = ∑' m, (f i m - g m) := ((hf i).tsum_sub hg).symm
  rw [h1, Real.norm_eq_abs]
  have h2 : Summable (fun m => f i m - g m) := (hf i).sub hg
  have := norm_tsum_le_tsum_norm (f := fun m => f i m - g m) h2.norm
  simpa [Real.norm_eq_abs] using this

end Core

section Definitions

/-- The action carrier `Actions` built from a point of the source admissible set `admissibleActionSet c L` (nonnegative `E` with
`S_W(E) < ∞`, the latter read in the extended nonnegative reals). -/
def actionsOfAdmissible {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ)
    (hE : E ∈ Spectral.admissibleActionSet c L) : Actions :=
  ⟨L, hL, c, b, E, hE.1, (Spectral.fullWeightActionSum_ne_top_iff b L E hE.1).1 hE.2.ne⟩

/-- The classical remainder `R_cl(E) = sum_m r_m^cl(E)`, the retained sum-of-gap-differences definition
(`r_m^cl = int_{G_m} (W(r) - a_m) sigma_E(dr)`, `classicalLabelRemainder`, S4-013).  (For admissible `E` this `tsum` is absolutely
convergent by S4-014/S4-015, so it is not junk.) -/
def classicalRemainder (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (D : Actions) (θ : ℤ → ℝ) : ℝ :=
  ∑' m : ℤ, classicalLabelRemainder Φ D θ m

/-- The zero extension of `R_cl` off the admissible set: `R_cl(E)` for `E ∈ admissibleActionSet c L`, `0` otherwise
(phases `θ` fixed). -/
def classicalRemainderExt (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ)
    (hL : 0 < L) (θ : ℤ → ℝ) (E : ℤ → ℝ) : ℝ := by
  classical
  exact if h : E ∈ Spectral.admissibleActionSet c L then classicalRemainder Φ (actionsOfAdmissible b L hL E h) θ else 0

/-- The identification of the finite total remainder `R_eps(E)` (accepted S5-001/S4-017 `quantumRemainderExtended`, the remainder
`eps * sum_a (W(k_a) - W(p_a))` of the finite Bethe configuration) with the label sum `sum_m r_m^eps(E)` of S4-013, for `eps > 0`. -/
theorem quantumRemainderExtended_eq_sum_labels (D : Actions) {ε : ℝ} (hε : 0 < ε) :
    Spectral.quantumRemainderExtended D.bounds D.L ε D.period_pos hε D.E =
      ∑' m : ℤ, quantumLabelRemainder D m ε := by
  rw [(Spectral.quantumRemainderExtended_eq_tsum D.bounds D.L ε D.period_pos hε D.E).2]
  refine tsum_congr (fun m => ?_)
  rw [quantumLabelRemainder, dite_eq_left hε]

/-- `R_eps(E) >= 0` for `eps > 0` in the label-sum form (accepted S5-001 with the identification above). -/
theorem quantumLabelRemainder_tsum_nonneg (D : Actions) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ ∑' m : ℤ, quantumLabelRemainder D m ε := by
  rw [← quantumRemainderExtended_eq_sum_labels D hε]
  exact Spectral.quantum_remainder_nonnegative D.bounds D.L ε D.period_pos hε D.E

end Definitions

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **Full-weight remainder convergence** (deterministic, CONDITIONAL on `LLFP-EXT-BIRKHOFF` via S4-015): `R_eps(E) -> R_cl(E)` as
`eps -> 0+`, with `R_eps(E) = quantumRemainderExtended` the finite Bethe remainder and `R_cl = classicalRemainder`. -/
theorem LLFPS5006_remainder_tendsto (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) :
    Tendsto (fun ε : ℝ => ∑' m : ℤ, quantumLabelRemainder D m ε) (𝓝[>] (0 : ℝ))
      (𝓝 (classicalRemainder Φ D θ)) := by
  obtain ⟨C, hC, κ, hκ, h⟩ := LLFPS4015_conditional_carrier Φ D hB θ
  obtain ⟨ha, hb, -⟩ := h
  have hq : ∀ ε : ℝ, 0 < ε → Summable (fun m : ℤ => quantumLabelRemainder D m ε) :=
    fun ε hε => (ha ε hε).1.of_abs
  have hd : ∀ ε : ℝ, 0 < ε → Summable (fun m : ℤ => quantumLabelRemainder D m ε - classicalLabelRemainder Φ D θ m) :=
    fun ε hε => (ha ε hε).2.of_abs
  have hcl : Summable (fun m : ℤ => classicalLabelRemainder Φ D θ m) := by
    have := (hq 1 one_pos).sub (hd 1 one_pos)
    simpa using this
  have hmain := tendsto_tsum_of_tendsto_tsum_abs_sub (l := 𝓝[>] (0 : ℝ))
    (f := fun ε m => if 0 < ε then quantumLabelRemainder D m ε else classicalLabelRemainder Φ D θ m)
    (g := fun m => classicalLabelRemainder Φ D θ m)
    (fun ε => by by_cases hε : 0 < ε <;> simp [hε, hq, hcl]) hcl
    (by
      refine (hb.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp [Set.mem_Ioi.1 hε])
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have : (0 : ℝ) < ε := hε
  simp [this]

/-- **`LLFP-S5-006` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (BK5 `sobolev`, BK6 `action`, only through S4-015 -> S4-013/S4-014;
no new field).  For every nonnegative admissible action carrier `D : Actions` (`W = weight D.c`, `L = D.L > 0`, `E = D.E`, `S_W(E) < ∞`) and
every phases `theta`, the classical remainder `R_cl(E) = sum_m int_{G_m} (W(r) - a_m) d sigma_E(r)` is nonnegative. -/
theorem LLFPS5006_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) :
    0 ≤ classicalRemainder Φ D θ :=
  nonneg_of_tendsto_nhdsGT (LLFPS5006_remainder_tendsto Φ D hB θ) (fun _ hε => quantumLabelRemainder_tsum_nonneg D hε)

/-- Headline for an explicit admissible `E` (rebuilt carrier, as in S4-015): for `L > 0`, coefficient bounds `b`, every nonnegative
`E` with `S_W(E) < ∞` (`Summable`) and every phases, `0 <= sum_m r_m^cl(E)`. -/
theorem LLFPS5006_conditional_admissible (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hadm : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))) (θ : ℤ → ℝ) :
    0 ≤ ∑' m : ℤ, classicalLabelRemainder Φ (⟨L, hL, c, b, E, hE, hadm⟩ : Actions) θ m :=
  LLFPS5006_conditional Φ ⟨L, hL, c, b, E, hE, hadm⟩ hB θ

/-- **Almost-sure form** (zero extension, `P_W = fullWeightActionLaw b L`): `P_W`-almost every `E` is admissible, and the zero
extension of `R_cl` is `>= 0` there (in fact for EVERY `E`, since it is `0` off the admissible set).  Stronger than the
record's a.s. statement: the nonnegativity is pointwise on the whole admissible set, and `P_W`-a.s. admissibility is the accepted
`Spectral.admissibleActionSet_ae`. -/
theorem LLFPS5006_conditional_ae (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) :
    (∀ E : ℤ → ℝ, 0 ≤ classicalRemainderExt Φ b L hL θ E) ∧
    ∀ᵐ E ∂(Spectral.fullWeightActionLaw b L),
      E ∈ Spectral.admissibleActionSet c L ∧ 0 ≤ classicalRemainderExt Φ b L hL θ E := by
  have hall : ∀ E : ℤ → ℝ, 0 ≤ classicalRemainderExt Φ b L hL θ E := by
    intro E
    unfold classicalRemainderExt
    by_cases h : E ∈ Spectral.admissibleActionSet c L
    · rw [dite_eq_left h]
      exact LLFPS5006_conditional Φ _ hB θ
    · rw [dite_eq_right h]
  refine ⟨hall, ?_⟩
  filter_upwards [Spectral.admissibleActionSet_ae b L] with E hE
  exact ⟨hE, hall E⟩

end Headline

end LiebLiniger.FixedPeriod.Conditional
