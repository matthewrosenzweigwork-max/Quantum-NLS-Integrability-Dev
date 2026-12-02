/-
CONDITIONAL `LLFP-S4-013` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Fixed-label convergence tested with the unchanged weight".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.665-669 (`sp:eq:fixedlabelremainder`),
with `r_m^eps` (l.112 `sp:eq:rmq`) and `r_m^cl` (l.113):

  `r_m^eps(E) = eps * sum_{a : p_a = xi_m} (W(k_a) - a_m)  ->  r_m^cl(E) = int_{G_m} (W(r) - a_m) sigma_E(dr)`
  for every admissible `E` and every fixed `m` (`eps ↓ 0`, `L` and `E` fixed), `W` the unchanged full weight, `a_m = W(xi_m)`.

Carrier: `D : Actions` (S3 carrier; `D.c`, `D.bounds`, `D.L`, `D.E`, `D.admissible` = source admissibility).  The finite quantity is the
accepted `Spectral.quantumLabelRemainderExtended D.bounds D.L eps _ _ m D.E` (S4-017 / `RemainderBounds`, defined through the
accepted `configurationLabelRemainder` and the canonical `auxiliaryRoots`); `D.E` is admissible, so it equals
`eps * sum_{a ∈ labeledIndexSet D eps m} (W(D.roots eps _ a) - W(xi_m))` (`quantumLabelRemainderExtended_eq_rootSum`, contract-free);
the limit is `classicalLabelRemainder = int (W - a_m) d(sigma_E|_{G_m})` (S3-029/030/031 objects `sigma_E = reflectedGapMeasure D.L u_E`,
`G_m = reflectedGap D.L u_E m`).

Proof (record skeleton): `W - a_m` is continuous (`fullWeight_contDiff`), so the continuous-test form of S3-031
(`LLFPS3031_conditional_continuous_sum`, no cutoff needed; the unbounded `W` is tested only through the labelwise common compact
interval `K_m` of S3-030 that is built into S3-031's extension) gives the complex limit; real-valuedness transfers via `ofReal`.
Contract fields used: none of its own; `LLFPExtBirkhoffContract` (BK5 `sobolev`, BK6 `action`) is consumed only through S3-031.
No `M > 0` hypothesis (S3-031 covers `M = 0`).  See `S4013.NOTES.md`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3031Conditional
import LiebLiniger.FixedPeriod.Spectral.RemainderBounds
import LiebLiniger.FixedPeriod.Spectral.FullWeight

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal BoundedContinuousFunction

section Finite

/-- The source admissible action set contains the action carrier's `E` (source admissibility `S_W(E) < ∞`). -/
theorem actions_mem_admissibleActionSet (D : Actions) :
    D.E ∈ Spectral.admissibleActionSet D.c D.L := by
  refine ⟨D.nonnegative, ?_⟩
  exact lt_top_iff_ne_top.mpr ((Spectral.fullWeightActionSum_ne_top_iff D.bounds D.L D.E D.nonnegative).mpr D.admissible)

/-- The finite label quantity `r_m^eps(E)` (source `sp:eq:rmq`) of the accepted S4-017 definition, as a function of `eps : ℝ`
(junk value `0` for `eps ≤ 0`, where no roots exist). -/
def quantumLabelRemainder (D : Actions) (m : ℤ) (ε : ℝ) : ℝ :=
  if h : 0 < ε then Spectral.quantumLabelRemainderExtended D.bounds D.L ε D.period_pos h m D.E else 0

/-- **The finite quantity is the source's root sum**: `r_m^eps(E) = eps * sum_{a : p_a = xi_m} (W(k_a) - a_m)`, `a_m = W(xi_m)`
(carrier `labeledIndexSet D eps m`, roots `D.roots`; contract-free). -/
theorem quantumLabelRemainderExtended_eq_rootSum (D : Actions) (m : ℤ) {ε : ℝ} (hε : 0 < ε) :
    Spectral.quantumLabelRemainderExtended D.bounds D.L ε D.period_pos hε m D.E =
      ε * ∑ a ∈ labeledIndexSet D ε m,
        (NlsGge.Weights.weight D.c (D.roots ε hε a) - NlsGge.Weights.weight D.c (D.frequency m)) := by
  unfold Spectral.quantumLabelRemainderExtended Spectral.admissibleOccupationConfiguration
  rw [dite_eq_left (actions_mem_admissibleActionSet D)]
  unfold Spectral.configurationLabelRemainder
  congr 1
  unfold labeledIndexSet
  have key : ∀ a : Fin (D.count ε), (Spectral.configurationMode (D.configuration ε) a = m ↔
      D.labels ε a = D.frequency m) := fun a =>
    (Spectral.configurationLabels_eq_frequency_iff D.L D.period_pos (D.configuration ε) a m).symm
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : Spectral.configurationMode (D.configuration ε) a = m
  · exact (if_pos h).trans (if_pos ((key a).1 h)).symm
  · exact (if_neg h).trans (if_neg (fun h' => h ((key a).2 h'))).symm

theorem quantumLabelRemainder_eq_rootSum (D : Actions) (m : ℤ) {ε : ℝ} (hε : 0 < ε) :
    quantumLabelRemainder D m ε =
      ε * ∑ a ∈ labeledIndexSet D ε m,
        (NlsGge.Weights.weight D.c (D.roots ε hε a) - NlsGge.Weights.weight D.c (D.frequency m)) := by
  rw [quantumLabelRemainder, dite_eq_left hε]
  exact quantumLabelRemainderExtended_eq_rootSum D m hε

end Finite

section Limit

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The classical label remainder `r_m^cl(E) = int_{G_m} (W(r) - a_m) sigma_E(dr)` (source l.113), `W = weight D.c`, `a_m = W(xi_m)`,
`sigma_E = reflectedGapMeasure D.L u_E` with `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m` (phases `theta`), `G_m = reflectedGap D.L u_E m`. -/
def classicalLabelRemainder (D : Actions) (θ : ℤ → ℝ) (m : ℤ) : ℝ :=
  ∫ r, (NlsGge.Weights.weight D.c r - NlsGge.Weights.weight D.c (D.frequency m))
    ∂((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
      (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m))

theorem weight_sub_continuous (D : Actions) (m : ℤ) :
    Continuous (fun r : ℝ => NlsGge.Weights.weight D.c r - NlsGge.Weights.weight D.c (D.frequency m)) :=
  ((Spectral.fullWeight_contDiff D.bounds).continuous).sub continuous_const

/-- **`LLFP-S4-013` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (BK5 `sobolev`, BK6 `action`, only through S3-031 -> S3-030 ->
S3-029 -> S3-028 -> S3-025 ... and S2-009; no new field).  For every nonnegative admissible action carrier `D : Actions`
(`W = weight D.c` the unchanged full weight, `L = D.L > 0`, `E = D.E`, `S_W(E) < ∞`), every phases `theta` and every fixed label `m`:
`r_m^eps(E) = eps * sum_{a : p_a = xi_m} (W(k_a) - a_m)  ->  r_m^cl(E) = int_{G_m} (W(r) - a_m) d sigma_E(r)` as `eps ↓ 0`.
(`quantumLabelRemainder` is the accepted `quantumLabelRemainderExtended` with junk value `0` for `eps ≤ 0`.) -/
theorem LLFPS4013_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (m : ℤ) :
    Tendsto (fun ε : ℝ => quantumLabelRemainder D m ε) (𝓝[>] (0 : ℝ))
      (𝓝 (classicalLabelRemainder Φ D θ m)) := by
  set f : ℝ → ℝ := fun r => NlsGge.Weights.weight D.c r - NlsGge.Weights.weight D.c (D.frequency m) with hf
  have hfc : Continuous f := weight_sub_continuous D m
  have hcc : Continuous (fun r : ℝ => (f r : ℂ)) := Complex.continuous_ofReal.comp hfc
  have h := LLFPS3031_conditional_continuous_sum Φ D hB θ m (fun r => (f r : ℂ)) hcc
  -- the limit is the `ofReal` of the real integral
  have hlim : ∫ x, (f x : ℂ) ∂((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
        (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m)) = ((classicalLabelRemainder Φ D θ m : ℝ) : ℂ) := by
    rw [classicalLabelRemainder]
    exact integral_ofReal
  rw [hlim] at h
  have hfun : (fun e : ℝ => if hh : 0 < e then
        (e : ℂ) * ∑ a ∈ labeledIndexSet D e m, ((f (D.roots e hh a) : ℝ) : ℂ) else 0) =
      fun e : ℝ => ((quantumLabelRemainder D m e : ℝ) : ℂ) := by
    funext e
    by_cases he : 0 < e
    · simp only [he, dite_true]
      rw [quantumLabelRemainder_eq_rootSum D m he]
      simp only [hf, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sub]
    · simp only [he, dite_false, quantumLabelRemainder, Complex.ofReal_zero]
  rw [hfun] at h
  exact (Complex.isometry_ofReal.isEmbedding.tendsto_nhds_iff).mpr h

/-- **`LLFP-S4-013`, literal root-sum form** (CONDITIONAL on `LLFP-EXT-BIRKHOFF`):
`eps * sum_{a ∈ {a : p_a = xi_m}} (W(k_a) - W(xi_m)) -> int_{G_m} (W(r) - W(xi_m)) d sigma_E(r)` as `eps ↓ 0`
(roots `k_a = D.roots eps _ a`; junk `0` for `eps ≤ 0`). -/
theorem LLFPS4013_conditional_rootSum (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (m : ℤ) :
    Tendsto (fun e : ℝ => if h : 0 < e then
        e * ∑ a ∈ labeledIndexSet D e m,
          (NlsGge.Weights.weight D.c (D.roots e h a) - NlsGge.Weights.weight D.c (D.frequency m)) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (classicalLabelRemainder Φ D θ m)) := by
  refine (LLFPS4013_conditional Φ D hB θ m).congr' ?_
  filter_upwards with e
  by_cases he : 0 < e
  · simp only [he, dite_true]
    exact quantumLabelRemainder_eq_rootSum D m he
  · simp only [he, dite_false, quantumLabelRemainder]

/-- The classical label remainder in the measure form of the record: `int_{G_m} (W - a_m) d sigma_E`
(`sigma_E|_{G_m} = reflectedGapMeasure ... |>.restrict (reflectedGap ...)`), definitionally `classicalLabelRemainder`. -/
theorem classicalLabelRemainder_def (D : Actions) (θ : ℤ → ℝ) (m : ℤ) :
    classicalLabelRemainder Φ D θ m =
      ∫ r in reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m,
        (NlsGge.Weights.weight D.c r - NlsGge.Weights.weight D.c (D.frequency m))
          ∂(reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)) := rfl

end Limit

end LiebLiniger.FixedPeriod.Conditional
