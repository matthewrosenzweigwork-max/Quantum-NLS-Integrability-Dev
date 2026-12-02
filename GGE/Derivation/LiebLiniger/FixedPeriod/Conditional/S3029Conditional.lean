/-
CONDITIONAL `LLFP-S3-029` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Deduce weak convergence of each labeled root measure".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.576-603 (`sp:eq:labeledmeasures`, in
`sp:thm:rootlimit`):

  for every fixed label `m`,  `eps * sum_{a : p_a = xi_m} delta_{k_a}`  converges weakly as a finite measure to `sigma_E`
  restricted to `G_m`   (`eps ↓ 0`, `L` and `E` fixed; `E_m = 0` gives the zero interval and the zero measure).

Objects (the carrier `D : Actions`, `L = D.L > 0`, `E = D.E` admissible, `M = D.mass`): `p_a = D.labels eps a` the sorted free
frequencies, `k_a = D.roots eps _ a` the exact ordered Bethe roots, `xi_m = D.frequency m = 2 pi m / L`; `labeledRootMeasure D m eps`
is the finite measure `eps * sum_{a : p_a = xi_m} delta_{k_a}` on `R` (junk value `0` for `eps <= 0`, where no roots exist);
`sigma_E = reflectedGapMeasure D.L u_E` with `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`; `G_m = reflectedGap D.L u_E m`.

Proof (record skeleton): for every bounded continuous complex `F` and `eps` in the realized tail,
`eps * sum_{a : p_a = xi_m} F(k_a) = M_eps * int_{J_m^eps} F(q_eps)` (S3-027, accepted `fixed_label_quantile_integral_of_count_pos`);
`int_{J_m^eps} F(q_eps) -> int_{J_m} F(q)` (S3-028, conditional) and `M_eps -> M` (`quantumMass_tendsto`); the label-restricted
pushforward of S2-009 (`q_* Leb|_{J_m} = M^{-1} sigma_E|_{G_m}`) identifies `M int_{J_m} F(q) = int F d(sigma_E|_{G_m})`.  `E_m = 0`: the
same chain (`J_m = ∅`, `sigma_E(G_m) = E_m = 0`, so the limit is the zero measure).  `M > 0` throughout the headline (source: "assume
`M > 0` for normalized-quantile assertions"); `LLFPS3029_conditional_allMass` also covers `M = 0` (then `sigma_E = 0`, no particles).

Contract fields used: BK5 `sobolev` and BK6 `action` of `LLFPExtBirkhoffContract`, only through S3-028 (-> S3-025 -> ... ) and
S2-009 (gap masses `sigma_E(G_m) = E_m` = BK6, density second moment = BK5).  No new field.  See `S3029.NOTES.md`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3028Conditional
import LiebLiniger.FixedPeriod.Conditional.S3016Liminf
import LiebLiniger.FixedPeriod.PhysicalMovingLabelIntegral

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal BoundedContinuousFunction

section Objects

/-- The index set `{a : p_a = xi_m}` of the particles of label `m` at scale `eps`. -/
def labeledIndexSet (D : Actions) (ε : ℝ) (m : ℤ) : Finset (Fin (D.count ε)) :=
  Finset.univ.filter (fun a : Fin (D.count ε) => D.labels ε a = D.frequency m)

/-- The finite measure `eps * sum_{a : p_a = xi_m} delta_{k_a}` on `R` of the label `m` (source `sp:eq:labeledmeasures`, left
side), `k_a = D.roots eps _ a` the exact ordered Bethe roots; junk value `0` for `eps <= 0`, where the root family does not exist. -/
def labeledRootMeasure (D : Actions) (m : ℤ) (ε : ℝ) : Measure ℝ :=
  if h : 0 < ε then ∑ a ∈ labeledIndexSet D ε m, ENNReal.ofReal ε • Measure.dirac (D.roots ε h a) else 0

theorem labeledRootMeasure_of_pos (D : Actions) (m : ℤ) {ε : ℝ} (hε : 0 < ε) :
    labeledRootMeasure D m ε = ∑ a ∈ labeledIndexSet D ε m, ENNReal.ofReal ε • Measure.dirac (D.roots ε hε a) := by
  simp only [labeledRootMeasure, hε, dite_true]

theorem labeledRootMeasure_of_nonpos (D : Actions) (m : ℤ) {ε : ℝ} (hε : ¬ 0 < ε) : labeledRootMeasure D m ε = 0 := by
  simp only [labeledRootMeasure, hε, dite_false]

/-- Total mass: `eps * #{a : p_a = xi_m}`. -/
theorem labeledRootMeasure_univ (D : Actions) (m : ℤ) {ε : ℝ} (hε : 0 < ε) :
    labeledRootMeasure D m ε Set.univ = ENNReal.ofReal ε * ((labeledIndexSet D ε m).card : ℝ≥0∞) := by
  simp [labeledRootMeasure_of_pos D m hε, Finset.sum_apply, mul_comm]

instance labeledRootMeasure_isFinite (D : Actions) (m : ℤ) (ε : ℝ) : IsFiniteMeasure (labeledRootMeasure D m ε) := by
  by_cases hε : 0 < ε
  · refine ⟨?_⟩
    rw [labeledRootMeasure_univ D m hε]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _)
  · rw [labeledRootMeasure_of_nonpos D m hε]
    infer_instance

/-- The labeled measures as elements of mathlib's space of finite measures on `R`, whose topology is the topology of weak
convergence (`FiniteMeasure.tendsto_iff_forall_integral_tendsto`). -/
def labeledRootFiniteMeasure (D : Actions) (m : ℤ) (ε : ℝ) : FiniteMeasure ℝ :=
  ⟨labeledRootMeasure D m ε, labeledRootMeasure_isFinite D m ε⟩

@[simp] theorem coe_labeledRootFiniteMeasure (D : Actions) (m : ℤ) (ε : ℝ) :
    ((labeledRootFiniteMeasure D m ε : FiniteMeasure ℝ) : Measure ℝ) = labeledRootMeasure D m ε := rfl

/-- `int F d(labeled measure_eps) = eps * sum_{a : p_a = xi_m} F(k_a)` for bounded continuous `F` (any Banach codomain). -/
theorem integral_labeledRootMeasure (D : Actions) (m : ℤ) {ε : ℝ} (hε : 0 < ε)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (F : ℝ →ᵇ G) :
    ∫ x, F x ∂(labeledRootMeasure D m ε) = ε • ∑ a ∈ labeledIndexSet D ε m, F (D.roots ε hε a) := by
  rw [labeledRootMeasure_of_pos D m hε,
    integral_finsetSum_measure (fun a _ => (F.integrable _).smul_measure ENNReal.ofReal_ne_top
      |> fun h => by exact h)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hε.le]

/-- `M = 0`: no particles, so every labeled root measure is the zero measure. -/
theorem labeledRootMeasure_eq_zero_of_mass_zero (D : Actions) (hM : D.mass = 0) (m : ℤ) (ε : ℝ) :
    labeledRootMeasure D m ε = 0 := by
  by_cases hε : 0 < ε
  · have hc : D.count ε = 0 := D.vacuum_count_zero hM ε
    rw [labeledRootMeasure_of_pos D m hε]
    have : IsEmpty (Fin (D.count ε)) := by rw [hc]; infer_instance
    have hempty : labeledIndexSet D ε m = ∅ := by
      ext a
      exact (IsEmpty.false a).elim
    simp [hempty]
  · exact labeledRootMeasure_of_nonpos D m hε

end Objects

section FiniteIdentity

/-- The finite-`eps` identity (S3-027, accepted) in measure form: for `eps` in the realized tail,
`int F d(labeled measure_eps) = M_eps • int_{J_m^eps} F(q_eps)` (`q_eps = D.rootQuantile`, the step function of the roots). -/
theorem integral_labeledRootMeasure_eq_block (D : Actions) (hM : 0 < D.mass) (e : D.GoodEpsilon) (m : ℤ)
    (F : ℝ →ᵇ ℂ) :
    ∫ x, F x ∂(labeledRootMeasure D m e.1) =
      D.quantumMass e.1 •
        ∫ t in Ioo (D.leftQuantumEndpoint e.1 m) (D.rightQuantumEndpoint e.1 m), F (D.rootQuantile hM e t) := by
  have hε := e.2.1
  have hN := D.goodEpsilon_count_pos hM e
  rw [integral_labeledRootMeasure D m hε F]
  exact (D.fixed_label_quantile_integral_of_count_pos e.1 hε hN m (fun x => F x)).2

end FiniteIdentity

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- Gap masses of the (reflected) gaps of `u_E`: `sigma_E(G_m) = E_m` (BK6 `action` only; S2-009). -/
theorem LLFPS3029_gap_measure (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (m : ℤ) :
    ((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
      (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m)) Set.univ = ENNReal.ofReal (D.E m) := by
  rw [Measure.restrict_apply_univ]
  exact LLFPCond_aux_S2009_gap_mass D.L Φ hB.action D.E θ D.nonnegative D.mass_summable m

theorem LLFPS3029_gap_isFinite (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (m : ℤ) :
    IsFiniteMeasure ((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
      (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m)) :=
  ⟨by rw [LLFPS3029_gap_measure Φ D hB θ m]; exact ENNReal.ofReal_lt_top⟩

/-- The limit `sigma_E|_{G_m}` as an element of `FiniteMeasure R` (finite by the gap mass `sigma_E(G_m) = E_m`, BK6). -/
def gapFiniteMeasure (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (m : ℤ) : FiniteMeasure ℝ :=
  ⟨_, LLFPS3029_gap_isFinite Φ D hB θ m⟩

/-- `M > 0`: the label-restricted pushforward of S2-009 gives `M int_{J_m} F(q) = int F d(sigma_E|_{G_m})` for every complex `F`
continuous (in particular bounded continuous), every label `m` (including `E_m = 0`, where both sides vanish). -/
theorem LLFPS3029_block_integral_eq (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass)
    (m : ℤ) (F : ℝ →ᵇ ℂ) :
    D.mass • ∫ t in D.labelBlock m, F (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) t) =
      ∫ x, F x ∂((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
        (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m)) := by
  have hS := LLFPS2009_conditional_of_admissible D.L Φ hB D.bounds D.E D.nonnegative D.admissible θ hM
  obtain ⟨-, hmeasQ, -, -, -, hlab, -⟩ := hS
  have hm := hlab m
  rw [← LLFPS3016_labelBlock_eq D m] at hm
  have h1 : ∫ x, F x ∂(Measure.map (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k))
      (volume.restrict (D.labelBlock m))) =
      ∫ t in D.labelBlock m, F (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) t) :=
    integral_map hmeasQ.aemeasurable F.continuous.aestronglyMeasurable
  have hinv : (ENNReal.ofReal (∑' k : ℤ, D.E k)⁻¹).toReal = D.mass⁻¹ :=
    ENNReal.toReal_ofReal (inv_nonneg.mpr hM.le)
  rw [← h1, hm, integral_smul_measure, hinv, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]

/-- **`LLFP-S3-029`, test-function form, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (BK5, BK6 through S3-028 / S2-009), `M > 0`.
For every label `m` and every bounded continuous complex `F`,
`eps * sum_{a : p_a = xi_m} F(k_a) = int F d(labeled measure_eps) -> int F d(sigma_E|_{G_m})` as `eps ↓ 0`. -/
theorem LLFPS3029_integral_tendsto (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass)
    (m : ℤ) (F : ℝ →ᵇ ℂ) :
    Tendsto (fun e : ℝ => ∫ x, F x ∂(labeledRootMeasure D m e)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, F x ∂((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
        (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m)))) := by
  rw [← LLFPS3029_block_integral_eq Φ D hB θ hM m F]
  have h := D.quantumMass_tendsto.smul (LLFPS3028_conditional Φ D hB θ hM m F)
  refine h.congr' ?_
  filter_upwards [D.eventually_goodEpsilon hM] with e he
  rw [integral_labeledRootMeasure_eq_block D hM ⟨e, he⟩ m F, rootQuantileAt_of_good D hM ⟨e, he⟩]

/-- **`LLFP-S3-029` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (fields really used: BK5 `sobolev`, BK6 `action`, through
S3-028 / S3-025 and S2-009; no new field).  For every nonnegative admissible `E` (the carrier `D : Actions`, `L = D.L > 0`,
`E = D.E`) with `M = D.mass > 0`, every choice of phases `theta`, and every label `m` (including `E_m = 0`): the finite measures
`eps * sum_{a : p_a = xi_m} delta_{k_a}` on `R` converge weakly (in the topology of `FiniteMeasure R`) as `eps ↓ 0` to the finite
measure `sigma_E|_{G_m}`, where `sigma_E = reflectedGapMeasure D.L u_E`, `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, and `G_m` is the
`m`-th reflected gap. -/
theorem LLFPS3029_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass) (m : ℤ) :
    ∃ ν : FiniteMeasure ℝ,
      (ν : Measure ℝ) = (reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
        (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m) ∧
      Tendsto (labeledRootFiniteMeasure D m) (𝓝[>] (0 : ℝ)) (𝓝 ν) := by
  refine ⟨gapFiniteMeasure Φ D hB θ m, rfl, ?_⟩
  rw [FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro F
  exact LLFPS3029_integral_tendsto Φ D hB θ hM m F

/-- The weak-convergence headline with the limit written as an explicit element of `FiniteMeasure R`. -/
theorem LLFPS3029_conditional_tendsto (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass) (m : ℤ) :
    Tendsto (labeledRootFiniteMeasure D m) (𝓝[>] (0 : ℝ)) (𝓝 (gapFiniteMeasure Φ D hB θ m)) := by
  obtain ⟨ν, hν, hT⟩ := LLFPS3029_conditional Φ D hB θ hM m
  have : ν = gapFiniteMeasure Φ D hB θ m := FiniteMeasure.toMeasure_injective hν
  rwa [this] at hT

/-- Discrete complex form (the statement of the record, tested against bounded continuous complex `F`): for every `m` and
bounded continuous complex `F`, `eps * sum_{a : p_a = xi_m} F(k_a) -> int F d(sigma_E|_{G_m})` (for `eps <= 0`, where no roots exist,
the function is the junk value `0`, irrelevant for the limit). -/
theorem LLFPS3029_conditional_sum (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass) (m : ℤ)
    (F : ℝ →ᵇ ℂ) :
    Tendsto (fun e : ℝ =>
        if h : 0 < e then (e : ℂ) * ∑ a ∈ labeledIndexSet D e m, F (D.roots e h a) else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, F x ∂((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
        (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m)))) := by
  refine (LLFPS3029_integral_tendsto Φ D hB θ hM m F).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0 < e := he
  rw [integral_labeledRootMeasure D m he' F, Complex.real_smul]
  simp only [he', dite_true]

/-- `E_m = 0` (with `M > 0`): the limiting measure `sigma_E|_{G_m}` is the zero measure (and the interval `J_m = D.labelBlock m` is
empty), so the labeled measures converge weakly to `0`. -/
theorem LLFPS3029_zero_label (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass) (m : ℤ)
    (hm : D.E m = 0) :
    (reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
        (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m) = 0 ∧
      D.labelBlock m = ∅ ∧
      Tendsto (labeledRootFiniteMeasure D m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : (reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
      (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m) = 0 := by
    refine Measure.measure_univ_eq_zero.mp ?_
    rw [LLFPS3029_gap_measure Φ D hB θ m, hm]
    simp
  refine ⟨h0, ?_, ?_⟩
  · unfold Actions.labelBlock
    have hlen := D.labelBlock_length m
    rw [hm, zero_div, sub_eq_zero] at hlen
    rw [hlen]
    exact Ioo_self _
  · obtain ⟨ν, hν, hT⟩ := LLFPS3029_conditional Φ D hB θ hM m
    rw [h0] at hν
    have : ν = 0 := FiniteMeasure.toMeasure_injective hν
    rwa [this] at hT

/-! ### All masses: `M = 0` included -/

/-- `M = 0`: `sigma_E = 0` (F0-012 total mass `sigma_E(R) = sum_m sigma_E(G_m)` and the gap masses of S2-009, BK6 `action`). -/
theorem LLFPS3029_sigma_zero (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : D.mass = 0) :
    reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) = 0 := by
  obtain ⟨hzero, -, -, -⟩ := occupation_vacuum_of_mass_zero D.E D.nonnegative D.mass_summable hM
  have hgap := LLFPCond_aux_S2009_gap_mass D.L Φ hB.action D.E θ D.nonnegative D.mass_summable
  have h1 := LLFPF0012_total_mass D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)
  refine Measure.measure_univ_eq_zero.mp ?_
  rw [h1]
  simp [hgap, hzero]

/-- **`LLFP-S3-029`, all masses** (`M > 0` is the headline `LLFPS3029_conditional`; `M = 0` is the zero-mass branch, S3-033):
the same conclusion without the hypothesis `0 < M`.  For `M = 0` both sides are the zero measure. -/
theorem LLFPS3029_conditional_allMass (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (m : ℤ) :
    ∃ ν : FiniteMeasure ℝ,
      (ν : Measure ℝ) = (reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
        (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m) ∧
      Tendsto (labeledRootFiniteMeasure D m) (𝓝[>] (0 : ℝ)) (𝓝 ν) := by
  rcases (tsum_nonneg D.nonnegative : 0 ≤ D.mass).eq_or_lt with h0 | hM
  · have hσ := LLFPS3029_sigma_zero Φ D hB θ h0.symm
    refine ⟨0, ?_, ?_⟩
    · rw [hσ, Measure.restrict_zero]
      rfl
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards with e
      exact FiniteMeasure.toMeasure_injective
        (by simpa using (labeledRootMeasure_eq_zero_of_mass_zero D h0.symm m e).symm)
  · exact LLFPS3029_conditional Φ D hB θ hM m

end Headline

end LiebLiniger.FixedPeriod.Conditional
