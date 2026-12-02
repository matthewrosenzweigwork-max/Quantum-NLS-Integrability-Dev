/-
`LLFP-S3-035` (CONDITIONAL node; support-only, no ledger credit), contract-free layer: the complete finite quantum root measure
`mu_eps = eps * sum_{a=1}^{N_eps} delta_{k_a^eps}` and the exact (provider-free) facts used by the conditional headline
(`S3035Conditional`):

* `quantumRootMeasure D eps`: the finite measure `eps * sum_a delta_{k_a^eps}` on `R`, with `k_a^eps = D.roots eps _ a` the accepted
  ordered Bethe roots of the occupation configuration of `D` (the same carrier as the quantiles `D.rootQuantile` of S3-007..S3-026);
  junk value `0` for `eps <= 0` (where no roots exist);
* `quantumRootMeasure_univ`: its total mass is `eps * N_eps = M_eps` (so the definition is the genuine one);
* `integral_quantumRootMeasure`: `int F d mu_eps = eps * sum_a F(k_a)` for bounded continuous `F` with values in a Banach space;
* `integral_quantumRootMeasure_eq_quantile`: `int F d mu_eps = M_eps * int_0^1 F(q_eps(t)) dt` for `eps` in the realized tail
  (`M_eps = eps N_eps`; the source identity "`eps sum_a F(k_a) = M_eps int_0^1 F(q_eps(t)) dt`");
* `tendsto_integral_comp_of_tendstoInMeasure`: convergence in measure on a finite measure space plus bounded continuity of `F` gives
  `int F o f_n -> int F o g` (subsequence-a.e. + dominated convergence);
* `quantumRootMeasure_eq_zero_of_mass_zero`: for `M = 0` every `mu_eps` is the zero measure.
No Birkhoff contract field and no NLS-UNIT input is used here.
-/
import LiebLiniger.FixedPeriod.Conditional.S3026Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal BoundedContinuousFunction

section Objects

/-- The complete finite quantum root measure `mu_eps = eps * sum_{a=1}^{N_eps} delta_{k_a^eps}` on `R` (source
`fld:eq:rootmeasure`, left side) of the occupation configuration of `D` at scale `eps > 0`; `k_a^eps = D.roots eps _ a` are the ordered
Bethe roots of the sorted labels (`N_eps = D.count eps`).  Junk value `0` for `eps <= 0`, where the root family does not exist. -/
def quantumRootMeasure (D : Actions) (ε : ℝ) : Measure ℝ :=
  if h : 0 < ε then ∑ a : Fin (D.count ε), ENNReal.ofReal ε • Measure.dirac (D.roots ε h a) else 0

theorem quantumRootMeasure_of_pos (D : Actions) {ε : ℝ} (hε : 0 < ε) :
    quantumRootMeasure D ε = ∑ a : Fin (D.count ε), ENNReal.ofReal ε • Measure.dirac (D.roots ε hε a) := by
  simp only [quantumRootMeasure, hε, dite_true]

theorem quantumRootMeasure_of_nonpos (D : Actions) {ε : ℝ} (hε : ¬ 0 < ε) : quantumRootMeasure D ε = 0 := by
  simp only [quantumRootMeasure, hε, dite_false]

/-- Total mass of the quantum root measure: `mu_eps(R) = eps * N_eps = M_eps` for `eps > 0`. -/
theorem quantumRootMeasure_univ (D : Actions) {ε : ℝ} (hε : 0 < ε) :
    quantumRootMeasure D ε Set.univ = ENNReal.ofReal ε * (D.count ε : ℝ≥0∞) := by
  simp [quantumRootMeasure_of_pos D hε, Finset.sum_apply, mul_comm]

theorem quantumRootMeasure_univ_toReal (D : Actions) {ε : ℝ} (hε : 0 < ε) :
    (quantumRootMeasure D ε Set.univ).toReal = D.quantumMass ε := by
  rw [quantumRootMeasure_univ D hε, D.quantumMass_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le,
    ENNReal.toReal_natCast]

instance quantumRootMeasure_isFinite (D : Actions) (ε : ℝ) : IsFiniteMeasure (quantumRootMeasure D ε) := by
  by_cases hε : 0 < ε
  · refine ⟨?_⟩
    rw [quantumRootMeasure_univ D hε]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _)
  · rw [quantumRootMeasure_of_nonpos D hε]
    infer_instance

/-- The quantum root measures as elements of mathlib's space of finite measures on `R` (topology of weak convergence,
characterised by convergence of integrals of bounded continuous functions:
`MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto`). -/
def quantumRootFiniteMeasure (D : Actions) (ε : ℝ) : FiniteMeasure ℝ :=
  ⟨quantumRootMeasure D ε, quantumRootMeasure_isFinite D ε⟩

@[simp] theorem coe_quantumRootFiniteMeasure (D : Actions) (ε : ℝ) :
    ((quantumRootFiniteMeasure D ε : FiniteMeasure ℝ) : Measure ℝ) = quantumRootMeasure D ε := rfl

/-- `int F d mu_eps = eps * sum_a F(k_a^eps)` for bounded continuous `F` (any Banach codomain). -/
theorem integral_quantumRootMeasure (D : Actions) {ε : ℝ} (hε : 0 < ε)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (F : ℝ →ᵇ G) :
    ∫ x, F x ∂(quantumRootMeasure D ε) = ε • ∑ a : Fin (D.count ε), F (D.roots ε hε a) := by
  rw [quantumRootMeasure_of_pos D hε,
    integral_finsetSum_measure (fun a _ => (F.integrable _).smul_measure ENNReal.ofReal_ne_top
      |> fun h => by exact h)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hε.le]

end Objects

section Quantile

/-- For `eps` in the realized tail, `eps * sum_a F(k_a^eps) = M_eps * int_0^1 F(q_eps(t)) dt`
(`unitMeasure` = Lebesgue measure on `(0,1]`; `M_eps = eps N_eps > 0`). -/
theorem integral_quantumRootMeasure_eq_quantile (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon) (F : ℝ →ᵇ ℝ) :
    ∫ x, F x ∂(quantumRootMeasure D ε.1) =
      D.quantumMass ε.1 * ∫ t, F (D.rootQuantile hM ε t) ∂unitMeasure := by
  have hε := ε.2.1
  have hN := D.goodEpsilon_count_pos hM ε
  rw [integral_quantumRootMeasure D hε F]
  change _ = _ * ∫ t, F (step (D.roots ε.1 hε) t) ∂unitMeasure
  rw [integral_step_comp hN (D.roots ε.1 hε) (fun x => F x), D.quantumMass_eq, smul_eq_mul]
  have hNne : (D.count ε.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

/-- `M = 0`: no particles, hence the quantum root measure is the zero measure for every `eps`. -/
theorem quantumRootMeasure_eq_zero_of_mass_zero (D : Actions) (hM : D.mass = 0) (ε : ℝ) :
    quantumRootMeasure D ε = 0 := by
  by_cases hε : 0 < ε
  · have hc : D.count ε = 0 := D.vacuum_count_zero hM ε
    rw [quantumRootMeasure_of_pos D hε]
    have : IsEmpty (Fin (D.count ε)) := by rw [hc]; infer_instance
    simp
  · exact quantumRootMeasure_of_nonpos D hε

end Quantile

section InMeasure

/-- Convergence in measure on a finite measure space and bounded continuity of `F` give convergence of `int F o f_n`
(every subsequence has an a.e.-convergent subsubsequence; dominated convergence by the constant `‖F‖`). -/
theorem tendsto_integral_comp_of_tendstoInMeasure {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hfg : TendstoInMeasure μ f atTop g) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, F (f n x) ∂μ) atTop (𝓝 (∫ x, F (g x) ∂μ)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, -, hae⟩ := (hfg.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    (fun n => F.continuous.comp_aestronglyMeasurable (hf _)) (integrable_const _)
    (fun n => Filter.Eventually.of_forall fun x => ?_) ?_
  · exact F.norm_coe_le_norm _
  · filter_upwards [hae] with x hx
    exact (F.continuous.tendsto _).comp hx

end InMeasure

end LiebLiniger.FixedPeriod.Conditional
