import LiebLiniger.FixedPeriod.Conditional.Q6015Bounds
import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_014

/-!
# LLFP-Q6-015: full-family eigenstate trace-norm limit and mass envelope

Frozen source SHA-256 `25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561`,
lines 1188-1211. Q6-009 supplies compact tests and the trace limit. Q6-014
supplies the source's positive trace-class compression argument. `TraceBNorm`
identifies its CFC trace norm with the norm of the Bochner-integral carrier.
The only additional hypothesis is the approved whole Birkhoff contract.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional
open MeasureTheory Filter NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology

/-- The full epsilon family converges in trace norm. This includes the vacuum
and requires no assumed subsequence or convergence premise. -/
theorem LLFPQ6015_traceNorm_tendsto (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun ε : ℝ => LLFPQ6_scaledRDM D.bounds D.L k ε D.E) (𝓝[>] 0)
      (𝓝 (LLFPQ6006_classicalRDM D.L Φ D.E k)) := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ
    (SymmetricSector (volume : Measure (AddCircle D.L)) k)
  have hc := LLFPQ6006_conditional_of_summable D.L hB D.E
    D.nonnegative D.mass_summable k hk
  have hp := LLFPQ6009_conditional Φ D hB k hk b
  apply (LLFPB6_tendsto_iff_traceNorm b _ _).2
  exact TraceCompression.positive_traceClass_tendsto_of_compact_tests_and_trace b
    (fun ε : ℝ => LLFPB6_toOperator (LLFPQ6_scaledRDM D.bounds D.L k ε D.E))
    (LLFPB6_toOperator (LLFPQ6006_classicalRDM D.L Φ D.E k))
    (LLFPQ6015_quantum_positive D k) hc.2.1
    (fun ε => (LLFPB6_traceNorm_toOperator b _).1)
    (LLFPB6_traceNorm_toOperator b _).1 hp.1 hp.2.1

/-- The same conclusions expressed with the actual bounded operators and CFC
trace norm, for every Hilbert basis. Finiteness follows from `TraceBNorm`. -/
theorem LLFPQ6015_operator (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (k : ℕ) (hk : 1 ≤ k)
    {ι : Type} (b : HilbertBasis ι ℂ (SymmetricSector (volume : Measure (AddCircle D.L)) k)) :
    Tendsto (fun ε : ℝ => TraceCompression.traceNorm b
      (LLFPB6_toOperator (LLFPQ6_scaledRDM D.bounds D.L k ε D.E) -
        LLFPB6_toOperator (LLFPQ6006_classicalRDM D.L Φ D.E k))) (𝓝[>] 0) (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → TraceCompression.traceNorm b
      (LLFPB6_toOperator (LLFPQ6_scaledRDM D.bounds D.L k ε D.E) -
        LLFPB6_toOperator (LLFPQ6006_classicalRDM D.L Φ D.E k)) ≤ 2 * D.mass ^ k) := by
  refine ⟨(LLFPB6_tendsto_iff_traceNorm b _ _).1
    (LLFPQ6015_traceNorm_tendsto Φ D hB k hk), ?_⟩
  intro ε hε
  rw [LLFPB6_traceNorm_sub_toOperator]
  exact LLFPQ6015_envelope Φ D hB k hk ε hε

/-- **LLFP-Q6-015, conditional headline.** The Weyl limit, all fixed `k >= 1`
trace-norm limits, and the uniform `2 M^k` envelope, for every admissible action.
The SAME map and SAME angle law occur in all three clauses. -/
theorem LLFPQ6015_conditional (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (D : Actions) (hB : LLFPExtBirkhoffContract Φ) :
    LLFPQ6_EigenstateWeylLimit D.bounds D.L Φ D.E ∧
    LLFPQ6_EigenstateRDMTraceNormLimit D.bounds D.L Φ D.E ∧
    (∀ (ε : ℝ) (k : ℕ), 0 < ε → 1 ≤ k →
      ‖LLFPQ6_scaledRDM D.bounds D.L k ε D.E - LLFPQ6006_classicalRDM D.L Φ D.E k‖ ≤
        2 * D.mass ^ k) := by
  refine ⟨?_, fun k hk => LLFPQ6015_traceNorm_tendsto Φ D hB k hk,
    fun ε k hε hk => LLFPQ6015_envelope Φ D hB k hk ε hε⟩
  intro f
  have h := LLFPQ6003_conditional Φ D hB f
  have he := LLFPQ6009_angleLaw_eq D.L hB D.E D.nonnegative D.mass_summable
  rw [← he] at h
  exact h

end LiebLiniger.FixedPeriod.Conditional
