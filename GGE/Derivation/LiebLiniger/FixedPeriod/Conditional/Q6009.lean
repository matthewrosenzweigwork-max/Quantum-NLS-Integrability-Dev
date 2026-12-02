import LiebLiniger.FixedPeriod.Conditional.Q6004Conditional
import LiebLiniger.FixedPeriod.Conditional.Q6009Angle
import LiebLiniger.FixedPeriod.Conditional.Q6009Quantum

/-!
# LLFP-Q6-009: compact RDM testing and convergence of the traces

Frozen source SHA-256 `25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561`,
lines 1196-1201 (`fld:eq:traces`). The only added hypothesis is the whole
`LLFPExtBirkhoffContract Φ`; EXT-BIRKHOFF / NLS-UNIT remain OPEN.

`D : Actions` stores only the original period, coefficient bounds, nonnegative
actions and full weighted summability. `T_ε` is the existing scaled Bethe RDM,
`T` is the Q6-006 Bochner integral in trace class. All traces below are actual
summable basis diagonals, for every Hilbert basis. The Haar comparison in
`Q6009Angle` identifies the SAME `λ_E` used by Q6-004 and Q6-006.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional
open MeasureTheory Filter NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology

/-- Passing the bounded trace pairing through the Q6-006 Bochner integral. -/
theorem LLFPQ6009_classical_pair (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (k : ℕ) (hk : 1 ≤ k)
    (A : SymmetricSector (volume : Measure (AddCircle D.L)) k →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle D.L)) k) :
    LLFPQ6009_tracePair A (LLFPQ6006_classicalRDM D.L Φ D.E k) =
      ∫ u, wickKernelPolynomial (volume : Measure (AddCircle D.L)) A u
        ∂(LLFPAngleLaw D.L Φ D.E D.nonnegative D.mass_summable) := by
  let μ : Measure (AddCircle D.L) := volume
  let ν := LLFPQ6_angleLaw D.L Φ D.E
  have hint := (LLFPQ6006_conditional_of_summable D.L hB D.E D.nonnegative D.mass_summable k hk).1
  have hcomm := ContinuousLinearMap.integral_comp_comm (LLFPQ6009_tracePair A) hint
  have hpoly : ∀ u, LLFPQ6009_tracePair A (LLFPB6_physicalTC μ k u) =
      wickKernelPolynomial μ A u := fun u => LLFPQ6009_tracePair_rankOne A
        (pureSymmetricTensor μ k u) (pureSymmetricTensor μ k u)
  have he : (∫ u, LLFPQ6009_tracePair A (LLFPB6_physicalTC μ k u) ∂ν) =
      ∫ u, wickKernelPolynomial μ A u ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall hpoly)
  have hm := congrArg (fun σ : Measure (Lp ℂ 2 μ) => ∫ u, wickKernelPolynomial μ A u ∂σ)
    (LLFPQ6009_angleLaw_eq D.L hB D.E D.nonnegative D.mass_summable)
  exact hcomm.symm.trans (he.trans hm)

/-- Compact testing in the bounded linear trace pairing. -/
theorem LLFPQ6009_pair_tendsto (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (k : ℕ) (hk : 1 ≤ k)
    {ι : Type} (b : HilbertBasis ι ℂ (SymmetricSector (volume : Measure (AddCircle D.L)) k))
    (A : SymmetricSector (volume : Measure (AddCircle D.L)) k →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle D.L)) k) (hA : IsCompactOperator A) :
    Tendsto (fun ε : ℝ => LLFPQ6009_tracePair A (LLFPQ6_scaledRDM D.bounds D.L k ε D.E))
      (𝓝[>] 0) (𝓝 (LLFPQ6009_tracePair A (LLFPQ6006_classicalRDM D.L Φ D.E k))) := by
  have hw := LLFPQ6004_conditional Φ D hB A hA
  have he := LLFPQ6009_classical_pair Φ D hB k hk A
  have ht := (congrArg (fun z : ℂ => Tendsto
    (fun ε : ℝ => LLFPQ6004_wickExpectation D A ε) (𝓝[>] 0) (𝓝 z)) he).mpr hw
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpos : LLFPQ6004_wickExpectation D A ε =
      fixedNSectorWickExpectation (volume : Measure (AddCircle D.L)) ε A
        (D.count ε) (LLFPQ6003_vec D ε hε) := dite_eq_left hε
  exact hpos.trans (LLFPQ6009_quantum_pair D k A ε hε b).symm

/-- **LLFP-Q6-009, conditional headline.** For every `k ≥ 1`, the actual scaled
Bethe RDMs converge against EVERY compact operator; their traces tend to the
trace of the classical RDM, which equals `M^k`. This is the full `ε → 0+`
family, including zero mass. The basis is arbitrary. -/
theorem LLFPQ6009_conditional (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (k : ℕ) (hk : 1 ≤ k)
    {ι : Type} (b : HilbertBasis ι ℂ (SymmetricSector (volume : Measure (AddCircle D.L)) k)) :
    (∀ A : SymmetricSector (volume : Measure (AddCircle D.L)) k →L[ℂ]
        SymmetricSector (volume : Measure (AddCircle D.L)) k,
      IsCompactOperator A →
      Tendsto (fun ε : ℝ => TraceCompression.diagonalTrace b
        (A ∘L LLFPB6_toOperator (LLFPQ6_scaledRDM D.bounds D.L k ε D.E))) (𝓝[>] 0)
        (𝓝 (TraceCompression.diagonalTrace b
          (A ∘L LLFPB6_toOperator (LLFPQ6006_classicalRDM D.L Φ D.E k))))) ∧
    Tendsto (fun ε : ℝ => TraceCompression.diagonalTrace b
      (LLFPB6_toOperator (LLFPQ6_scaledRDM D.bounds D.L k ε D.E))) (𝓝[>] 0)
      (𝓝 (TraceCompression.diagonalTrace b
        (LLFPB6_toOperator (LLFPQ6006_classicalRDM D.L Φ D.E k)))) ∧
    TraceCompression.diagonalTrace b
      (LLFPB6_toOperator (LLFPQ6006_classicalRDM D.L Φ D.E k)) = ((D.mass ^ k : ℝ) : ℂ) := by
  have hT := (LLFPQ6006_conditional_of_summable D.L hB D.E D.nonnegative D.mass_summable k hk).2.2.1
  have htrace : TraceCompression.diagonalTrace b
      (LLFPB6_toOperator (LLFPQ6006_classicalRDM D.L Φ D.E k)) = ((D.mass ^ k : ℝ) : ℂ) :=
    (LLFPB6_diagonalTrace_toOperator b _).trans hT
  refine ⟨?_, ?_, htrace⟩
  · intro A hA
    have ht := LLFPQ6009_pair_tendsto Φ D hB k hk b A hA
    have hq := ht.congr (fun ε =>
      (LLFPQ6009_diagonalTrace_pair b A (LLFPQ6_scaledRDM D.bounds D.L k ε D.E)).symm)
    exact (congrArg (fun z : ℂ => Tendsto
      (fun ε : ℝ => TraceCompression.diagonalTrace b
        (A ∘L LLFPB6_toOperator (LLFPQ6_scaledRDM D.bounds D.L k ε D.E)))
      (𝓝[>] 0) (𝓝 z))
      (LLFPQ6009_diagonalTrace_pair b A (LLFPQ6006_classicalRDM D.L Φ D.E k))).mpr hq
  · have ht := LLFPQ6009_quantum_trace_tendsto D k b
    have hq := ht.congr (fun ε =>
      (LLFPB6_diagonalTrace_toOperator b (LLFPQ6_scaledRDM D.bounds D.L k ε D.E)).symm)
    exact (congrArg (fun z : ℂ => Tendsto
      (fun ε : ℝ => TraceCompression.diagonalTrace b
        (LLFPB6_toOperator (LLFPQ6_scaledRDM D.bounds D.L k ε D.E)))
      (𝓝[>] 0) (𝓝 z)) htrace).mpr hq

end LiebLiniger.FixedPeriod.Conditional
