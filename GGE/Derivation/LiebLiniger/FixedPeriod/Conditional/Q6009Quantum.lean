import LiebLiniger.FixedPeriod.Conditional.Q6009Pairing
import LiebLiniger.FixedPeriod.Conditional.Q6003Bridge
import LiebLiniger.FixedPeriod.Conditional.Q3003Pairs
import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_007
import LiebLiniger.FixedPeriod.Quantum.FallingFactorial

/-! Identification of the existing quotient RDM with the Q6-007 factorial
partial trace, retaining the unavailable sectors and the zero mass case. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Q6007
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology

section Particle
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Equality of the two actual spatial tensor partial bras. -/
theorem LLFPQ6009_column_eq {ι : Type} (k r : ℕ)
    (b : HilbertBasis ι ℂ (ProductL2 μ (Fin r)))
    (ψ : SymmetricSector μ (k + r)) (j : ι) :
    LLFPGBind_particleColumn μ k r (b j) ψ = reducedColumn μ k r b ψ j := by
  apply Subtype.ext
  rw [LLFPGBind_particleColumn_coe, reducedColumn_coe]
  rfl

/-- Both partial traces are the same convergent series of rank-one columns. -/
theorem LLFPQ6009_particlePlus_toOperator {ι : Type} (k r : ℕ)
    (b : HilbertBasis ι ℂ (ProductL2 μ (Fin r))) (ψ : SymmetricSector μ (k + r)) :
    LLFPB6_toOperator (LLFPGBind_particleRDMPlus μ k r b ψ) =
      (((k + r).descFactorial k : ℝ) : ℂ) • reducedOperator μ k r b ψ := by
  have hs := LLFPGBind_tcRankOne_summable
    (fun j => LLFPGBind_particleColumn μ k r (b j) ψ)
    (LLFPGBind_particleColumn_hasSum μ k r b ψ).summable
  have he : LLFPB6_toOperator (∑' j, LLFPB6_tcRankOne
      (LLFPGBind_particleColumn μ k r (b j) ψ) (LLFPGBind_particleColumn μ k r (b j) ψ)) =
      reducedOperator μ k r b ψ := by
    rw [(LLFPB6_toOperator (H := SymmetricSector μ k)).map_tsum hs]
    apply tsum_congr
    intro j
    exact (LLFPB6_tcRankOne_toOperator _ _).trans
      (congrArg (fun v : SymmetricSector μ k => InnerProductSpace.rankOne ℂ v v)
        (LLFPQ6009_column_eq μ k r b ψ j))
  change LLFPB6_toOperator ((((k + r).descFactorial k : ℝ)) • _) = _
  rw [LLFPGBind_real_smul_eq, map_smul, he]

/-- Both parent constructions use the same tensor partial bras. -/
theorem LLFPQ6009_particle_toOperator (N k : ℕ) (ψ : SymmetricSector μ N) :
    LLFPB6_toOperator (LLFPGBind_particleRDM μ
      (LLFPGBind_chosenIndex μ) (LLFPGBind_chosenBasis μ) N k ψ) = kBodyReducedDensity μ k N ψ := by
  by_cases h : k ≤ N
  · have hl := LLFPGBind_particleRDM_of_le μ
      (LLFPGBind_chosenIndex μ) (LLFPGBind_chosenBasis μ) h ψ
    have hr := kBodyReducedDensity_of_le μ k N ψ h
    have hp := LLFPQ6009_particlePlus_toOperator μ k (N - k)
      (LLFPGBind_chosenBasis μ (N - k))
      (symmetricSectorCast μ (Nat.add_sub_of_le h).symm ψ)
    have he := congrArg (LLFPB6_toOperator (H := SymmetricSector μ k)) hl
    refine he.trans (hp.trans ?_)
    have hc : (((k + (N - k)).descFactorial k : ℝ) : ℂ) =
        ((N.descFactorial k : ℝ) : ℂ) :=
      congrArg (fun n : ℕ => ((n.descFactorial k : ℝ) : ℂ)) (Nat.add_sub_of_le h)
    exact (congrArg (fun z : ℂ => z • reducedOperator μ k (N - k)
      (LLFPGBind_chosenBasis μ (N - k))
      (symmetricSectorCast μ (Nat.add_sub_of_le h).symm ψ)) hc).trans hr.symm
  · have hl := LLFPGBind_particleRDM_of_lt μ
      (LLFPGBind_chosenIndex μ) (LLFPGBind_chosenBasis μ) (Nat.lt_of_not_ge h) ψ
    have he := congrArg (LLFPB6_toOperator (H := SymmetricSector μ k)) hl
    exact he.trans ((map_zero _).trans (kBodyReducedDensity_of_lt μ k N ψ (Nat.lt_of_not_ge h)).symm)

end Particle

/-- The actual scaled Bethe RDM is precisely `ε^k γ` of Q6-007. -/
theorem LLFPQ6009_scaled_toOperator (D : Actions) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    LLFPB6_toOperator (LLFPQ6_scaledRDM D.bounds D.L k ε D.E) =
      ((ε ^ k : ℝ) : ℂ) • kBodyReducedDensity (volume : Measure (AddCircle D.L))
        k (D.count ε) (LLFPQ6003_vec D ε hε) := by
  let μ : Measure (AddCircle D.L) := volume
  let ι := LLFPGBind_chosenIndex μ
  let b := LLFPGBind_chosenBasis μ
  let f : (ℤ →₀ ℕ) → LLFPB6_TraceClass (SymmetricSector μ k) :=
    fun n => (ε ^ k) • LLFPGBind_configurationRDM D.L ε hε ι b k n
  have hpos : LLFPQ6_scaledRDM D.bounds D.L k ε D.E =
      LLFPGBind_scaledRDM D.bounds D.L ε hε ι b k D.E := dite_eq_left hε
  have hconf : LLFPGBind_scaledRDM D.bounds D.L ε hε ι b k D.E = f (D.configuration ε) :=
    congrArg f (LLFPQ6003_config_eq D ε)
  have hj : LLFPB6_toOperator (f (D.configuration ε)) =
      ((ε ^ k : ℝ) : ℂ) • LLFPB6_toOperator
        (LLFPGBind_configurationRDM D.L ε hε ι b k (D.configuration ε)) :=
    (congrArg (LLFPB6_toOperator (H := SymmetricSector μ k))
      (LLFPGBind_real_smul_eq (ε ^ k) _)).trans (map_smul _ _ _)
  exact (congrArg (LLFPB6_toOperator (H := SymmetricSector μ k)) (hpos.trans hconf)).trans
    (hj.trans (congrArg (fun op : SymmetricSector μ k →L[ℂ] SymmetricSector μ k =>
      ((ε ^ k : ℝ) : ℂ) • op)
      (LLFPQ6009_particle_toOperator μ (D.count ε) k (LLFPQ6003_vec D ε hε))))

/-- Quantum trace testing equals the existing Wick expectation (Q6-007). -/
theorem LLFPQ6009_quantum_pair (D : Actions) (k : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle D.L)) k →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle D.L)) k) (ε : ℝ) (hε : 0 < ε)
    {ι : Type} (b : HilbertBasis ι ℂ (SymmetricSector (volume : Measure (AddCircle D.L)) k)) :
    LLFPQ6009_tracePair A (LLFPQ6_scaledRDM D.bounds D.L k ε D.E) =
      fixedNSectorWickExpectation (volume : Measure (AddCircle D.L)) ε A
        (D.count ε) (LLFPQ6003_vec D ε hε) := by
  have h := LLFPQ6009_tracePair_hasSum b A (LLFPQ6_scaledRDM D.bounds D.L k ε D.E)
  have hop := LLFPQ6009_scaled_toOperator D k ε hε
  have h' := h.congr_fun (fun i => congrArg
    (fun op : SymmetricSector (volume : Measure (AddCircle D.L)) k →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle D.L)) k => inner ℂ (b i) (A (op (b i)))) hop.symm)
  have hw := (llfp_Q6_007 (volume : Measure (AddCircle D.L)) k (D.count ε)
    (LLFPQ6003_vec D ε hε) (LLFPQ6003_vec_norm D ε hε)).2.2.2 ε A b
  exact (h'.unique hw).trans (LLFPQ3003.fixedNSectorWickExpectation_eq_inner
    (volume : Measure (AddCircle D.L)) ε A (D.count ε) (LLFPQ6003_vec D ε hε)).symm

/-- Exact factorial trace, including `N_ε < k`. -/
theorem LLFPQ6009_quantum_trace (D : Actions) (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    {ι : Type} (b : HilbertBasis ι ℂ (SymmetricSector (volume : Measure (AddCircle D.L)) k)) :
    LLFPB6_trace (LLFPQ6_scaledRDM D.bounds D.L k ε D.E) =
      ((ε ^ k * ((D.count ε).descFactorial k : ℝ) : ℝ) : ℂ) := by
  have hs := kBodyReducedDensity_trace (volume : Measure (AddCircle D.L)) k (D.count ε)
    (LLFPQ6003_vec D ε hε) b
  have hnorm := LLFPQ6003_vec_norm D ε hε
  have hsum := hs.2.mul_left ((ε ^ k : ℝ) : ℂ)
  rw [hnorm, one_pow, mul_one] at hsum
  have hop := LLFPQ6009_scaled_toOperator D k ε hε
  have h' := (LLFPQ6009_tracePair_hasSum b (ContinuousLinearMap.id ℂ _)
    (LLFPQ6_scaledRDM D.bounds D.L k ε D.E)).congr_fun (fun i => congrArg
      (fun op : SymmetricSector (volume : Measure (AddCircle D.L)) k →L[ℂ]
        SymmetricSector (volume : Measure (AddCircle D.L)) k => inner ℂ (b i) (op (b i))) hop.symm)
  have hsum' : HasSum (fun i => inner ℂ (b i)
      ((((ε ^ k : ℝ) : ℂ) • kBodyReducedDensity (volume : Measure (AddCircle D.L))
        k (D.count ε) (LLFPQ6003_vec D ε hε)) (b i)))
      (((ε ^ k : ℝ) : ℂ) * (( (D.count ε).descFactorial k : ℝ) : ℂ)) :=
    hsum.congr_fun (fun i => inner_sector_smul (volume : Measure (AddCircle D.L))
      ((ε ^ k : ℝ) : ℂ) (b i)
      (kBodyReducedDensity (volume : Measure (AddCircle D.L)) k (D.count ε)
        (LLFPQ6003_vec D ε hε) (b i)))
  have he := h'.unique hsum'
  have hid : LLFPQ6009_tracePair (ContinuousLinearMap.id ℂ _)
      (LLFPQ6_scaledRDM D.bounds D.L k ε D.E) =
      LLFPB6_trace (LLFPQ6_scaledRDM D.bounds D.L k ε D.E) :=
    (LLFPQ6009_diagonalTrace_pair b (ContinuousLinearMap.id ℂ _) _).symm.trans
      (LLFPB6_diagonalTrace_toOperator b _)
  exact hid.symm.trans (he.trans (Complex.ofReal_mul _ _).symm)

/-- Q6-008 gives the full one-sided trace limit, without a positive-mass assumption. -/
theorem LLFPQ6009_quantum_trace_tendsto (D : Actions) (k : ℕ)
    {ι : Type} (b : HilbertBasis ι ℂ (SymmetricSector (volume : Measure (AddCircle D.L)) k)) :
    Tendsto (fun ε : ℝ => LLFPB6_trace (LLFPQ6_scaledRDM D.bounds D.L k ε D.E))
      (𝓝[>] 0) (𝓝 ((D.mass ^ k : ℝ) : ℂ)) := by
  have hmass : Tendsto (fun ε : ℝ => ε * (D.count ε : ℝ)) (𝓝[>] 0) (𝓝 D.mass) := by
    exact D.quantumMass_tendsto.congr (fun ε => D.quantumMass_eq ε)
  have h := scaled_fallingFactorial_tendsto D.count D.mass k hmass
  have hc := (Complex.continuous_ofReal.tendsto (D.mass ^ k)).comp h
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (LLFPQ6009_quantum_trace D k ε hε b).symm

end LiebLiniger.FixedPeriod.Conditional
