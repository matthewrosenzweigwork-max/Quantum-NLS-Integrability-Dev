import LiebLiniger.FixedPeriod.Conditional.Q6009

/-!
# Q6-015: positivity and the mass envelope

Frozen source SHA-256 `25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561`,
lines 1196-1211. The quotient norm is the actual CFC trace norm by `TraceBNorm`.
No contract is needed for the quantum positivity or quantum mass estimate.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional
open MeasureTheory NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.PhysicalQuantiles

/-- Positivity of the actual scaled Bethe RDM, also at the unused nonpositive
values of epsilon where its existing definition is zero. -/
theorem LLFPQ6015_quantum_positive (D : Actions) (k : ℕ) (ε : ℝ) :
    (LLFPB6_toOperator (LLFPQ6_scaledRDM D.bounds D.L k ε D.E)).IsPositive := by
  unfold LLFPQ6_scaledRDM
  split_ifs with hε
  · exact LLFPGBind_scaledRDM_isPositive D.bounds D.L ε hε
      (fun r => LLFPGBind_chosenIndex (volume : Measure (AddCircle D.L)) r)
      (fun r => LLFPGBind_chosenBasis (volume : Measure (AddCircle D.L)) r) k D.E
  · rw [map_zero]
    exact ContinuousLinearMap.isPositive_zero

/-- For a positive trace-class element its quotient norm is its real trace.
The summability of its diagonal is established before converting the ENNReal sum. -/
theorem LLFPQ6015_norm_eq_trace_re {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (T : LLFPB6_TraceClass H) (hT : (LLFPB6_toOperator T).IsPositive) :
    ‖T‖ = (LLFPB6_trace T).re := by
  have hs : Summable (fun i => inner ℂ (b i) (LLFPB6_toOperator T (b i))) :=
    (LLFPQ6009_tracePair_hasSum b (ContinuousLinearMap.id ℂ H) T).summable
  have hr := hs.hasSum.mapL Complex.reCLM
  have hn : ∀ i, 0 ≤ (inner ℂ (b i) (LLFPB6_toOperator T (b i))).re :=
    fun i => hT.re_inner_nonneg_right (b i)
  calc
    ‖T‖ = TraceCompression.traceNorm b (LLFPB6_toOperator T) :=
      (LLFPB6_traceNorm_toOperator b T).2.symm
    _ = ∑' i, (inner ℂ (b i) (LLFPB6_toOperator T (b i))).re := by
      unfold TraceCompression.traceNorm TraceCompression.traceNormENN
      rw [CFC.abs_of_nonneg _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT),
        ← ENNReal.ofReal_tsum_of_nonneg hn hr.summable,
        ENNReal.toReal_ofReal (tsum_nonneg hn)]
    _ = (LLFPB6_trace T).re :=
      hr.tsum_eq.trans (congrArg Complex.re (LLFPB6_diagonalTrace_toOperator b T))

/-- Exact factorial norm and its mass upper bound, including `N_epsilon < k`
and zero mass. No positive-mass or large-particle assumption is used. -/
theorem LLFPQ6015_quantum_norm_bound (D : Actions) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ‖LLFPQ6_scaledRDM D.bounds D.L k ε D.E‖ =
        ε ^ k * ((D.count ε).descFactorial k : ℝ) ∧
      ‖LLFPQ6_scaledRDM D.bounds D.L k ε D.E‖ ≤ D.mass ^ k := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ
    (SymmetricSector (volume : Measure (AddCircle D.L)) k)
  have hn := LLFPQ6015_norm_eq_trace_re b _ (LLFPQ6015_quantum_positive D k ε)
  have ht := LLFPQ6009_quantum_trace D k ε hε b
  have he : ‖LLFPQ6_scaledRDM D.bounds D.L k ε D.E‖ =
      ε ^ k * ((D.count ε).descFactorial k : ℝ) :=
    hn.trans (congrArg Complex.re ht)
  have hm : ε * (D.count ε : ℝ) ≤ D.mass := by
    rw [← D.quantumMass_eq]
    exact D.quantumMass_le hε
  have hb := scaled_fallingFactorial_bounds ε D.mass (D.count ε) k hε.le hm
  exact ⟨he, he.le.trans (hb.2.1.trans hb.2.2)⟩

/-- The source's uniform envelope `||T_epsilon - T||_1 <= 2 M^k`, for every
positive epsilon, with the SAME Birkhoff map as in the limiting density. -/
theorem LLFPQ6015_envelope (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ‖LLFPQ6_scaledRDM D.bounds D.L k ε D.E - LLFPQ6006_classicalRDM D.L Φ D.E k‖ ≤
      2 * D.mass ^ k := by
  have hq := (LLFPQ6015_quantum_norm_bound D k ε hε).2
  have hc := (LLFPQ6006_conditional_of_summable D.L hB D.E
    D.nonnegative D.mass_summable k hk).2.2.2.1
  calc
    _ ≤ ‖LLFPQ6_scaledRDM D.bounds D.L k ε D.E‖ +
        ‖LLFPQ6006_classicalRDM D.L Φ D.E k‖ := norm_sub_le _ _
    _ ≤ D.mass ^ k + D.mass ^ k := add_le_add hq hc.le
    _ = 2 * D.mass ^ k := (two_mul _).symm

end LiebLiniger.FixedPeriod.Conditional
