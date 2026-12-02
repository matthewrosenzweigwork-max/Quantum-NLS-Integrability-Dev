import LiebLiniger.FixedPeriod.Quantum.Q4004PhysicalSummability

/-! Q4-004 source-facing arbitrary-real mass bound. For negative M0 the
physical sector and mass-ball domains are empty; for nonnegative M0 this
uses the fully qualified physical factorial/Poisson/remainder theorem.
No global finite-particle norm is introduced. SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- The full finite-mode Q4-004 source contract, for every real M0. The same
nonnegative summable m is fixed before epsilon, particle number, degree and
physical field. Both uniform domains and the original vacuum are retained. -/
theorem finiteModeTransferPoisson_remainder_arbitrary_mass (zeta : ℂ) (M0 : ℝ)
    {d : ℕ} (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L)))
    (he : Orthonormal ℂ e) (p q : ℕ)
    (B0 : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) :
    let B := ((finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e q).starProjection.comp B0).comp
      (finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e p).starProjection
    (∃ m : ℕ → ℝ, Summable m ∧ (∀ r, 0 ≤ m r) ∧
      (∀ (epsilon : ℝ) (n : ℕ), 0 < epsilon → epsilon ≤ 1 → epsilon * (n : ℝ) ≤ M0 →
        (∀ r : ℕ,
          ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
            (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
              (transferCoefficientOperator L zeta r) B) n (n + q - p)‖ ≤ m r ∧
          ‖epsilon⁻¹ • sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L))
            epsilon (transferCoefficientOperator L zeta r) B n (n + q - p)‖ ≤ m r ∧
          ‖sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L))
            epsilon (transferCoefficientOperator L zeta r) B n (n + q - p)‖ ≤ epsilon * m r) ∧
        Summable (fun r : ℕ => sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
          (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
            (transferCoefficientOperator L zeta r) B) n (n + q - p)) ∧
        Summable (fun r : ℕ => epsilon⁻¹ • sourceCoefficientDividedCommutatorSector
          (volume : Measure (AddCircle L)) epsilon (transferCoefficientOperator L zeta r) B n (n + q - p)) ∧
        (∑' r : ℕ, ‖sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L))
          epsilon (transferCoefficientOperator L zeta r) B n (n + q - p)‖) ≤ epsilon * (∑' r : ℕ, m r)) ∧
      (∀ u : Lp ℂ 2 (volume : Measure (AddCircle L)), ‖u‖ ^ 2 ≤ M0 →
        (∀ r : ℕ, ‖q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
          (transferSymbolCoefficient L zeta r) (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u‖ ≤ m r) ∧
        Summable (fun r : ℕ => ‖q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
          (transferSymbolCoefficient L zeta r) (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u‖))) ∧
    (TendstoUniformlyOn
      (fun R (en : ℝ × ℕ) => ∑ r ∈ Finset.range R,
        ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) en.1
          (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
            (transferCoefficientOperator L zeta r) B) en.2 (en.2 + q - p)‖)
      (fun en => ∑' r : ℕ, ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) en.1
        (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
          (transferCoefficientOperator L zeta r) B) en.2 (en.2 + q - p)‖)
      atTop {en | 0 < en.1 ∧ en.1 ≤ 1 ∧ en.1 * (en.2 : ℝ) ≤ M0} ∧
    TendstoUniformlyOn
      (fun R (en : ℝ × ℕ) => ∑ r ∈ Finset.range R,
        ‖en.1⁻¹ • sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) en.1
          (transferCoefficientOperator L zeta r) B en.2 (en.2 + q - p)‖)
      (fun en => ∑' r : ℕ, ‖en.1⁻¹ • sourceCoefficientDividedCommutatorSector
        (volume : Measure (AddCircle L)) en.1 (transferCoefficientOperator L zeta r) B
        en.2 (en.2 + q - p)‖)
      atTop {en | 0 < en.1 ∧ en.1 ≤ 1 ∧ en.1 * (en.2 : ℝ) ≤ M0}) ∧
    TendstoUniformlyOn
      (fun R u => ∑ r ∈ Finset.range R, q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (transferSymbolCoefficient L zeta r) (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u)
      (fun u => ∑' r : ℕ, q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (transferSymbolCoefficient L zeta r) (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u)
      atTop {u | ‖u‖ ^ 2 ≤ M0} := by
  dsimp only
  let B := ((finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e q).starProjection.comp B0).comp
    (finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e p).starProjection
  by_cases hM0 : 0 ≤ M0
  · have hB : IsCompactOperator B := finiteModeKernelCompression_isCompact _ e he p q B0
    let m := transferCommutatorMajorant L zeta M0 p q B
    have hm : Summable m := summable_transferCommutatorMajorant L zeta M0 hM0 p q B
    have hmn : ∀ r, 0 ≤ m r := transferCommutatorMajorant_nonneg L zeta M0 hM0 p q B
    have hquant := transferPoisson_remainder_uniform_absolute L zeta M0 hM0 p q B hB
    have hclass := transferPoissonSymbol_uniform_absolute L zeta M0 hM0 p q B
    refine ⟨?_, hquant, hclass.2⟩
    refine ⟨m, hm, hmn, ?_, ?_⟩
    · intro epsilon n hepsilon hepsilon_one hmass
      have hop := transferPoisson_remainder_operator_summable L zeta epsilon M0
        hepsilon hepsilon_one p q n B hB hmass
      have hnorm := transferPoisson_remainder_absolutely_summable L zeta epsilon M0
        hepsilon hepsilon_one p q n B hB hmass
      refine ⟨?_, hop.1, hop.2, hnorm.2.2⟩
      intro r
      exact ⟨transferPoissonSector_norm_le_majorant L zeta epsilon M0
          hepsilon hepsilon_one p q r n (n + q - p) B hmass,
        transferNormalizedRemainder_norm_le_majorant L zeta epsilon M0
          hepsilon hepsilon_one p q r n B hB hmass,
        transferDividedCommutatorSector_norm_le_epsilon_majorant L zeta epsilon M0
          hepsilon hepsilon_one p q r n B hB hmass⟩
    · intro u hu
      exact ⟨fun r => transferPoissonSymbol_norm_le_majorant L zeta M0 hM0 p q r B u hu,
        hclass.1 u hu⟩
  · have hneg : M0 < 0 := lt_of_not_ge hM0
    have hsector_empty : {en : ℝ × ℕ | 0 < en.1 ∧ en.1 ≤ 1 ∧ en.1 * (en.2 : ℝ) ≤ M0} = ∅ := by
      ext en
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hen
      have hn : 0 ≤ en.1 * (en.2 : ℝ) := mul_nonneg hen.1.le (Nat.cast_nonneg en.2)
      linarith [hen.2.2]
    have hball_empty : {u : Lp ℂ 2 (volume : Measure (AddCircle L)) | ‖u‖ ^ 2 ≤ M0} = ∅ := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hu
      have hnorm : 0 ≤ ‖u‖ ^ 2 := sq_nonneg ‖u‖
      linarith
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun _ => 0, summable_zero, (fun _ => le_rfl), ?_, ?_⟩
      · intro epsilon n hepsilon hepsilon_one hmass
        have hn : 0 ≤ epsilon * (n : ℝ) := mul_nonneg hepsilon.le (Nat.cast_nonneg n)
        exact False.elim (by linarith)
      · intro u hu
        have hnorm : 0 ≤ ‖u‖ ^ 2 := sq_nonneg ‖u‖
        exact False.elim (by linarith)
    · rw [hsector_empty]
      exact ⟨tendstoUniformlyOn_empty, tendstoUniformlyOn_empty⟩
    · rw [hball_empty]
      exact tendstoUniformlyOn_empty
end LiebLiniger.FixedPeriod.Quantum
end
