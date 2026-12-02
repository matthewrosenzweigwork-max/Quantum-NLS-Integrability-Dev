import LiebLiniger.FixedPeriod.Quantum.Q4005CoordinateSymbolSmooth
import LiebLiniger.FixedPeriod.Quantum.Q4005CoordinatePolynomialFamily
import LiebLiniger.FixedPeriod.Quantum.Q4005PhysicalPoissonSeries

/-! Actual coordinate polynomial consumes the same coefficient-weighted
finite-mode kernels in the convergent physical Poisson series. The private
additivity lemma uses genuine real differentiability, which is proved for each
physical mixed-degree summand by the coordinate smoothness module. Source-only. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate InnerProductSpace Topology ClosedSubmodule
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

private theorem q4005_canonicalPoisson_sum_right {ι : Type} (s : Finset ι)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)) → ℂ)
    (g : ι → Lp ℂ 2 (volume : Measure (AddCircle L)) → ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) u) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) f
      (fun v => ∑ i ∈ s, g i v) u =
        ∑ i ∈ s, q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) f (g i) u := by
  have hr : q4001RealGradientRe (volume : Measure (AddCircle L))
      (fun v => ∑ i ∈ s, g i v) u =
      ∑ i ∈ s, q4001RealGradientRe (volume : Measure (AddCircle L)) (g i) u := by
    apply ext_inner_right ℝ
    intro v
    simp only [sum_inner, q4001RealGradientRe, q4001_rieszRe_literal,
      InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
    change (fderiv ℝ (fun w => ∑ i ∈ s, g i w) u v).re =
      ∑ i ∈ s, (fderiv ℝ (g i) u v).re
    have hd := congrArg (fun D : Lp ℂ 2 (volume : Measure (AddCircle L)) →L[ℝ] ℂ => (D v).re)
      (fderiv_fun_sum hg)
    simpa only [ContinuousLinearMap.sum_apply, ← Complex.reCLM_apply, map_sum] using hd
  have hi : q4001RealGradientIm (volume : Measure (AddCircle L))
      (fun v => ∑ i ∈ s, g i v) u =
      ∑ i ∈ s, q4001RealGradientIm (volume : Measure (AddCircle L)) (g i) u := by
    apply ext_inner_right ℝ
    intro v
    simp only [sum_inner, q4001RealGradientIm, q4001_rieszIm_literal,
      InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
    change (fderiv ℝ (fun w => ∑ i ∈ s, g i w) u v).im =
      ∑ i ∈ s, (fderiv ℝ (g i) u v).im
    have hd := congrArg (fun D : Lp ℂ 2 (volume : Measure (AddCircle L)) →L[ℝ] ℂ => (D v).im)
      (fderiv_fun_sum hg)
    simpa only [ContinuousLinearMap.sum_apply, ← Complex.imCLM_apply, map_sum] using hd
  simp only [q4001CanonicalRealPoisson, hr, hi, Finset.smul_sum, map_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]

/-- One actual support-indexed kernel family simultaneously represents the
literal source polynomial, the full classical bracket, and the sector estimate.
Each bidegree retains its own sector shift. The mass bound is any real number. -/
theorem finiteModeCoordinatePolynomial_transfer_commutator_bound {d : ℕ}
    (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (he : Orthonormal ℂ e)
    (P : FiniteModeTestPolynomial d) (zeta : ℂ) (M0 : ℝ) :
    let B := coordinateFamilyKernel (volume : Measure (AddCircle L)) e P
    (∀ u : Lp ℂ 2 (volume : Measure (AddCircle L)),
      finiteModeTestFunction P (fun j => inner ℂ (e j) u) =
        (∑ i : Fin P.support.card, wickKernelPolynomial (volume : Measure (AddCircle L)) (B i) u) ∧
      q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L zeta)
        (fun v => finiteModeTestFunction P (fun j => inner ℂ (e j) v)) u =
        (∑ i : Fin P.support.card, ∑' r : ℕ,
          wickKernelPolynomial (volume : Measure (AddCircle L))
            (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
              (transferCoefficientOperator L zeta r) (B i)) u)) ∧
    (∃ m : ℕ → ℝ, Summable m ∧ (∀ r, 0 ≤ m r) ∧
      (∀ (epsilon : ℝ) (n : ℕ), 0 < epsilon → epsilon ≤ 1 → epsilon * (n : ℝ) ≤ M0 →
        ∀ r : ℕ, (∑ i : Fin P.support.card,
          ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
            (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
              (transferCoefficientOperator L zeta r) (B i)) n
            (n + coordinateDegree (coordinateFamilyOutput P i) -
              coordinateDegree (coordinateFamilyInput P i))‖) ≤ m r) ∧
      TendstoUniformlyOn
        (fun R (en : ℝ × ℕ) => ∑ r ∈ Finset.range R, ∑ i : Fin P.support.card,
          ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) en.1
            (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
              (transferCoefficientOperator L zeta r) (B i)) en.2
            (en.2 + coordinateDegree (coordinateFamilyOutput P i) -
              coordinateDegree (coordinateFamilyInput P i))‖)
        (fun en => ∑' r : ℕ, ∑ i : Fin P.support.card,
          ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) en.1
            (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
              (transferCoefficientOperator L zeta r) (B i)) en.2
            (en.2 + coordinateDegree (coordinateFamilyOutput P i) -
              coordinateDegree (coordinateFamilyInput P i))‖)
        atTop {en | 0 < en.1 ∧ en.1 ≤ 1 ∧ en.1 * (en.2 : ℝ) ≤ M0}) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 → ∀ n : ℕ,
      epsilon * (n : ℝ) ≤ M0 →
      (∑ i : Fin P.support.card,
        ‖quantumTransferDividedCommutatorSector L epsilon zeta (B i) n -
          transferPoissonWickSectorSeries L epsilon zeta (B i) n‖) ≤ C * epsilon := by
  dsimp only
  let B := coordinateFamilyKernel (volume : Measure (AddCircle L)) e P
  constructor
  · intro u
    constructor
    · exact finiteModeTestFunction_eq_coordinateFamily_sum (volume : Measure (AddCircle L)) e P u
    · have hfun : (fun v => finiteModeTestFunction P (fun j => inner ℂ (e j) v)) =
          fun v => ∑ i : Fin P.support.card, wickKernelPolynomial (volume : Measure (AddCircle L)) (B i) v := by
        funext v
        exact finiteModeTestFunction_eq_coordinateFamily_sum (volume : Measure (AddCircle L)) e P v
      have hd : ∀ i : Fin P.support.card, DifferentiableAt ℝ
          (wickKernelPolynomial (volume : Measure (AddCircle L)) (B i)) u := by
        intro i
        exact ((coordinateScaledBidegreeKernel_symbol_contDiff (volume : Measure (AddCircle L)) e
          (coordinateFamilyInput P i) (coordinateFamilyOutput P i)
          (P.coeff (coordinateFamilyIndex P i).val)).differentiable (by simp)) u
      rw [hfun]
      have hadd := q4005_canonicalPoisson_sum_right L Finset.univ (transferSymbolSeries L zeta)
        (fun i : Fin P.support.card => wickKernelPolynomial (volume : Measure (AddCircle L)) (B i)) u
        (fun i _ => hd i)
      rw [hadd]
      apply Finset.sum_congr rfl
      intro i hi
      exact (transferPoissonKernelSeries_symbol L zeta (B i) u).symm
  · constructor
    · classical
      have heach : ∀ i : Fin P.support.card, ∃ m : ℕ → ℝ,
          Summable m ∧ (∀ r, 0 ≤ m r) ∧
          ∀ (epsilon : ℝ) (n : ℕ), 0 < epsilon → epsilon ≤ 1 → epsilon * (n : ℝ) ≤ M0 →
            ∀ r : ℕ, ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
              (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
                (transferCoefficientOperator L zeta r) (B i)) n
              (n + coordinateDegree (coordinateFamilyOutput P i) -
                coordinateDegree (coordinateFamilyInput P i))‖ ≤ m r := by
        intro i
        by_cases h0 : 0 ≤ M0
        · let m := transferCommutatorMajorant L zeta M0
            (coordinateDegree (coordinateFamilyInput P i))
            (coordinateDegree (coordinateFamilyOutput P i)) (B i)
          refine ⟨m, summable_transferCommutatorMajorant L zeta M0 h0 _ _ (B i),
            transferCommutatorMajorant_nonneg L zeta M0 h0 _ _ (B i), ?_⟩
          intro epsilon n heps heps1 hmass r
          exact transferPoissonSector_norm_le_majorant L zeta epsilon M0 heps heps1
            (coordinateDegree (coordinateFamilyInput P i))
            (coordinateDegree (coordinateFamilyOutput P i)) r n
            (n + coordinateDegree (coordinateFamilyOutput P i) -
              coordinateDegree (coordinateFamilyInput P i)) (B i) hmass
        · refine ⟨fun _ => 0, summable_zero, fun _ => le_rfl, ?_⟩
          intro epsilon n heps heps1 hmass r
          have hn : 0 ≤ epsilon * (n : ℝ) := mul_nonneg (le_of_lt heps) (Nat.cast_nonneg n)
          exact False.elim (h0 (le_trans hn hmass))
      choose m hm using heach
      let M : ℕ → ℝ := fun r => ∑ i : Fin P.support.card, m i r
      have hM : Summable M := summable_sum (fun i (_ : i ∈ Finset.univ) => (hm i).1)
      have hM0 : ∀ r, 0 ≤ M r := fun r => Finset.sum_nonneg (fun i _ => (hm i).2.1 r)
      have hMbound : ∀ (epsilon : ℝ) (n : ℕ), 0 < epsilon → epsilon ≤ 1 →
          epsilon * (n : ℝ) ≤ M0 → ∀ r : ℕ, (∑ i : Fin P.support.card,
            ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
              (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
                (transferCoefficientOperator L zeta r) (B i)) n
              (n + coordinateDegree (coordinateFamilyOutput P i) -
                coordinateDegree (coordinateFamilyInput P i))‖) ≤ M r := by
        intro epsilon n heps heps1 hmass r
        exact Finset.sum_le_sum (fun i _ => (hm i).2.2 epsilon n heps heps1 hmass r)
      refine ⟨M, hM, hM0, hMbound, ?_⟩
      apply tendstoUniformlyOn_tsum_nat hM
      intro r en hen
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i _ =>
        ContinuousLinearMap.opNorm_nonneg _))]
      exact hMbound en.1 en.2 hen.1 hen.2.1 hen.2.2 r
    · let p : Fin P.support.card → ℕ := fun i => coordinateDegree (coordinateFamilyInput P i)
      let q : Fin P.support.card → ℕ := fun i => coordinateDegree (coordinateFamilyOutput P i)
      let K : ∀ i : Fin P.support.card,
          SymmetricSector (volume : Measure (AddCircle L)) (p i) →L[ℂ]
            SymmetricSector (volume : Measure (AddCircle L)) (q i) := fun i =>
        ((finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e (q i)).starProjection.comp
          (B i)).comp (finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e (p i)).starProjection
      have hK : K = B := by
        funext i
        exact coordinateFamilyKernel_compression (volume : Measure (AddCircle L)) e P i
      let F : (∀ i : Fin P.support.card,
          SymmetricSector (volume : Measure (AddCircle L)) (p i) →L[ℂ]
            SymmetricSector (volume : Measure (AddCircle L)) (q i)) → Prop := fun T =>
        ∃ C : ℝ, 0 ≤ C ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 → ∀ n : ℕ,
          epsilon * (n : ℝ) ≤ M0 →
          (∑ i : Fin P.support.card,
            ‖quantumTransferDividedCommutatorSector L epsilon zeta (T i) n -
              transferPoissonWickSectorSeries L epsilon zeta (T i) n‖) ≤ C * epsilon
      have h : F K := finitePolynomialQuantumTransfer_commutator_bound L zeta M0 e he p q B
      have hF : F K = F B := congrArg F hK
      change F B
      exact hF.mp h
end LiebLiniger.FixedPeriod.Quantum
end
