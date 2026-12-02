import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_008
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_003PhysGenericFree

/-! LLFP-Q2-010 (limit passage): consistency of the extracted d-mode limit laws.

Source (frozen TeX line 1021): the extracted d-mode probability `ν_d` is the coordinate projection
of `ν_e` whenever `d ≤ e`.

Route (source): compose a bounded continuous test on `ℂ^d` with the coordinate projection
`ℂ^e → ℂ^d`; use the exact finite-ε marginal consistency of LLFP-Q2-003; pass to the two weak limits
supplied by LLFP-Q2-008; bounded continuous tests determine finite-dimensional Borel probabilities.

This module has TWO parts. Part 1 (finite ε): the accepted Q2-003 generic theorem
`llfpQ2003_generic_marginal_of_partialTrace` applied to the Q2-001 fixed-N reduced operators gives
`map (head coordinates) (Husimi_E) = Husimi_K` AS SOON AS the fixed-N reduced operator of the kept
frame is the intrinsic partial trace of the fixed-N reduced operator of the larger frame
(the predicate `llfpQ2010NestedReducedPartialTrace`). Part 2 (limits): `ProbabilityMeasure.map` is
weakly continuous and `ProbabilityMeasure` is Hausdorff, so the marginal identity passes to the
limits. The partial-trace predicate itself is derived in the sibling modules. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The same-state nested statement: the fixed-N reduced operator of the kept head frame of `E`
is a partial trace (in the accepted Q2-003 intrinsic sense) of the fixed-N reduced operator of `E`,
both built from one and the same fixed-`N` state `ψ`. -/
def llfpQ2010NestedReducedPartialTrace {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)
    (hE : Orthonormal ℂ E) (N : ℕ) (ψ : SymmetricSector μ N) : Prop :=
  intrinsicPositivePartialTrace μ E hE (intrinsicFixedNReducedOperator μ E hE N ψ)
    (intrinsicFixedNReducedOperator μ (nestedKeptFrame μ E) (nestedKeptFrame_orthonormal μ E hE)
      N ψ)

/-- Finite-ε marginal consistency of the d-mode and (d+k)-mode Husimi laws, given the nested
partial-trace relation. This is the accepted Q2-003 generic theorem applied to the Q2-001 states. -/
theorem llfpQ2010_finite_marginal {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)
    (hE : Orthonormal ℂ E) (ε : ℝ) (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N)
    (hψ : ‖ψ‖ = 1) (hpt : llfpQ2010NestedReducedPartialTrace μ E hE N ψ) :
    Measure.map (finHeadCoordinates d k)
        (intrinsicPositiveHusimiMeasure μ E ε (intrinsicFixedNReducedOperator μ E hE N ψ)) =
      intrinsicPositiveHusimiMeasure μ (nestedKeptFrame μ E) ε
        (intrinsicFixedNReducedOperator μ (nestedKeptFrame μ E)
          (nestedKeptFrame_orthonormal μ E hE) N ψ) :=
  (llfpQ2003_generic_marginal_of_partialTrace μ E hE ε hε
    (intrinsicFixedNReducedOperator μ E hE N ψ) (intrinsicFixedNReducedOperator_isPositive μ E hE N ψ)
    (intrinsicFixedNReducedOperator_occupationTrace_one μ E hE N ψ hψ)
    (intrinsicFixedNReducedOperator μ (nestedKeptFrame μ E) (nestedKeptFrame_orthonormal μ E hE) N ψ)
    (intrinsicFixedNReducedOperator_isPositive μ _ (nestedKeptFrame_orthonormal μ E hE) N ψ)
    hpt).2.2

theorem continuous_finHeadCoordinates (d k : ℕ) : Continuous (finHeadCoordinates d k) :=
  continuous_pi fun i => continuous_apply (Fin.castAdd k i)

/-- The same marginal identity, as an equality of `ProbabilityMeasure`s. -/
theorem llfpQ2010_prob_marginal {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)
    (hE : Orthonormal ℂ E) (ε : ℝ) (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N)
    (hψ : ‖ψ‖ = 1) (hpt : llfpQ2010NestedReducedPartialTrace μ E hE N ψ) :
    (llfpQ2008HusimiProb μ E hE ε hε N ψ hψ).map (finHeadCoordinates d k) =
      llfpQ2008HusimiProb μ (nestedKeptFrame μ E) (nestedKeptFrame_orthonormal μ E hE) ε hε N ψ
        hψ := by
  apply Subtype.ext
  exact llfpQ2010_finite_marginal μ E hE ε hε N ψ hψ hpt

/-- Weak limits commute with the continuous coordinate projection: if the projected laws are the
`K`-laws at every step, the two weak limits are related by the projection. -/
theorem llfpQ2010_limit_projection {d k : ℕ}
    (ηE : ℕ → ProbabilityMeasure (Fin (d + k) → ℂ)) (ηK : ℕ → ProbabilityMeasure (Fin d → ℂ))
    (νE : ProbabilityMeasure (Fin (d + k) → ℂ)) (νK : ProbabilityMeasure (Fin d → ℂ))
    (hmarg : ∀ l, (ηE l).map (finHeadCoordinates d k) = ηK l)
    (hE : Tendsto ηE atTop (𝓝 νE)) (hK : Tendsto ηK atTop (𝓝 νK)) :
    νK = νE.map (finHeadCoordinates d k) := by
  have hmap : Tendsto (fun l => (ηE l).map (finHeadCoordinates d k))
      atTop (𝓝 (νE.map (finHeadCoordinates d k))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ηE νE hE
      (continuous_finHeadCoordinates d k)
  simp only [hmarg] at hmap
  exact tendsto_nhds_unique hK hmap

end LiebLiniger.FixedPeriod.Quantum
end
