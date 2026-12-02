import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNRestrict

/-! LLFP-EXT-BETHE (support F1): the pair-trace term of `formQN` is the `L²` norm of the restriction
to the diagonal, for every vector of the carrier with finite Fourier support (trigonometric
polynomial). Together with the bound `formNormN_equiv` (the trace is a bounded map `H¹ → ℓ²`) and the
density of finite-support vectors in `H¹_sym`, this identifies `diagTraceN` as the unique continuous
extension of the restriction to the diagonal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace LiebLiniger.FixedPeriod.EXT.HamN
open LiebLiniger.FixedPeriod.Quantum

variable {L : ℝ} [Fact (0 < L)] {N : ℕ}

theorem repr_trigVec (S : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ) (m' : Fin N → ℤ) :
    (fourierBasisN L N).repr (trigVec (L := L) S c) m' = if m' ∈ S then c m' else 0 := by
  classical
  rw [coefN_eq]
  unfold trigVec
  rw [inner_sum]
  simp only [inner_smul_right, inner_fourierVecN, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

theorem eq_trigVec_of_support (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
    (S : Finset (Fin N → ℤ)) (hS : ∀ m ∉ S, (fourierBasisN L N).repr u m = 0) :
    u = trigVec S (fun m => (fourierBasisN L N).repr u m) := by
  apply (fourierBasisN L N).repr.injective
  refine lp.ext (funext fun m => ?_)
  rw [repr_trigVec]
  by_cases h : m ∈ S
  · simp [h]
  · simp [h, hS m h]

/-- **The pair-trace term of the form is the norm of the diagonal restriction.** For a vector `u`
of the carrier with Fourier support in the finite set `S` (a trigonometric polynomial), `u` is
a.e. the continuous trigonometric polynomial `T = Σ_m û_m ∏_i E_{m_i}(x_i)`, and for every pair
channel `p = (a,b)`,
`∫_{𝕋_L^N} |T(x_b := x_a)|² dx = Σ_r |diagTraceN p u r|²`. -/
theorem diag_integral_diagTraceN (p : PairIdx N) (u : SymSec L N) (S : Finset (Fin N → ℤ))
    (hS : ∀ m ∉ S, cSector L N u m = 0) :
    ((u : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) :
        (Fin N → AddCircle L) → ℂ) =ᵐ[Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))]
        trigPoly S (cSector L N u) ∧
      ∫ x, ‖trigPoly S (cSector L N u) (diagSubst p.1.1 p.1.2 x)‖ ^ 2
          ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) =
        ∑' r : PairLat N p.1.2, ‖diagTraceN L N p u r‖ ^ 2 := by
  have hu : (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) =
      trigVec S (cSector L N u) :=
    eq_trigVec_of_support _ S hS
  refine ⟨?_, ?_⟩
  · rw [hu]; exact trigVec_ae S _
  · rw [diag_integral_trigPoly p.1.1 p.1.2 (ne_of_lt p.2)]
    refine tsum_congr fun r => ?_
    congr 2
    refine tsum_congr fun n => ?_
    by_cases h : pairSplit p.1.1 p.1.2 (ne_of_lt p.2) (r, n) ∈ S
    · simp [h, diagTraceN, coefSec]
    · rw [if_neg h]
      exact (hS _ h).symm

end LiebLiniger.FixedPeriod.EXT.HamN
