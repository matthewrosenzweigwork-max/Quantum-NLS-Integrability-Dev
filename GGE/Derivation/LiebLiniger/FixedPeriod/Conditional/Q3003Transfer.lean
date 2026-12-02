import LiebLiniger.FixedPeriod.Conditional.Q3003Variance
import LiebLiniger.FixedPeriod.Quantum.TransferSectorSeries
import LiebLiniger.FixedPeriod.Quantum.TransferSymbolSeries
import LiebLiniger.FixedPeriod.Quantum.IntegralKernelCompactness

/-! LLFP-Q3-003 support (contract-free): the transfer-specific carriers of the node and the bridge
from the finite-family variance limit to `τ̂_{≤R}`.

* `LLFPQ3003VarianceExpectation ψ T t = ⟪ψ, (T - t)^* (T - t) ψ⟫` (conjugate-linear in the first entry);
* `LLFPQ3003ClassicalTrunc L ζ R u = Σ_{r ≤ R} transferSymbolCoefficient L ζ r u` (the classical truncated
  transfer polynomial `τ_{≤R}(u)`, scalar `r = 0` retained);
* `quantumTransferSectorTruncation L ε ζ n R` (accepted Q1-012) is `τ̂_{≤R}` on the `n`-particle sector.

`variance_trunc_tendsto_of_wigner`: along a Wigner subsequence and for scalars `t_l → τ_ζ(u_E)` (the
Q1-024 input, kept as a hypothesis in this contract-free form),
`⟪ψ, (τ̂_{≤R} - t)^*(τ̂_{≤R} - t) ψ⟫ → ∫ ‖τ_{≤R}(u) - τ_ζ(u_E)‖² dν`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ3003

/-- The variance expectation `⟪ψ, (T - t)^*(T - t) ψ⟫`. -/
def VarianceExpectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : H) (T : H →L[ℂ] H) (t : ℂ) : ℂ :=
  inner ℂ ψ (ContinuousLinearMap.adjoint (T - t • ContinuousLinearMap.id ℂ H)
    ((T - t • ContinuousLinearMap.id ℂ H) ψ))

theorem varianceExpectation_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ψ : H) (T : H →L[ℂ] H) (t : ℂ) :
    VarianceExpectation ψ T t = inner ℂ (T ψ - t • ψ) (T ψ - t • ψ) := by
  unfold VarianceExpectation
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- The classical truncated transfer polynomial `τ_{≤R}(u) = Σ_{r ≤ R} τ^{(r)}(u)`; the `r = 0` term
is the scalar `2cos(ζL/2)` (`transferVacuumScalar`). -/
def ClassicalTrunc (L : ℝ) [Fact (0 < L)] (ζ : ℂ) (R : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) : ℂ :=
  ∑ r ∈ Finset.range (R + 1), transferSymbolCoefficient L ζ r u

variable (L : ℝ) [Fact (0 < L)]

/-- `τ̂_{≤R} = c_0 · 1 + Σ_{i < R} Wick_ε(A_{i+1})` on the `n`-particle sector. -/
theorem quantumTransferSectorTruncation_eq (ε : ℝ) (ζ : ℂ) (n R : ℕ) :
    quantumTransferSectorTruncation L ε ζ n R =
      transferVacuumScalar L ζ • ContinuousLinearMap.id ℂ _ +
        ∑ i ∈ Finset.range R, wickNumberMap (volume : Measure (AddCircle L)) ε
          (transferCoefficientOperator L ζ (i + 1)) n := by
  unfold quantumTransferSectorTruncation
  have h1 : ∑ i ∈ Finset.range R, transferSectorCoefficient L ε ζ n (i + 1) =
      ∑ i ∈ Finset.range R, wickNumberMap (volume : Measure (AddCircle L)) ε
        (transferCoefficientOperator L ζ (i + 1)) n :=
    Finset.sum_congr rfl fun i _ => transferSectorCoefficient_pos L ε ζ n (Nat.succ_ne_zero i)
  rw [Finset.sum_range_succ', h1, transferSectorCoefficient_zero]
  abel

/-- `τ_{≤R}(u) = c_0 + Σ_{i < R} b_{A_{i+1}}(u)`. -/
theorem classicalTrunc_eq (ζ : ℂ) (R : ℕ) (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ClassicalTrunc L ζ R u = transferVacuumScalar L ζ +
      ∑ i ∈ Finset.range R, wickKernelPolynomial (volume : Measure (AddCircle L))
        (transferCoefficientOperator L ζ (i + 1)) u := by
  unfold ClassicalTrunc
  have h1 : ∑ i ∈ Finset.range R, transferSymbolCoefficient L ζ (i + 1) u =
      ∑ i ∈ Finset.range R, wickKernelPolynomial (volume : Measure (AddCircle L))
        (transferCoefficientOperator L ζ (i + 1)) u :=
    Finset.sum_congr rfl fun i _ => by
      simp only [transferSymbolCoefficient, if_neg (Nat.succ_ne_zero i)]
  rw [Finset.sum_range_succ', h1, transferSymbolCoefficient_zero]
  exact add_comm _ _

variable {L}

/-- **Variance of the truncated transfer polynomial along a Wigner subsequence** (contract-free form:
the scalar limit `t_l → τ_ζ(u_E)` is a hypothesis). -/
theorem variance_trunc_tendsto_of_wigner (ε : ℕ → ℝ) (N : ℕ → ℕ)
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (φ : ℕ → ℕ)
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) [IsProbabilityMeasure ν]
    (hpos : ∀ l, 0 < ε (φ l)) (hε0 : Tendsto (fun l => ε (φ l)) atTop (𝓝 0))
    (hW : WignerLimit L ε N ψ φ ν) (hψ : ∀ l, ‖ψ (φ l)‖ = 1) (ζ : ℂ) (R : ℕ)
    (t : ℕ → ℂ) (τ : ℂ) (ht : Tendsto t atTop (𝓝 τ)) :
    Tendsto (fun l => VarianceExpectation (ψ (φ l))
        (quantumTransferSectorTruncation L (ε (φ l)) ζ (N (φ l)) R) (t l)) atTop
      (𝓝 ((∫ u, ‖ClassicalTrunc L ζ R u - τ‖ ^ 2 ∂ν : ℝ) : ℂ)) := by
  have hs : Tendsto (fun l => t l - transferVacuumScalar L ζ) atTop
      (𝓝 (τ - transferVacuumScalar L ζ)) := ht.sub tendsto_const_nhds
  have hmain := tendsto_variance_of_wigner ε N ψ φ ν hpos hε0 hW hψ (Finset.range R)
    (fun i => i + 1) (fun i => transferCoefficientOperator L ζ (i + 1))
    (fun i => transferCoefficientOperator_isCompact L ζ (i + 1))
    (fun l => t l - transferVacuumScalar L ζ) (τ - transferVacuumScalar L ζ) hs
  have hint : (fun u => ‖∑ i ∈ Finset.range R, wickKernelPolynomial
        (volume : Measure (AddCircle L)) (transferCoefficientOperator L ζ (i + 1)) u -
          (τ - transferVacuumScalar L ζ)‖ ^ 2) =
      fun u => ‖ClassicalTrunc L ζ R u - τ‖ ^ 2 := by
    funext u
    rw [classicalTrunc_eq]
    congr 2
    ring
  rw [hint] at hmain
  refine hmain.congr (fun l => ?_)
  have hT : quantumTransferSectorTruncation L (ε (φ l)) ζ (N (φ l)) R (ψ (φ l)) =
      transferVacuumScalar L ζ • ψ (φ l) + ∑ i ∈ Finset.range R, wickNumberMap
        (volume : Measure (AddCircle L)) (ε (φ l)) (transferCoefficientOperator L ζ (i + 1))
        (N (φ l)) (ψ (φ l)) := by
    rw [quantumTransferSectorTruncation_eq]
    simp [ContinuousLinearMap.sum_apply]
  have hvec : quantumTransferSectorTruncation L (ε (φ l)) ζ (N (φ l)) R (ψ (φ l)) - t l • ψ (φ l) =
      ∑ i ∈ Finset.range R, wickNumberMap (volume : Measure (AddCircle L)) (ε (φ l))
        (transferCoefficientOperator L ζ (i + 1)) (N (φ l)) (ψ (φ l)) -
        (t l - transferVacuumScalar L ζ) • ψ (φ l) := by
    rw [hT]
    module
  rw [varianceExpectation_eq, hvec]

end LLFPQ3003

end LiebLiniger.FixedPeriod.Quantum
end
