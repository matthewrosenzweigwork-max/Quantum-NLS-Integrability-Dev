import LiebLiniger.FixedPeriod.Quantum.HusimiFixedNMonomialIntegral
import LiebLiniger.FixedPeriod.Quantum.PhysicalOccupationMatrixUnit

/-! The number-changing branch of actual fixed-N Husimi polynomial testing.
The SAME original state's reduced matrix is block diagonal in PH particle
count, while the actual Gaussian mixed moment requires total degree balance.
No gauge-invariance, monomial-integral, operator, or subsequence limit is an
input. Complete balanced anti-normal/Wick identification is a separate leaf.
SOURCE ONLY / UNCOMPILED; root owns every compiler and adoption gate. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- Literal Gaussian angular selection forces total monomial balance whenever
both occupation labels have the same total particle count. Every coordinate
is retained; this does not impose a diagonal occupation matrix. -/
theorem coherentMixedMomentValue_product_eq_zero_of_total_ne {d : ℕ}
    (ε : ℝ) (α β p q : Fin d → ℕ)
    (hαβ : ∑ k, α k = ∑ k, β k)
    (hpq : ∑ k, p k ≠ ∑ k, q k) :
    (∏ k, coherentMixedMomentValue ε (α k) (β k) (p k) (q k)) = 0 := by
  classical
  have hsome : ∃ k, α k + p k ≠ β k + q k := by
    by_contra h
    push_neg at h
    have hsum : (∑ k : Fin d, (α k + p k)) = ∑ k : Fin d, (β k + q k) :=
      Finset.sum_congr rfl (fun k _ => h k)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    exact hpq (by omega)
  obtain ⟨k, hk⟩ := hsome
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  simp only [coherentMixedMomentValue, hk, ite_false]

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Every number-changing monomial is genuinely L1 under the SAME original
fixed-N physical state's Husimi law, and its integral is exactly zero. The
proof retains all same-count off-diagonal coherences and kills only the actual
Gaussian transition mismatch; cross-count coefficients vanish by the genuine
complement particle-sector orthogonality. No normalization is needed. -/
theorem fixedNStateHusimiMeasure_monomial_zero_of_total_ne {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N)
    (p q : Fin d → ℕ) (hpq : ∑ k, p k ≠ ∑ k, q k) :
    Integrable (husimiCoordinateMonomial p q) (fixedNStateHusimiMeasure μ e he ε N ψ) ∧
      (∫ z : Fin d → ℂ, husimiCoordinateMonomial p q z
        ∂fixedNStateHusimiMeasure μ e he ε N ψ) = 0 := by
  classical
  obtain ⟨hi, hm⟩ := fixedNStateHusimiMeasure_monomial_moment μ e he ε hε N ψ p q
  refine ⟨hi, hm.trans ?_⟩
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hij : i.1 = j.1
  · have hcount : (∑ k, fixedNModeOccupation j k) = ∑ k, fixedNModeOccupation i k := by
      change (∑ k, j.2.val k) = ∑ k, i.2.val k
      calc
        _ = j.1.val := realizedOccupation_sum j.2
        _ = i.1.val := congrArg Fin.val hij.symm
        _ = _ := (realizedOccupation_sum i.2).symm
    have hzero := coherentMixedMomentValue_product_eq_zero_of_total_ne ε
      (fixedNModeOccupation j) (fixedNModeOccupation i) p q hcount hpq
    exact (congrArg (fun z : ℂ => fixedNReducedMatrix μ e he N ψ i j * z) hzero).trans
      (mul_zero _)
  · have hzero := fixedNReducedMatrix_off_count μ e he N ψ i j hij
    exact (congrArg (fun z : ℂ => z *
      ∏ k, coherentMixedMomentValue ε (fixedNModeOccupation j k)
        (fixedNModeOccupation i k) (p k) (q k)) hzero).trans (zero_mul _)

/-- The literal positive-period circle volume specialization, without a Haar
normalization or a supplied probability/gauge-invariance premise. It applies
to every physical fixed-N state, including the vacuum and zero mode family. -/
theorem physicalFixedNStateHusimiMeasure_monomial_zero_of_total_ne
    (L : ℝ) [Fact (0 < L)] {d : ℕ}
    (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (he : Orthonormal ℂ e)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N)
    (p q : Fin d → ℕ) (hpq : ∑ k, p k ≠ ∑ k, q k) :
    Integrable (husimiCoordinateMonomial p q)
        (physicalFixedNStateHusimiMeasure L e he ε N ψ) ∧
      (∫ z : Fin d → ℂ, husimiCoordinateMonomial p q z
        ∂physicalFixedNStateHusimiMeasure L e he ε N ψ) = 0 := by
  exact fixedNStateHusimiMeasure_monomial_zero_of_total_ne
    (volume : Measure (AddCircle L)) e he ε hε N ψ p q hpq

end LiebLiniger.FixedPeriod.Quantum
