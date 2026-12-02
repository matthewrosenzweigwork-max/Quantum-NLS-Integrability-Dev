import LiebLiniger.FixedPeriod.Quantum.FixedNReducedMatrix
import LiebLiniger.FixedPeriod.Quantum.HusimiProbability

/-! Actual finite-mode Husimi probabilities derived from physical fixed-N spatial states. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexOrder
namespace LiebLiniger.FixedPeriod.Quantum

/-- The literal occupation multi-index, forgetting only its realized-word witness. -/
def fixedNModeOccupation {N d : ℕ} (a : FixedNModeOccupationIndex N d) : Fin d → ℕ := a.2.val

/-- The full occupation identifies its number block, since its sum is that block's count. -/
theorem fixedNModeOccupation_injective (N d : ℕ) :
    Function.Injective (fixedNModeOccupation (N := N) (d := d)) := by
  rintro ⟨m, α⟩ ⟨n, β⟩ hab
  change α.val = β.val at hab
  have hmn : m = n := by
    apply Fin.ext
    calc
      m.val = ∑ j, α.val j := (realizedOccupation_sum α).symm
      _ = ∑ j, β.val j := congrArg (fun f : Fin d → ℕ => ∑ j, f j) hab
      _ = n.val := realizedOccupation_sum β
  subst n
  exact congrArg (Sigma.mk m) (Subtype.ext hab)

/-- Every actual reduced index has total occupation at most the physical fixed particle number. -/
theorem fixedNModeOccupation_sum_le {N d : ℕ} (a : FixedNModeOccupationIndex N d) :
    ∑ j, fixedNModeOccupation a j ≤ N := by
  change (∑ j, a.2.val j) ≤ N
  rw [realizedOccupation_sum]
  exact Nat.le_of_lt_succ a.1.isLt

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The finite-mode planar Husimi law built from the derived reduced matrix of an actual spatial state. -/
def fixedNStateHusimiMeasure {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (N : ℕ) (ψ : SymmetricSector μ N) : Measure (Fin d → ℂ) :=
  finiteOccupationHusimiMeasure ε fixedNModeOccupation (fixedNReducedMatrix μ e he N ψ)

/-- Probability normalization is earned from the physical state norm and exact planar Gaussian integration. -/
theorem fixedNStateHusimiMeasure_probability {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (fixedNStateHusimiMeasure μ e he ε N ψ) := by
  obtain ⟨hpos, htrace⟩ := fixedNReducedMatrix_density μ e he N ψ hψ
  exact isProbabilityMeasure_finiteOccupationHusimiMeasure ε hε fixedNModeOccupation
    (fixedNModeOccupation_injective N d) _ hpos htrace

/-- Integrability is proved before the actual physical-state radial moment identity is used. -/
theorem fixedNStateHusimiMeasure_radial_integrable {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (ε : ℝ) (hε : 0 < ε) (N r : ℕ) (ψ : SymmetricSector μ N) :
    Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r)
      (fixedNStateHusimiMeasure μ e he ε N ψ) :=
  integrable_finiteOccupationHusimiMeasure_radial ε hε _ _
    (fixedNReducedMatrix_posSemidef μ e he N ψ) r

/-- The source fixed-number radial estimate, now for a law constructed from an actual fixed-N state. -/
theorem fixedNStateHusimiMeasure_radial_bound {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (ε : ℝ) (hε : 0 < ε) (N r : ℕ) (hd : 1 ≤ d)
    (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    (∫ z : Fin d → ℂ, (∑ j, ‖z j‖ ^ 2) ^ r ∂fixedNStateHusimiMeasure μ e he ε N ψ) ≤
      (ε * ((N + d + r - 1 : ℕ) : ℝ)) ^ r := by
  have _hi := fixedNStateHusimiMeasure_radial_integrable μ e he ε hε N r ψ
  obtain ⟨hpos, htrace⟩ := fixedNReducedMatrix_density μ e he N ψ hψ
  exact finiteOccupationHusimiMeasure_radial_bound ε hε _
    (fixedNModeOccupation_injective N d) _ hpos htrace N r hd fixedNModeOccupation_sum_le

/-- Same law on the literal circle volume carrier, with arbitrary positive fixed period. -/
def physicalFixedNStateHusimiMeasure (L : ℝ) [Fact (0 < L)] {d : ℕ}
    (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (he : Orthonormal ℂ e)
    (ε : ℝ) (N : ℕ) (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) :=
  fixedNStateHusimiMeasure (volume : Measure (AddCircle L)) e he ε N ψ

end LiebLiniger.FixedPeriod.Quantum
