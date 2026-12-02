import LiebLiniger.FixedPeriod.Quantum.Q1017OneBetheBoundaryCancellation
import LiebLiniger.FixedPeriod.Quantum.Q1017OneBetheNormalization

/-! Q1-017, bounded N=1 specialization: the SAME physical transfer sector acts
on the explicit normalized physical Bethe wave by the frozen source value.
The one-particle Bethe equation is the literal exp(i k L)=1; no assumed
operator eigenvector, completeness, or all-particle claim. SOURCE ONLY. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- The literal N=1 specialization of the frozen source transfer eigenvalue. -/
def q1017OneBetheTransferEigenvalue (ε k : ℝ) (ζ : ℂ) : ℂ :=
  Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
    (1 + Complex.I * (ε : ℂ) / (ζ - (k : ℂ))) +
  Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
    (1 - Complex.I * (ε : ℂ) / (ζ - (k : ℂ)))

/-- The actual period-L physical transfer acts on the SAME explicit normalized
one-particle Bethe vector with the exact source eigenvalue. The only spectral
premise is nonreal ζ and the only Bethe premise is exp(i k L)=1. -/
theorem q1017OneBethe_physical_transfer_eigenvector (ε k : ℝ) (ζ : ℂ)
    (hz : ζ.im ≠ 0) (hBethe : Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) = 1) :
    quantumTransferSector L ε ζ 1 (q1017OneBetheVector L k) =
      q1017OneBetheTransferEigenvalue L ε k ζ • q1017OneBetheVector L k := by
  let μ := transferIntervalMeasure L
  let v := q1017OneBetheVector L k
  let U := circleIntervalSymmetricSectorEquiv L 1
  let A := wickNumberMap (volume : Measure (AddCircle L)) ε
    (transferCoefficientAOperator L ζ 1) 1 v
  let D := wickNumberMap (volume : Measure (AddCircle L)) ε
    (transferCoefficientDOperator L ζ 1) 1 v
  let t := q1017OneBetheTransferEigenvalue L ε k ζ
  let c := transferVacuumScalar L ζ
  have hsum : quantumTransferSector L ε ζ 1 v = c • v + A + D := by
    have h1 := transferSectorCoefficient_pos_eq_A_add_D L ε ζ 1 (r := 1) (by norm_num)
    have hs : quantumTransferSector L ε ζ 1 =
        transferSectorCoefficient L ε ζ 1 0 + transferSectorCoefficient L ε ζ 1 1 := by
      simp only [quantumTransferSector, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hs, transferSectorCoefficient_zero, h1]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, A, D, c]
    abel
  have hv := physicalTransferWavefunction_ae L 1 v
  have hA := physicalTransferWavefunction_ae L 1 A
  have hD := physicalTransferWavefunction_ae L 1 D
  have hw := q1017OneBetheVector_coordinate_ae L k
  have hAe := q1017OneBetheVector_A_action_evaluated L k ε ζ hz
  have hDe := q1017OneBetheVector_D_action_evaluated L k ε ζ hz
  have hI := ae_transferCoordinates_mem_Ioo L 1
  let uv : ProductL2 μ (Fin 1) := U v
  let ua : ProductL2 μ (Fin 1) := U A
  let ud : ProductL2 μ (Fin 1) := U D
  have hc := Lp.coeFn_smul c uv
  have ht := Lp.coeFn_smul t uv
  have hfirst := Lp.coeFn_add (c • uv) ua
  have hsecond := Lp.coeFn_add (c • uv + ua) ud
  apply U.injective
  rw [hsum, map_add, map_add, map_smul, map_smul]
  apply Subtype.ext
  apply Lp.ext
  change ((c • uv + ua + ud : ProductL2 μ (Fin 1)) : (Fin 1 → ℝ) → ℂ) =ᵐ[transferCoordinateMeasure L 1]
    ((t • uv : ProductL2 μ (Fin 1)) : (Fin 1 → ℝ) → ℂ)
  filter_upwards [hv, hA, hD, hw, hAe, hDe, hI, hc, ht, hfirst, hsecond] with x
    hvx hAx hDx hwx hAex hDex hIx hcx htx hfirstx hsecondx
  have hxI : x 0 ∈ Set.Icc (-L / 2) (L / 2) := ⟨(hIx 0).1.le, (hIx 0).2.le⟩
  change (c • uv + ua + ud) x = (t • uv) x
  rw [hsecondx]
  simp only [Pi.add_apply]
  rw [hfirstx]
  simp only [Pi.add_apply]
  rw [hcx, htx]
  simp only [Pi.smul_apply, smul_eq_mul]
  change c * (U v : ProductL2 μ (Fin 1)) x + (U A : ProductL2 μ (Fin 1)) x +
    (U D : ProductL2 μ (Fin 1)) x = t * (U v : ProductL2 μ (Fin 1)) x
  rw [← hvx, ← hAx, ← hDx, hwx, hAex hxI, hDex hxI]
  dsimp only [c, t, q1017OneBetheTransferEigenvalue]
  rw [transferVacuumScalar_eq_freePhases]
  simp only [transferPhaseA, transferPhaseD, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one]
  have hcancel := q1017OneBethe_source_boundary_cancellation L ε k (x 0) ζ hz hBethe
  linear_combination hcancel

/-- The SAME explicit vector is normalized and is not zero; neither property is
assumed as an eigenvalue premise. -/
theorem q1017OneBethe_physical_normalized_eigenvector (ε k : ℝ) (ζ : ℂ)
    (hz : ζ.im ≠ 0) (hBethe : Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) = 1) :
    ‖q1017OneBetheVector L k‖ = 1 ∧ q1017OneBetheVector L k ≠ 0 ∧
    quantumTransferSector L ε ζ 1 (q1017OneBetheVector L k) =
      q1017OneBetheTransferEigenvalue L ε k ζ • q1017OneBetheVector L k :=
  ⟨q1017OneBetheVector_norm L k, q1017OneBetheVector_ne_zero L k,
    q1017OneBethe_physical_transfer_eigenvector L ε k ζ hz hBethe⟩
end LiebLiniger.FixedPeriod.Quantum
end
