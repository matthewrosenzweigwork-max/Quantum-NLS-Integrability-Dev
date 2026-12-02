import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_007Operator
import LiebLiniger.FixedPeriod.Quantum.FixedNStateHusimi
import LiebLiniger.FixedPeriod.Quantum.IntrinsicModeReducedTrace
import LiebLiniger.FixedPeriod.Quantum.ArbitraryFiniteModeReducedState

/-! LLFP-Q2-007: Husimi radial moments of the finite-mode reduced state of a normalized
fixed-N physical state.

The reduced state `ρ_d` is the accepted LLFP-Q2-001 object `intrinsicFixedNReducedOperator`
(`finiteSubspaceReducedOperator` for an arbitrary finite-dimensional spatial subspace `P`). The
Husimi measure is the LLFP-Q2-003 intrinsic density `intrinsicPositiveHusimiMeasure` of that
operator. The radial moment `‖z‖^(2r)` is the Euclidean quantity `(∑ j, ‖z j‖^2)^r`. The number
operator `N_d` is the total occupation of the `d` modes, in the occupation basis of the reduced
index. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ComplexOrder
-- Diagonal number operators and the identity matrix need decidable occupation labels.
open scoped Classical
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

-- Cache the closed complex Hilbert heads of the intrinsic Fock carrier, as in the Q2-003
-- density modules; no carrier or instance is postulated.
private instance q2007FockNormedSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    NormedSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2007FockInnerProductSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    InnerProductSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

/-- The all-sector occupation label of a fixed-N reduced index: its mode count and occupation. -/
def fixedNAllOccupation {N d : ℕ} (a : FixedNModeOccupationIndex N d) : AllModeOccupation d :=
  ⟨a.1.val, a.2⟩

/-- The number operator `N_d` of the reduced index: the total occupation of the `d` modes. -/
def numberOperator (N d : ℕ) :
    Matrix (FixedNModeOccupationIndex N d) (FixedNModeOccupationIndex N d) ℂ :=
  Matrix.diagonal fun a => ((∑ j, fixedNModeOccupation a j : ℕ) : ℂ)

/-- The product `(N_d + d)(N_d + d + 1) ⋯ (N_d + d + r - 1)`, factors in increasing order. -/
def radialFactor (N d r : ℕ) :
    Matrix (FixedNModeOccupationIndex N d) (FixedNModeOccupationIndex N d) ℂ :=
  ((List.range r).map fun j =>
    numberOperator N d + ((d + j : ℕ) : ℂ) •
      (1 : Matrix (FixedNModeOccupationIndex N d) (FixedNModeOccupationIndex N d) ℂ)).prod

/-- The radial factor is diagonal, with the rising factorial starting at `|α| + d`. -/
theorem radialFactor_eq_diagonal (N d r : ℕ) :
    radialFactor N d r = Matrix.diagonal fun a : FixedNModeOccupationIndex N d =>
      ((((∑ j, fixedNModeOccupation a j) + d).ascFactorial r : ℕ) : ℂ) := by
  induction r with
  | zero =>
    simp [radialFactor]
  | succ r ih =>
    have hsucc : radialFactor N d (r + 1) =
        radialFactor N d r * (numberOperator N d + ((d + r : ℕ) : ℂ) •
          (1 : Matrix (FixedNModeOccupationIndex N d) (FixedNModeOccupationIndex N d) ℂ)) := by
      unfold radialFactor
      rw [List.range_succ, List.map_append, List.prod_append]
      simp
    rw [hsucc, ih, numberOperator, Matrix.smul_one_eq_diagonal, Matrix.diagonal_add,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    show _ = (((∑ j, fixedNModeOccupation a j + d).ascFactorial (r + 1) : ℕ) : ℂ)
    rw [Nat.ascFactorial_succ]
    push_cast
    ring

/-- The zeroth radial factor is the identity matrix. -/
theorem radialFactor_zero (N d : ℕ) : radialFactor N d 0 = 1 := by
  simp [radialFactor]

/-- The trace of a matrix times a diagonal is the diagonal-weighted sum. -/
theorem trace_mul_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (f : ι → ℂ) : Matrix.trace (M * Matrix.diagonal f) = ∑ a, M a a * f a := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]

/-- The all-sector label keeps the fixed-N occupation vector. -/
theorem fixedNAllOccupation_snd {N d : ℕ} (a : FixedNModeOccupationIndex N d) :
    (fixedNAllOccupation a).2.val = fixedNModeOccupation a := rfl

/-- The fixed-N occupation labels are injective in the all-sector image. -/
theorem fixedNAllOccupation_matrix_injective {N d : ℕ} :
    Function.Injective (fun c : FixedNModeOccupationIndex N d => (fixedNAllOccupation c).2.val) :=
  fixedNModeOccupation_injective N d

/-- The all-sector labelling of the fixed-N reduced index is injective. -/
theorem fixedNAllOccupation_injective {N d : ℕ} :
    Function.Injective (fixedNAllOccupation (N := N) (d := d)) := by
  rintro ⟨m, α⟩ ⟨n, β⟩ h
  have h' : (⟨m.val, α⟩ : AllModeOccupation d) = ⟨n.val, β⟩ := h
  have hmn : m.val = n.val := congrArg Sigma.fst h'
  obtain rfl : m = n := Fin.ext hmn
  have hαβ : α = β := eq_of_heq (Sigma.mk.inj h').2
  rw [hαβ]

/-- Coherent Born density of the occupation operator is the finite occupation matrix density. -/
theorem occupationOperator_born_eq {d : ℕ} {ι : Type*} [Fintype ι] (ε : ℝ) (hε : 0 < ε)
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (g : ι → AllModeOccupation d)
    (ρ : Matrix ι ι ℂ) (z : Fin d → ℂ) :
    inner ℂ (intrinsicScaledCoherentVector μ e ε z)
        (occupationOperator μ e he g ρ (intrinsicScaledCoherentVector μ e ε z)) =
      finiteOccupationMatrixDensity ε (fun c => (g c).2.val) ρ z := by
  rw [occupationOperator, matrixOperator_inner]
  unfold finiteOccupationMatrixDensity
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [intrinsicAllOccupation_inner_coherent μ e he ε hε (g c') z,
    intrinsicAllOccupation_inner_coherent μ e he ε hε (g c) z,
    occupationCrossKernel_factor ε hε]

/-- The Q2-003 intrinsic Husimi measure of the occupation operator is the finite-mode Husimi law
of its matrix. -/
theorem occupationOperator_husimi_eq {d : ℕ} {ι : Type*} [Fintype ι] (ε : ℝ) (hε : 0 < ε)
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (g : ι → AllModeOccupation d)
    (ρ : Matrix ι ι ℂ) :
    intrinsicPositiveHusimiMeasure μ e ε (occupationOperator μ e he g ρ) =
      finiteOccupationHusimiMeasure ε (fun c => (g c).2.val) ρ := by
  unfold intrinsicPositiveHusimiMeasure finiteOccupationHusimiMeasure
  congr 1
  funext z
  unfold intrinsicCoherentBornDensity finiteOccupationMatrixRealDensity
  rw [occupationOperator_born_eq μ ε hε e he g ρ z]

/-- The accepted LLFP-Q2-001 reduced operator is the occupation operator of its fixed-N matrix:
both are the same sum of rank-one operators over the same occupation vectors. -/
theorem intrinsicFixedNReducedOperator_eq_occupationOperator {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N) :
    intrinsicFixedNReducedOperator μ e he N ψ =
      occupationOperator μ e he fixedNAllOccupation (fixedNReducedMatrix μ e he N ψ) := by
  unfold intrinsicFixedNReducedOperator occupationOperator matrixOperator
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [intrinsicAllOccupationBasis_apply, intrinsicFixedNOccupationVector,
    intrinsicAllOccupationVector, fixedNAllOccupation, InnerProductSpace.rankOne_def]

/-- The Q2-003 occupation trace of the physical reduced density is one. -/
theorem intrinsicFixedNReducedOperator_occupationTrace_one {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    intrinsicOccupationTraceENN μ e he (intrinsicFixedNReducedOperator μ e he N ψ) = 1 := by
  obtain ⟨hρ, htr⟩ := fixedNReducedMatrix_density μ e he N ψ hψ
  have hnonneg : ∀ c, 0 ≤ (fixedNReducedMatrix μ e he N ψ c c).re := fun c =>
    (Complex.nonneg_iff.mp (hρ.diag_nonneg (i := c))).1
  have hsum : ∑ c, (fixedNReducedMatrix μ e he N ψ c c).re = 1 := by
    have h := congrArg Complex.re htr
    simpa only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.one_re] using h
  rw [intrinsicFixedNReducedOperator_eq_occupationOperator,
    intrinsicOccupationTraceENN_occupationOperator μ e he fixedNAllOccupation
      fixedNAllOccupation_injective, ← ENNReal.ofReal_sum_of_nonneg fun c _ => hnonneg c, hsum,
    ENNReal.ofReal_one]

/-- The Q2-003 intrinsic Husimi measure of the physical reduced density is a probability. -/
theorem llfpQ2007_husimi_isProbability {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (intrinsicPositiveHusimiMeasure μ e ε
      (intrinsicFixedNReducedOperator μ e he N ψ)) :=
  (intrinsicPositiveHusimi_probability μ e he ε hε _
    (intrinsicFixedNReducedOperator_isPositive μ e he N ψ)
    (intrinsicFixedNReducedOperator_occupationTrace_one μ e he N ψ hψ)).2.2

/-- Exact Husimi radial moments of the physical reduced density, for every radial order `r`:
`∫ ‖z‖^(2r) dη = ε^r Tr[ρ_d (N_d+d)(N_d+d+1)⋯(N_d+d+r-1)]`, with `‖z‖^2 = ∑ j, ‖z j‖^2`. -/
theorem llfpQ2007_husimi_radial_moment {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (hψ : ‖ψ‖ = 1) (r : ℕ) :
    (∫ z : Fin d → ℂ, (∑ j, ‖z j‖ ^ 2) ^ r ∂(intrinsicPositiveHusimiMeasure μ e ε
      (intrinsicFixedNReducedOperator μ e he N ψ))) =
      ε ^ r * (Matrix.trace (fixedNReducedMatrix μ e he N ψ * radialFactor N d r)).re := by
  obtain ⟨hρ, _⟩ := fixedNReducedMatrix_density μ e he N ψ hψ
  rw [intrinsicFixedNReducedOperator_eq_occupationOperator, occupationOperator_husimi_eq μ ε hε e he,
    finiteOccupationHusimiMeasure_radial_moment ε hε _ fixedNAllOccupation_matrix_injective _ hρ r,
    radialFactor_eq_diagonal, trace_mul_diagonal_eq, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [fixedNAllOccupation_snd, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    mul_zero, sub_zero]
  ring

/-- The fixed-number radial bound for the Husimi law of the physical reduced density:
`∫ ‖z‖^(2r) dη ≤ (ε (N+d+r-1))^r` for `d ≥ 1`. -/
theorem llfpQ2007_husimi_radial_bound {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (hψ : ‖ψ‖ = 1) (hd : 1 ≤ d) (r : ℕ) :
    (∫ z : Fin d → ℂ, (∑ j, ‖z j‖ ^ 2) ^ r ∂(intrinsicPositiveHusimiMeasure μ e ε
      (intrinsicFixedNReducedOperator μ e he N ψ))) ≤
      (ε * ((N + d + r - 1 : ℕ) : ℝ)) ^ r := by
  obtain ⟨hρ, htr⟩ := fixedNReducedMatrix_density μ e he N ψ hψ
  rw [intrinsicFixedNReducedOperator_eq_occupationOperator, occupationOperator_husimi_eq μ ε hε e he]
  exact finiteOccupationHusimiMeasure_radial_bound ε hε _ fixedNAllOccupation_matrix_injective _
    hρ htr N r hd (fun a => fixedNModeOccupation_sum_le a)

/-- The zeroth radial moment is one: the Husimi law of `ρ_d` is normalized. -/
theorem llfpQ2007_husimi_zero_moment {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (hψ : ‖ψ‖ = 1) :
    (∫ z : Fin d → ℂ, (∑ j, ‖z j‖ ^ 2) ^ 0 ∂(intrinsicPositiveHusimiMeasure μ e ε
      (intrinsicFixedNReducedOperator μ e he N ψ))) = 1 := by
  obtain ⟨_, htr⟩ := fixedNReducedMatrix_density μ e he N ψ hψ
  rw [llfpQ2007_husimi_radial_moment μ ε hε e he N ψ hψ 0, radialFactor_zero]
  simp [htr]

omit [SigmaFinite μ] [IsFiniteMeasure μ] in
/-- The orthonormal mode frame of an arbitrary finite-dimensional spatial subspace, exactly the
frame whose intrinsic Fock space carries the accepted LLFP-Q2-001 reduced operator. -/
theorem finiteSubspaceModeFrame_orthonormal_of (P : Submodule ℂ (Lp ℂ 2 μ))
    [FiniteDimensional ℂ P] : Orthonormal ℂ (finiteSubspaceModeFrame μ P) :=
  (P.subtypeₗᵢ.orthonormal_comp_iff).mpr (stdOrthonormalBasis ℂ P).orthonormal

/-- Subspace form of the exact moment identity, for the accepted LLFP-Q2-001 operator
`finiteSubspaceReducedOperator` on an arbitrary finite-dimensional spatial subspace `P`, with mode
count `d = dim P`. -/
theorem llfpQ2007_subspace_radial_moment (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P]
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) (r : ℕ) :
    (∫ z : Fin (Module.finrank ℂ P) → ℂ, (∑ j, ‖z j‖ ^ 2) ^ r ∂(intrinsicPositiveHusimiMeasure μ
      (finiteSubspaceModeFrame μ P) ε (finiteSubspaceReducedOperator μ P N ψ))) =
      ε ^ r * (Matrix.trace (fixedNReducedMatrix μ (finiteSubspaceModeFrame μ P)
        (finiteSubspaceModeFrame_orthonormal_of μ P) N ψ *
          radialFactor N (Module.finrank ℂ P) r)).re :=
  llfpQ2007_husimi_radial_moment μ ε hε _ (finiteSubspaceModeFrame_orthonormal_of μ P) N ψ hψ r

/-- Subspace form of the fixed-number radial bound, for `dim P ≥ 1`. -/
theorem llfpQ2007_subspace_radial_bound (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P]
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1)
    (hd : 1 ≤ Module.finrank ℂ P) (r : ℕ) :
    (∫ z : Fin (Module.finrank ℂ P) → ℂ, (∑ j, ‖z j‖ ^ 2) ^ r ∂(intrinsicPositiveHusimiMeasure μ
      (finiteSubspaceModeFrame μ P) ε (finiteSubspaceReducedOperator μ P N ψ))) ≤
      (ε * ((N + Module.finrank ℂ P + r - 1 : ℕ) : ℝ)) ^ r :=
  llfpQ2007_husimi_radial_bound μ ε hε _ (finiteSubspaceModeFrame_orthonormal_of μ P) N ψ hψ hd r

/-- Subspace form of the zeroth moment: the Husimi law of the subspace reduced state is normalized. -/
theorem llfpQ2007_subspace_zero_moment (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P]
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    (∫ z : Fin (Module.finrank ℂ P) → ℂ, (∑ j, ‖z j‖ ^ 2) ^ 0 ∂(intrinsicPositiveHusimiMeasure μ
      (finiteSubspaceModeFrame μ P) ε (finiteSubspaceReducedOperator μ P N ψ))) = 1 :=
  llfpQ2007_husimi_zero_moment μ ε hε _ (finiteSubspaceModeFrame_orthonormal_of μ P) N ψ hψ

/-- Subspace form of the probability normalization. -/
theorem llfpQ2007_subspace_isProbability (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P]
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (intrinsicPositiveHusimiMeasure μ (finiteSubspaceModeFrame μ P) ε
      (finiteSubspaceReducedOperator μ P N ψ)) :=
  llfpQ2007_husimi_isProbability μ ε hε _ (finiteSubspaceModeFrame_orthonormal_of μ P) N ψ hψ

end LiebLiniger.FixedPeriod.Quantum
