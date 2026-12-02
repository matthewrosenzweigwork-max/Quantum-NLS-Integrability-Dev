import LiebLiniger.FixedPeriod.Quantum.IntrinsicPositiveHusimi

/-! LLFP-Q2-007, operator layer. A finite occupation matrix `ρ` indexed by occupations
`g c` of an occupation family `b` is placed on a Hilbert space as the operator with matrix
`ρ` in that family: `T x = ∑ c c', ρ c c' ⟪b (g c'), x⟫ b (g c)`. The algebra is proved for an
arbitrary Hilbert space first (no orthonormality is needed for positivity); it is then
instantiated on the actual intrinsic finite-mode Fock space with its occupation basis.
Positivity is proved from `ρ.PosSemidef`. The occupation trace of the operator is the sum of the
diagonal entries when the occupation labelling is injective; no Husimi identity is assumed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ComplexOrder
-- Orthonormality of occupation families is stated with decidable occupation labels.
open scoped Classical
namespace LiebLiniger.FixedPeriod.Quantum

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator with matrix `ρ` in the family `b` along the occupation map `g`. -/
def matrixOperator {κ ι : Type*} [Fintype ι] (b : κ → H) (g : ι → κ) (ρ : Matrix ι ι ℂ) :
    H →L[ℂ] H :=
  ∑ c, ∑ c', ρ c c' • ((innerSL ℂ (b (g c'))).smulRight (b (g c)))

theorem matrixOperator_apply {κ ι : Type*} [Fintype ι] (b : κ → H) (g : ι → κ)
    (ρ : Matrix ι ι ℂ) (x : H) :
    matrixOperator b g ρ x =
      ∑ c, ∑ c', (ρ c c' * inner ℂ (b (g c')) x) • b (g c) := by
  simp only [matrixOperator, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

/-- Quadratic form of the matrix operator in the actual family coefficients. -/
theorem matrixOperator_inner {κ ι : Type*} [Fintype ι] (b : κ → H) (g : ι → κ)
    (ρ : Matrix ι ι ℂ) (x : H) :
    inner ℂ x (matrixOperator b g ρ x) =
      ∑ c, ∑ c', ρ c c' * (inner ℂ (b (g c')) x * conj (inner ℂ (b (g c)) x)) := by
  rw [matrixOperator_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro c' _
  rw [inner_smul_right, ← inner_conj_symm x (b (g c))]
  ring

/-- A positive semidefinite matrix gives a positive operator in any such family. -/
theorem matrixOperator_isPositive {κ ι : Type*} [Fintype ι] (b : κ → H) (g : ι → κ)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) : (matrixOperator b g ρ).IsPositive := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ
  have hentry : ∀ c c', ρ c c' = ∑ i, v i c * conj (v i c') := by
    intro c c'
    rw [hv, Matrix.sum_apply]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def]
  have hR : matrixOperator b g ρ = ∑ i : Fin m,
      InnerProductSpace.rankOne ℂ (∑ c, v i c • b (g c)) (∑ c, v i c • b (g c)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [matrixOperator_apply, _root_.sum_apply]
    refine (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ =>
      congrArg (fun a => (a * inner ℂ (b (g c')) x) • b (g c)) (hentry c c')).trans ?_
    refine Eq.trans ?_
      (Finset.sum_congr rfl fun i _ => (InnerProductSpace.rankOne_apply _ _ _).symm)
    simp only [Finset.sum_mul, Finset.sum_smul, sum_inner, inner_smul_left, Finset.smul_sum,
      smul_smul]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => enter [2, i]; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ =>
      Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ring
  rw [hR]
  exact ContinuousLinearMap.isPositive_sum _ fun i _ => InnerProductSpace.isPositive_rankOne_self _

end Generic

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The occupation operator on the all-sector intrinsic Fock space, in its actual occupation
Hilbert basis. -/
abbrev occupationOperator {ι : Type*} [Fintype ι] {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (g : ι → AllModeOccupation d) (ρ : Matrix ι ι ℂ) :
    IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e :=
  matrixOperator (intrinsicAllOccupationBasis μ e he) g ρ

/-- A positive semidefinite occupation matrix gives a positive operator on the Fock space. -/
theorem occupationOperator_isPositive {ι : Type*} [Fintype ι] {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (g : ι → AllModeOccupation d) (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) : (occupationOperator μ e he g ρ).IsPositive :=
  matrixOperator_isPositive _ g ρ hρ

/-- Orthonormality of the all-sector occupation basis, as a Kronecker delta on labels. -/
theorem occupationBasis_inner_ite {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (a a' : AllModeOccupation d) :
    inner ℂ (intrinsicAllOccupationBasis μ e he a) (intrinsicAllOccupationBasis μ e he a') =
      if a = a' then 1 else 0 :=
  orthonormal_iff_ite.mp (intrinsicAllOccupationBasis μ e he).orthonormal a a'

/-- The diagonal occupation value of the occupation operator, on a labelled occupation. -/
theorem occupationOperator_inner_basis_of_injective {ι : Type*} [Fintype ι] {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (g : ι → AllModeOccupation d)
    (hg : Function.Injective g) (ρ : Matrix ι ι ℂ) (c₀ : ι) :
    inner ℂ (intrinsicAllOccupationBasis μ e he (g c₀))
        (occupationOperator μ e he g ρ (intrinsicAllOccupationBasis μ e he (g c₀))) =
      ρ c₀ c₀ := by
  rw [matrixOperator_inner]
  simp only [occupationBasis_inner_ite μ e he]
  simp [hg.eq_iff]

/-- The occupation operator vanishes on basis vectors outside the labelled occupations. -/
theorem occupationOperator_inner_basis_eq_zero {ι : Type*} [Fintype ι] {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (g : ι → AllModeOccupation d)
    (ρ : Matrix ι ι ℂ) (a : AllModeOccupation d) (hnot : a ∉ Set.range g) :
    inner ℂ (intrinsicAllOccupationBasis μ e he a)
        (occupationOperator μ e he g ρ (intrinsicAllOccupationBasis μ e he a)) = 0 := by
  rw [matrixOperator_inner]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ => ?_
  have h0 : inner ℂ (intrinsicAllOccupationBasis μ e he (g c'))
      (intrinsicAllOccupationBasis μ e he a) = 0 := by
    have hne : g c' ≠ a := fun h => hnot ⟨c', h⟩
    rw [occupationBasis_inner_ite μ e he]
    simp [hne]
  rw [h0, zero_mul, mul_zero]

/-- The ENN occupation trace of the occupation operator is the trace of its matrix. -/
theorem intrinsicOccupationTraceENN_occupationOperator {ι : Type*} [Fintype ι] {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (g : ι → AllModeOccupation d)
    (hg : Function.Injective g) (ρ : Matrix ι ι ℂ) :
    intrinsicOccupationTraceENN μ e he (occupationOperator μ e he g ρ) =
      ∑ c, ENNReal.ofReal (ρ c c).re := by
  unfold intrinsicOccupationTraceENN
  have hsupp : Function.support (fun a : AllModeOccupation d =>
      ENNReal.ofReal (inner ℂ (intrinsicAllOccupationBasis μ e he a)
        (occupationOperator μ e he g ρ (intrinsicAllOccupationBasis μ e he a))).re) ⊆
      Set.range g := by
    intro a ha
    by_contra hnot
    apply ha
    simp only [occupationOperator_inner_basis_eq_zero μ e he g ρ a hnot, Complex.zero_re,
      ENNReal.ofReal_zero]
  rw [← hg.tsum_eq hsupp, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [occupationOperator_inner_basis_of_injective μ e he g hg ρ c]

end LiebLiniger.FixedPeriod.Quantum
