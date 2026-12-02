import LiebLiniger.FixedPeriod.Quantum.PhysicalModeObservables
import Mathlib.Analysis.InnerProductSpace.Trace

 



noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
private theorem supported_rankOne_matrix_pairing {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ι → E) (hv : Orthonormal ℂ v) (R : Matrix ι ι ℂ) (a b : ι) :
    inner ℂ (v a) ((∑ i : ι, ∑ j : ι,
      R i j • InnerProductSpace.rankOne ℂ (v i) (v j)) (v b)) = R a b := by
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right,
    orthonormal_iff_ite.mp hv]
  simp

private theorem supported_trace_comp_matrix {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) (T U : E →L[ℂ] E) :
    (T.comp U).toLinearMap.trace ℂ E = Matrix.trace
      (Matrix.of (fun i j => inner ℂ (b i) (T (b j))) *
        Matrix.of (fun i j => inner ℂ (b i) (U (b j)))) := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ b]
  change (∑ a : ι, inner ℂ (b a) (T (U (b a)))) =
    ∑ a : ι, ∑ j : ι, inner ℂ (b a) (T (b j)) * inner ℂ (b j) (U (b a))
  apply Finset.sum_congr rfl
  intro a ha
  have hU : U (b a) = ∑ j : ι, inner ℂ (b j) (U (b a)) • b j :=
    (b.sum_repr' (U (b a))).symm
  calc
    _ = inner ℂ (b a) (T (∑ j : ι, inner ℂ (b j) (U (b a)) • b j)) :=
      congrArg (fun z : E => inner ℂ (b a) (T z)) hU
    _ = ∑ j : ι, inner ℂ (b j) (U (b a)) * inner ℂ (b a) (T (b j)) := by
      rw [map_sum, inner_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul, inner_smul_right]
    _ = _ := Finset.sum_congr rfl (fun j hj => mul_comm _ _)

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The intrinsic spatial occupations are genuinely orthonormal in Fock(PH). -/
theorem intrinsicFixedNOccupationVector_orthonormal {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) :
    Orthonormal ℂ (intrinsicFixedNOccupationVector μ e he N) := by
  classical
  apply orthonormal_iff_ite.mpr
  rintro ⟨m, α⟩ ⟨n, β⟩
  by_cases hmn : m = n
  · subst n
    rw [intrinsicFixedNOccupationVector, intrinsicFixedNOccupationVector,
      lp.inner_single_left, lp.single_apply_self]
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using
      orthonormal_iff_ite.mp (modeFactorOccupationBasis (n := m.val) μ e he).orthonormal α β
  · have hv : m.val ≠ n.val := fun h => hmn (Fin.ext h)
    have hab : (⟨m, α⟩ : FixedNModeOccupationIndex N d) ≠ ⟨n, β⟩ :=
      fun h => hmn (congrArg Sigma.fst h)
    rw [if_neg hab, intrinsicFixedNOccupationVector, intrinsicFixedNOccupationVector,
      lp.inner_single_left, lp.single_apply_ne 2 n.val _ hv, inner_zero_right]

/-- Actual spatial finite occupation subspace inside the original PH Fock
factor. It contains exactly the finite sectors required by fixed total N. -/
def intrinsicFixedNOccupationSupport {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) : Submodule ℂ (IntrinsicFiniteModeFock μ e) :=
  Submodule.span ℂ (Set.range (intrinsicFixedNOccupationVector μ e he N))

theorem intrinsicFixedNOccupationVector_mem_support {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (a : FixedNModeOccupationIndex N d) :
    intrinsicFixedNOccupationVector μ e he N a ∈ intrinsicFixedNOccupationSupport μ e he N :=
  Submodule.subset_span (Set.mem_range_self a)

/-- The complete actual spatial support basis; finite dimension is EARNED. -/
def intrinsicFixedNOccupationSupportBasis {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) :
    OrthonormalBasis (FixedNModeOccupationIndex N d) ℂ (intrinsicFixedNOccupationSupport μ e he N) := by
  let v : FixedNModeOccupationIndex N d → intrinsicFixedNOccupationSupport μ e he N :=
    fun a => ⟨intrinsicFixedNOccupationVector μ e he N a,
      intrinsicFixedNOccupationVector_mem_support μ e he N a⟩
  have hon : Orthonormal ℂ v := by
    apply ((intrinsicFixedNOccupationSupport μ e he N).subtypeₗᵢ).orthonormal_comp_iff.mp
    exact intrinsicFixedNOccupationVector_orthonormal μ e he N
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff (intrinsicFixedNOccupationSupport μ e he N)
      (fun a => intrinsicFixedNOccupationVector_mem_support μ e he N a)).mpr rfl
  exact OrthonormalBasis.mk hon hspan.ge

theorem intrinsicFixedNOccupationSupportBasis_coe {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (a : FixedNModeOccupationIndex N d) :
    (intrinsicFixedNOccupationSupportBasis μ e he N a : IntrinsicFiniteModeFock μ e) =
      intrinsicFixedNOccupationVector μ e he N a := by
  simp only [intrinsicFixedNOccupationSupportBasis, OrthonormalBasis.coe_mk]

instance intrinsicFixedNOccupationSupport_finiteDimensional {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) :
    FiniteDimensional ℂ (intrinsicFixedNOccupationSupport μ e he N) :=
  (intrinsicFixedNOccupationSupportBasis μ e he N).toBasis.finiteDimensional_of_finite

/-- The actual intrinsic PH-Fock finite-rank reduced operator, zero outside its
actual finite spatial occupation support. The SAME physical Rpsi supplies its
coefficients; it is not an assumed abstract density operator. -/
def intrinsicFixedNReducedOperator {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N) :
    IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e := by
  classical
  exact ∑ a : FixedNModeOccupationIndex N d, ∑ b : FixedNModeOccupationIndex N d,
    fixedNReducedMatrix μ e he N ψ a b •
      InnerProductSpace.rankOne ℂ (intrinsicFixedNOccupationVector μ e he N a)
        (intrinsicFixedNOccupationVector μ e he N b)

theorem intrinsicFixedNReducedOperator_mem_support {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (v : IntrinsicFiniteModeFock μ e) :
    intrinsicFixedNReducedOperator μ e he N ψ v ∈ intrinsicFixedNOccupationSupport μ e he N := by
  classical
  unfold intrinsicFixedNReducedOperator
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    InnerProductSpace.rankOne_apply]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.sum_mem
  intro b hb
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact intrinsicFixedNOccupationVector_mem_support μ e he N a

/-- Restriction of that SAME actual operator to its actual finite spatial
support. Its algebraic trace is legitimate because finite dimension was proved. -/
def intrinsicFixedNReducedOnSupport {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N) :
    intrinsicFixedNOccupationSupport μ e he N →L[ℂ] intrinsicFixedNOccupationSupport μ e he N :=
  ((intrinsicFixedNReducedOperator μ e he N ψ).codRestrict
    (intrinsicFixedNOccupationSupport μ e he N)
    (intrinsicFixedNReducedOperator_mem_support μ e he N ψ)).comp
      (intrinsicFixedNOccupationSupport μ e he N).subtypeL

/-- The intrinsic supported operator has the actual physical matrix entries. -/
theorem intrinsicFixedNReducedOnSupport_pairing {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (a b : FixedNModeOccupationIndex N d) :
    inner ℂ (intrinsicFixedNOccupationSupportBasis μ e he N a)
      (intrinsicFixedNReducedOnSupport μ e he N ψ (intrinsicFixedNOccupationSupportBasis μ e he N b)) =
      fixedNReducedMatrix μ e he N ψ a b := by
  classical
  let v : FixedNModeOccupationIndex N d → IntrinsicFiniteModeFock μ e :=
    intrinsicFixedNOccupationVector μ e he N
  let R : Matrix (FixedNModeOccupationIndex N d) (FixedNModeOccupationIndex N d) ℂ :=
    fixedNReducedMatrix μ e he N ψ
  have ha : (intrinsicFixedNOccupationSupportBasis μ e he N a : IntrinsicFiniteModeFock μ e) = v a :=
    intrinsicFixedNOccupationSupportBasis_coe μ e he N a
  have hb : (intrinsicFixedNOccupationSupportBasis μ e he N b : IntrinsicFiniteModeFock μ e) = v b :=
    intrinsicFixedNOccupationSupportBasis_coe μ e he N b
  have hp := supported_rankOne_matrix_pairing v
    (intrinsicFixedNOccupationVector_orthonormal μ e he N) R a b
  calc
    _ = inner ℂ (v a) (intrinsicFixedNReducedOperator μ e he N ψ (v b)) := by
      change inner ℂ
        (intrinsicFixedNOccupationSupportBasis μ e he N a : IntrinsicFiniteModeFock μ e)
        (intrinsicFixedNReducedOperator μ e he N ψ
          (intrinsicFixedNOccupationSupportBasis μ e he N b : IntrinsicFiniteModeFock μ e)) = _
      exact congrArg₂ (fun x y : IntrinsicFiniteModeFock μ e =>
        inner ℂ x (intrinsicFixedNReducedOperator μ e he N ψ y)) ha hb
    _ = R a b := hp

/-- TRUE operator trace on the finite spatial support equals the already
computed reduced matrix trace. Trace is proved equal, not defined as this sum. -/
theorem intrinsicFixedNReducedOnSupport_trace {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N) :
    (intrinsicFixedNReducedOnSupport μ e he N ψ).toLinearMap.trace ℂ
      (intrinsicFixedNOccupationSupport μ e he N) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let B := intrinsicFixedNOccupationSupportBasis μ e he N
  let T := intrinsicFixedNReducedOnSupport μ e he N ψ
  let R : Matrix (FixedNModeOccupationIndex N d) (FixedNModeOccupationIndex N d) ℂ :=
    fixedNReducedMatrix μ e he N ψ
  have hsum : (∑ a : FixedNModeOccupationIndex N d,
      inner ℂ (B a) (T (B a))) = ∑ a : FixedNModeOccupationIndex N d, R a a :=
    Finset.sum_congr rfl (fun a ha => intrinsicFixedNReducedOnSupport_pairing μ e he N ψ a a)
  calc
    _ = ∑ a : FixedNModeOccupationIndex N d, inner ℂ (B a) (T (B a)) :=
      LinearMap.trace_eq_sum_inner T.toLinearMap B
    _ = Matrix.trace R := hsum
    _ = _ := fixedNReducedMatrix_trace μ e he N ψ

/-- Actual orthogonal compression of an arbitrary bounded intrinsic observable
onto the finite spatial support; count-changing observables are allowed. -/
def intrinsicFixedNSupportedObservable {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ)
    (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) :
    intrinsicFixedNOccupationSupport μ e he N →L[ℂ] intrinsicFixedNOccupationSupport μ e he N :=
  (intrinsicFixedNOccupationSupport μ e he N).orthogonalProjectionOnto.comp
    (A.comp (intrinsicFixedNOccupationSupport μ e he N).subtypeL)

theorem intrinsicFixedNSupportedObservable_pairing {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (a b : FixedNModeOccupationIndex N d) :
    inner ℂ (intrinsicFixedNOccupationSupportBasis μ e he N a)
      (intrinsicFixedNSupportedObservable μ e he N A (intrinsicFixedNOccupationSupportBasis μ e he N b)) =
      intrinsicModeObservableMatrix μ e he N A a b := by
  let S := intrinsicFixedNOccupationSupport μ e he N
  let ba : S := intrinsicFixedNOccupationSupportBasis μ e he N a
  let bb : S := intrinsicFixedNOccupationSupportBasis μ e he N b
  have hproj : inner ℂ ba (S.orthogonalProjectionOnto (A (bb : IntrinsicFiniteModeFock μ e))) =
      inner ℂ (ba : IntrinsicFiniteModeFock μ e) (A (bb : IntrinsicFiniteModeFock μ e)) :=
    S.inner_orthogonalProjectionOnto_eq_of_mem_left ba _
  have ha : (ba : IntrinsicFiniteModeFock μ e) = intrinsicFixedNOccupationVector μ e he N a :=
    intrinsicFixedNOccupationSupportBasis_coe μ e he N a
  have hb : (bb : IntrinsicFiniteModeFock μ e) = intrinsicFixedNOccupationVector μ e he N b :=
    intrinsicFixedNOccupationSupportBasis_coe μ e he N b
  calc
    _ = inner ℂ (ba : IntrinsicFiniteModeFock μ e) (A (bb : IntrinsicFiniteModeFock μ e)) := hproj
    _ = _ := congrArg₂ (fun x y : IntrinsicFiniteModeFock μ e => inner ℂ x (A y)) ha hb

/-- Genuine finite-support OPERATOR trace duality, with arbitrary bounded A
on the actual intrinsic PH Fock space. -/
theorem intrinsicFixedNReducedOnSupport_observable_trace {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) :
    ((intrinsicFixedNReducedOnSupport μ e he N ψ).comp
      (intrinsicFixedNSupportedObservable μ e he N A)).toLinearMap.trace ℂ
        (intrinsicFixedNOccupationSupport μ e he N) =
      Matrix.trace (fixedNReducedMatrix μ e he N ψ * intrinsicModeObservableMatrix μ e he N A) := by
  classical
  let B := intrinsicFixedNOccupationSupportBasis μ e he N
  let T := intrinsicFixedNReducedOnSupport μ e he N ψ
  let U := intrinsicFixedNSupportedObservable μ e he N A
  let R : Matrix (FixedNModeOccupationIndex N d) (FixedNModeOccupationIndex N d) ℂ :=
    fixedNReducedMatrix μ e he N ψ
  let M : Matrix (FixedNModeOccupationIndex N d) (FixedNModeOccupationIndex N d) ℂ :=
    intrinsicModeObservableMatrix μ e he N A
  have hT : (fun i j => inner ℂ (B i) (T (B j))) = R := by
    funext i j
    exact intrinsicFixedNReducedOnSupport_pairing μ e he N ψ i j
  have hU : (fun i j => inner ℂ (B i) (U (B j))) = M := by
    funext i j
    exact intrinsicFixedNSupportedObservable_pairing μ e he N A i j
  exact (supported_trace_comp_matrix B T U).trans
    (congrArg₂ (fun R M : Matrix (FixedNModeOccupationIndex N d)
      (FixedNModeOccupationIndex N d) ℂ => Matrix.trace (R * M)) hT hU)

/-- ORIGINAL physical state's arbitrary intrinsic finite-mode observable
expectation equals the TRUE supported operator trace of its actual reduced
operator. No expectation, trace or partial-trace premise is supplied. -/
theorem physicalFixedNModeObservable_intrinsic_reduced_trace {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) :
    inner ℂ ψ (physicalFixedNModeObservable μ e N A ψ) =
      ((intrinsicFixedNReducedOnSupport μ e he N ψ).comp
        (intrinsicFixedNSupportedObservable μ e he N A)).toLinearMap.trace ℂ
          (intrinsicFixedNOccupationSupport μ e he N) := by
  calc
    _ = Matrix.trace (fixedNReducedMatrix μ e he N ψ *
        intrinsicModeObservableMatrix μ e he N A) :=
      physicalFixedNModeObservable_trace μ e he N ψ A
    _ = _ := (intrinsicFixedNReducedOnSupport_observable_trace μ e he N ψ A).symm

end LiebLiniger.FixedPeriod.Quantum
