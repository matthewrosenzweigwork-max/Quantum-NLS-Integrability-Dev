import LiebLiniger.FixedPeriod.Quantum.IntrinsicModeReducedTrace
import LiebLiniger.FixedPeriod.Quantum.CoefficientHusimiContraction
import Mathlib.Analysis.InnerProductSpace.Positive

 


noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
private theorem supported_positive_of_real_quadratic {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (f : E → ℝ) (hf : ∀ v, 0 ≤ f v)
    (hq : ∀ v, inner ℂ v (T v) = (f v : ℂ)) : T.IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex T).mpr
  intro v
  have hrev : inner ℂ (T v) v = (f v : ℂ) :=
    (inner_conj_symm (𝕜 := ℂ) (T v) v).symm.trans
      ((congrArg conj (hq v)).trans (Complex.conj_ofReal (f v)))
  rw [hrev]
  change (f v : ℂ) = (f v : ℂ) ∧ 0 ≤ f v
  exact ⟨rfl, hf v⟩

private theorem supported_trace_comp_rankOne {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →L[ℂ] E) (u v : E) :
    (T.comp (InnerProductSpace.rankOne ℂ u v)).toLinearMap.trace ℂ E =
      inner ℂ v (T u) := by
  rw [InnerProductSpace.comp_rankOne, InnerProductSpace.trace_rankOne]

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Every actual intrinsic Fock vector tests the genuine complement contraction
of original psi. This proves operator positivity, not only matrix positivity. -/
theorem intrinsicFixedNReducedOperator_quadratic {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (v : IntrinsicFiniteModeFock μ e) :
    inner ℂ v (intrinsicFixedNReducedOperator μ e he N ψ v) =
      ((‖∑ a : FixedNModeOccupationIndex N d,
        conj (inner ℂ (intrinsicFixedNOccupationVector μ e he N a) v) •
          fixedNEnvironmentCoefficient μ e he N ψ a‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have hq := coefficientReducedMatrix_quadratic
    (fixedNEnvironmentCoefficient μ e he N ψ)
    (fun a => inner ℂ (intrinsicFixedNOccupationVector μ e he N a) v)
  refine Eq.trans ?_ hq
  unfold intrinsicFixedNReducedOperator
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    inner_sum, inner_smul_right, InnerProductSpace.rankOne_apply]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [← inner_conj_symm (𝕜 := ℂ) v (intrinsicFixedNOccupationVector μ e he N a)]
  rfl

/-- The ACTUAL intrinsic PH-Fock CLM is positive. Symmetry and nonnegative
quadratic form are earned from actual complement coefficients. -/
theorem intrinsicFixedNReducedOperator_isPositive {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N) :
    (intrinsicFixedNReducedOperator μ e he N ψ).IsPositive := by
  let f : IntrinsicFiniteModeFock μ e → ℝ := fun v =>
    ‖∑ a : FixedNModeOccupationIndex N d,
      conj (inner ℂ (intrinsicFixedNOccupationVector μ e he N a) v) •
        fixedNEnvironmentCoefficient μ e he N ψ a‖ ^ 2
  exact supported_positive_of_real_quadratic (intrinsicFixedNReducedOperator μ e he N ψ)
    f (fun v => sq_nonneg _) (fun v => intrinsicFixedNReducedOperator_quadratic μ e he N ψ v)

/-- It annihilates the ENTIRE orthogonal complement of its actual spatial
support, not merely unlisted occupation basis vectors. -/
theorem intrinsicFixedNReducedOperator_zero_on_orthogonal {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (v : IntrinsicFiniteModeFock μ e)
    (hv : v ∈ (intrinsicFixedNOccupationSupport μ e he N)ᗮ) :
    intrinsicFixedNReducedOperator μ e he N ψ v = 0 := by
  classical
  have hinner (b : FixedNModeOccupationIndex N d) :
      inner ℂ (intrinsicFixedNOccupationVector μ e he N b) v = 0 :=
    (intrinsicFixedNOccupationSupport μ e he N).inner_right_of_mem_orthogonal
      (intrinsicFixedNOccupationVector_mem_support μ e he N b) hv
  unfold intrinsicFixedNReducedOperator
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    InnerProductSpace.rankOne_apply, hinner, zero_smul, smul_zero,
    Finset.sum_const_zero]

/-- The restriction to the actual finite spatial support is itself positive. -/
theorem intrinsicFixedNReducedOnSupport_isPositive {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N) :
    (intrinsicFixedNReducedOnSupport μ e he N ψ).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro v
  have hp := (ContinuousLinearMap.isPositive_iff_complex _).mp
    (intrinsicFixedNReducedOperator_isPositive μ e he N ψ) (v : IntrinsicFiniteModeFock μ e)
  exact hp

/-- Supported intrinsic finite-rank partial trace is uniquely determined by
ALL independently constructed original physical mode-observable expectations.
The actual reduced operator already satisfies this duality unconditionally
in physicalFixedNModeObservable_intrinsic_reduced_trace. The premise here
concerns only a competing supported operator, for uniqueness. -/
theorem intrinsicFixedNReducedOnSupport_unique {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (S : intrinsicFixedNOccupationSupport μ e he N →L[ℂ]
      intrinsicFixedNOccupationSupport μ e he N)
    (hS : ∀ A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e,
      inner ℂ ψ (physicalFixedNModeObservable μ e N A ψ) =
        (S.comp (intrinsicFixedNSupportedObservable μ e he N A)).toLinearMap.trace ℂ
          (intrinsicFixedNOccupationSupport μ e he N)) :
    S = intrinsicFixedNReducedOnSupport μ e he N ψ := by
  classical
  let b := intrinsicFixedNOccupationSupportBasis μ e he N
  let K := intrinsicFixedNOccupationSupport μ e he N
  have hentry (a c : FixedNModeOccupationIndex N d) :
      inner ℂ (b a) (S (b c)) =
        inner ℂ (b a) (intrinsicFixedNReducedOnSupport μ e he N ψ (b c)) := by
    let T := InnerProductSpace.rankOne ℂ (b c) (b a)
    let A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e :=
      K.subtypeL.comp (T.comp K.orthogonalProjectionOnto)
    have hc : intrinsicFixedNSupportedObservable μ e he N A = T := by
      apply ContinuousLinearMap.ext
      intro v
      change K.orthogonalProjectionOnto
        (K.subtypeL (T (K.orthogonalProjectionOnto (v : IntrinsicFiniteModeFock μ e)))) = T v
      simp only [Submodule.subtypeL_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    let R : K →L[ℂ] K := intrinsicFixedNReducedOnSupport μ e he N ψ
    have h := (hS A).symm.trans
      (physicalFixedNModeObservable_intrinsic_reduced_trace μ e he N ψ A)
    have htrace : (S.comp T).toLinearMap.trace ℂ K = (R.comp T).toLinearMap.trace ℂ K := by
      calc
        _ = (S.comp (intrinsicFixedNSupportedObservable μ e he N A)).toLinearMap.trace ℂ K :=
          congrArg (fun U : K →L[ℂ] K => (S.comp U).toLinearMap.trace ℂ K) hc.symm
        _ = (R.comp (intrinsicFixedNSupportedObservable μ e he N A)).toLinearMap.trace ℂ K := h
        _ = _ := congrArg (fun U : K →L[ℂ] K => (R.comp U).toLinearMap.trace ℂ K) hc
    exact (supported_trace_comp_rankOne S (b c) (b a)).symm.trans
      (htrace.trans (supported_trace_comp_rankOne R (b c) (b a)))
  have hmaps : S.toLinearMap = (intrinsicFixedNReducedOnSupport μ e he N ψ).toLinearMap := by
    apply b.toBasis.ext
    intro c
    apply b.repr.injective
    ext a
    have hbc : b.toBasis c = b c := congrFun b.coe_toBasis c
    calc
      (b.repr (S.toLinearMap (b.toBasis c))).ofLp a =
          inner ℂ (b a) (S (b.toBasis c)) := b.repr_apply_apply _ _
      _ = inner ℂ (b a) (S (b c)) :=
        congrArg (fun v : K => inner ℂ (b a) (S v)) hbc
      _ = inner ℂ (b a) (intrinsicFixedNReducedOnSupport μ e he N ψ (b c)) := hentry a c
      _ = inner ℂ (b a) (intrinsicFixedNReducedOnSupport μ e he N ψ (b.toBasis c)) :=
        congrArg (fun v : K => inner ℂ (b a) (intrinsicFixedNReducedOnSupport μ e he N ψ v)) hbc.symm
      _ = (b.repr ((intrinsicFixedNReducedOnSupport μ e he N ψ).toLinearMap
          (b.toBasis c))).ofLp a := (b.repr_apply_apply _ _).symm
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun T : K →ₗ[ℂ] K => T v) hmaps

end LiebLiniger.FixedPeriod.Quantum
