import LiebLiniger.FixedPeriod.Quantum.IntrinsicNestedFockTensor
import LiebLiniger.FixedPeriod.Quantum.IntrinsicPositiveHusimi

/-! Literal positive rank-one partial-trace tests and earned trace preservation
on actual all-sector spatial Fock. This predicate is used only with EXPLICIT
positive operators; its ENNReal clamps do not imply positivity. Equivalence to
all bounded observable trace duality remains a separate proof obligation.
No coherent vectors, Husimi density, integral or marginal appears in it.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Operator partial-trace quadratic tests on every actual kept Fock vector.
Within explicit positive operators these are the usual positive rank-one
trace tests. No probability, fiber identity or measure-map premise is hidden. -/
def intrinsicPositivePartialTrace {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (rhoE : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (rhoD : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) →L[ℂ]
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) : Prop :=
  ∀ x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E),
    ENNReal.ofReal (inner ℂ x (rhoD x)).re =
      ∑' gamma : AllModeOccupation k, ENNReal.ofReal
        (inner ℂ
          ((intrinsicNestedFockTensorEquiv μ E hE).symm
            ((x ⊗ₜ[ℂ] intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
              (nestedAddedFrame_orthonormal μ E hE) gamma :
              IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
                IntrinsicFiniteModeFock μ (nestedAddedFrame μ E)) :
                IntrinsicNestedFockTensorSpace μ E))
          (rhoE ((intrinsicNestedFockTensorEquiv μ E hE).symm
            ((x ⊗ₜ[ℂ] intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
              (nestedAddedFrame_orthonormal μ E hE) gamma :
              IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
                IntrinsicFiniteModeFock μ (nestedAddedFrame μ E)) :
                IntrinsicNestedFockTensorSpace μ E)))).re

/-- Pure nonnegative trace reindexing; no Hilbert structure is normalized here. -/
private theorem q2003_trace_tsum_reindex {ι κ ν : Type*} (e : ι ≃ κ × ν)
    (f : ι → ℝ≥0∞) (g : κ → ℝ≥0∞)
    (h : ∀ a, g a = ∑' c, f (e.symm (a,c))) :
    (∑' a, g a) = ∑' i, f i := by
  calc
    _ = ∑' a : κ, ∑' c : ν, f (e.symm (a,c)) := tsum_congr h
    _ = ∑' p : κ × ν, f (e.symm p) := ENNReal.tsum_prod.symm
    _ = _ := e.symm.tsum_eq f

/-- Trace preservation is earned, including infinite positive trace. Literal
occupation splitting and nonnegative Tonelli suffice; traceD=traceE is never
an input. Positivity remains explicit on BOTH operators. -/
theorem intrinsicPositivePartialTrace_trace {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (rhoE : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrhoE : rhoE.IsPositive)
    (rhoD : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) →L[ℂ]
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (hrhoD : rhoD.IsPositive)
    (hpartial : intrinsicPositivePartialTrace μ E hE rhoE rhoD) :
    intrinsicOccupationTraceENN μ (nestedKeptFrame μ E)
      (nestedKeptFrame_orthonormal μ E hE) rhoD =
      intrinsicOccupationTraceENN μ E hE rhoE := by
  let bD := intrinsicAllOccupationBasis μ (nestedKeptFrame μ E)
    (nestedKeptFrame_orthonormal μ E hE)
  let bC := intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
    (nestedAddedFrame_orthonormal μ E hE)
  let bE := intrinsicAllOccupationBasis μ E hE
  let U := intrinsicNestedFockTensorEquiv μ E hE
  let lift : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) →
      AllModeOccupation k → IntrinsicFiniteModeFock μ E := fun x c =>
    U.symm ((x ⊗ₜ[ℂ] bC c :
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
        IntrinsicFiniteModeFock μ (nestedAddedFrame μ E)) :
          IntrinsicNestedFockTensorSpace μ E)
  have hinverse (a : AllModeOccupation d) (c : AllModeOccupation k) :
      lift (bD a) c = bE ((allModeOccupationSplitEquiv d k).symm (a,c)) := by
    exact U.symm_apply_eq.mpr
      (intrinsicNestedFockTensorEquiv_occupation μ E hE a c).symm
  have hdiag (a : AllModeOccupation d) :
      ENNReal.ofReal (inner ℂ (bD a) (rhoD (bD a))).re =
        ∑' c : AllModeOccupation k, ENNReal.ofReal
          (inner ℂ (bE ((allModeOccupationSplitEquiv d k).symm (a,c)))
            (rhoE (bE ((allModeOccupationSplitEquiv d k).symm (a,c))))).re := by
    calc
      _ = ∑' c : AllModeOccupation k, ENNReal.ofReal
          (inner ℂ (lift (bD a) c) (rhoE (lift (bD a) c))).re := hpartial (bD a)
      _ = _ := tsum_congr fun c => congrArg
        (fun y : IntrinsicFiniteModeFock μ E => ENNReal.ofReal (inner ℂ y (rhoE y)).re)
        (hinverse a c)
  exact q2003_trace_tsum_reindex (allModeOccupationSplitEquiv d k)
    (fun a => ENNReal.ofReal (inner ℂ (bE a) (rhoE (bE a))).re)
    (fun a => ENNReal.ofReal (inner ℂ (bD a) (rhoD (bD a))).re) hdiag

end LiebLiniger.FixedPeriod.Quantum
end
