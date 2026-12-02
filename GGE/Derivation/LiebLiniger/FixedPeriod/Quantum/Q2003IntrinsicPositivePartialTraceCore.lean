import LiebLiniger.FixedPeriod.Quantum.Q2003IntrinsicPositiveTraceSqrt
import LiebLiniger.FixedPeriod.Quantum.IntrinsicNestedFockTensor
import LiebLiniger.FixedPeriod.Quantum.Q2003PositiveNuclearSynthesis
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Actual finite-mode all-sector positive reduced operator: Hilbert tensor
partial-bra columns, finite trace, positive nuclear synthesis. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

/-- Genuine right partial bra, adjoint of the actual bounded insertion x↦x⊗y.
This lives on the COMPLETED Hilbert tensor of arbitrary complete Hilbert factors. -/
def completedTensorRightPartialInner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (y : F) : UniformSpace.Completion (E ⊗[ℂ] F) →L[ℂ] E :=
  ((UniformSpace.Completion.toComplL : (E ⊗[ℂ] F) →L[ℂ]
    UniformSpace.Completion (E ⊗[ℂ] F)).comp ((TensorProduct.mkL ℂ E F).flip y)).adjoint

theorem completedTensorRightPartialInner_inner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x : E) (y : F) (v : UniformSpace.Completion (E ⊗[ℂ] F)) :
    inner ℂ x (completedTensorRightPartialInner (E := E) y v) =
      inner ℂ (((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F)) : UniformSpace.Completion (E ⊗[ℂ] F)) v := by
  exact ContinuousLinearMap.adjoint_inner_right _ x v

/-- Complete tensor Parseval earns the exact right-partial-bra column energy;
there is no finite kept dimension or tail/mode-support restriction. -/
theorem completedTensorRightPartialInner_energy {E F ι κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F)
    (v : UniformSpace.Completion (E ⊗[ℂ] F)) :
    (∑' gamma : κ, ENNReal.ofReal (‖completedTensorRightPartialInner (E := E) (c gamma) v‖ ^ 2)) =
      ENNReal.ofReal (‖v‖ ^ 2) := by
  calc
    _ = ∑' gamma : κ, ∑' a : ι, ENNReal.ofReal
        (‖inner ℂ (b a) (completedTensorRightPartialInner (E := E) (c gamma) v)‖ ^ 2) := by
      apply tsum_congr
      intro gamma
      exact (NlsGge.Pilot.ennreal_tsum_complex_norm_sq_inner_of_hilbertBasis b _).symm
    _ = ∑' a : ι, ∑' gamma : κ, ENNReal.ofReal
        (‖inner ℂ (((b a ⊗ₜ[ℂ] c gamma : E ⊗[ℂ] F)) :
          UniformSpace.Completion (E ⊗[ℂ] F)) v‖ ^ 2) := by
      rw [ENNReal.tsum_comm]
      simp_rw [completedTensorRightPartialInner_inner]
    _ = ∑' p : ι × κ, ENNReal.ofReal
        (‖inner ℂ (completedOccupationTensorBasis b c p) v‖ ^ 2) := by
      rw [ENNReal.tsum_prod']
      simp only [completedOccupationTensorBasis_apply]
    _ = _ := NlsGge.Pilot.ennreal_tsum_complex_norm_sq_inner_of_hilbertBasis
      (completedOccupationTensorBasis b c) v

/-- The complete tensor column calculation over generic Hilbert carriers.
Physical frame and square-root definitions are specialized only once below. -/
private theorem q2003_completed_column_energy {H D C ι κ α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    (bD : HilbertBasis ι ℂ D) (bC : HilbertBasis κ ℂ C)
    (bH : HilbertBasis α ℂ H)
    (U : H ≃ₗᵢ[ℂ] UniformSpace.Completion (D ⊗[ℂ] C)) (S : H →L[ℂ] H) :
    (∑' p : α × κ, ENNReal.ofReal
      (‖completedTensorRightPartialInner (E := D) (bC p.2) (U (S (bH p.1)))‖ ^ 2)) =
      NlsGge.Pilot.complexHilbertSchmidtEnergy S := by
  calc
    _ = ∑' a : α, ∑' c : κ, ENNReal.ofReal
        (‖completedTensorRightPartialInner (E := D) (bC c) (U (S (bH a)))‖ ^ 2) :=
      ENNReal.tsum_prod'
    _ = ∑' a : α, ENNReal.ofReal (‖U (S (bH a))‖ ^ 2) :=
      tsum_congr fun a => completedTensorRightPartialInner_energy bD bC (U (S (bH a)))
    _ = ∑' a : α, ENNReal.ofReal (‖S (bH a)‖ ^ 2) :=
      tsum_congr fun a => congrArg (fun t : ℝ => ENNReal.ofReal (t ^ 2)) (U.norm_map (S (bH a)))
    _ = _ := (NlsGge.Pilot.complexHilbertSchmidtEnergy_eq_basis S bH).symm

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Actual full sqrt-state columns contracted against every actual added
occupation. Neither partialtrace tests nor any Husimi property is a definition input. -/
def intrinsicPartialTraceColumn {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (p : AllModeOccupation (d+k) × AllModeOccupation k) :
    IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) :=
  completedTensorRightPartialInner
    (intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
      (nestedAddedFrame_orthonormal μ E hE) p.2)
    (intrinsicNestedFockTensorEquiv μ E hE
      (q2003PositiveSquareRoot rho (intrinsicAllOccupationBasis μ E hE p.1)))

/-- Literal general positive partial-trace operator, constructed by nuclear
synthesis. Finite trace is proved below before any equality of this sum is used. -/
def intrinsicPositivePartialTraceOperator {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrho : rho.IsPositive) (hfinite : intrinsicOccupationTraceENN μ E hE rho < ⊤) :
    IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) →L[ℂ]
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) :=
  positiveNuclearSynthesis (intrinsicPartialTraceColumn μ E hE rho)

/-- Nonnegative complete tensor Parseval gives exact ORIGINAL full trace
before any finite real summability or partialtrace hypothesis. -/
theorem intrinsicPartialTraceColumn_energy {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrho : rho.IsPositive) :
    (∑' p : AllModeOccupation (d+k) × AllModeOccupation k,
      ENNReal.ofReal (‖intrinsicPartialTraceColumn μ E hE rho p‖ ^ 2)) =
      intrinsicOccupationTraceENN μ E hE rho := by
  let bD := intrinsicAllOccupationBasis μ (nestedKeptFrame μ E)
    (nestedKeptFrame_orthonormal μ E hE)
  let bC := intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
    (nestedAddedFrame_orthonormal μ E hE)
  let bE := intrinsicAllOccupationBasis μ E hE
  let U := intrinsicNestedFockTensorEquiv μ E hE
  have h := q2003_completed_column_energy bD bC bE U (q2003PositiveSquareRoot rho)
  change (∑' p : AllModeOccupation (d+k) × AllModeOccupation k,
      ENNReal.ofReal (‖intrinsicPartialTraceColumn μ E hE rho p‖ ^ 2)) =
        NlsGge.Pilot.complexHilbertSchmidtEnergy (q2003PositiveSquareRoot rho) at h
  exact h.trans (intrinsicOccupationTraceENN_eq_HS_sqrt μ E hE rho hrho).symm

/-- Genuine norm-square summability precedes nuclear synthesis identities. -/
theorem intrinsicPartialTraceColumn_summable {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrho : rho.IsPositive) (hfinite : intrinsicOccupationTraceENN μ E hE rho < ⊤) :
    Summable (fun p => ‖intrinsicPartialTraceColumn μ E hE rho p‖ ^ 2) := by
  have he : (∑' p, ENNReal.ofReal (‖intrinsicPartialTraceColumn μ E hE rho p‖ ^ 2)) ≠ ⊤ := by
    rw [intrinsicPartialTraceColumn_energy μ E hE rho hrho]
    exact hfinite.ne
  have hs := ENNReal.summable_toReal he
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hs

/-- The constructed operator is genuinely positive and has exactly fullrho's
finite positive trace; neither property is supplied as target data. -/
theorem intrinsicPositivePartialTraceOperator_positive_trace {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrho : rho.IsPositive) (hfinite : intrinsicOccupationTraceENN μ E hE rho < ⊤) :
    (intrinsicPositivePartialTraceOperator μ E hE rho hrho hfinite).IsPositive ∧
    intrinsicOccupationTraceENN μ (nestedKeptFrame μ E)
      (nestedKeptFrame_orthonormal μ E hE) (intrinsicPositivePartialTraceOperator μ E hE rho hrho hfinite) =
      intrinsicOccupationTraceENN μ E hE rho := by
  have hs := intrinsicPartialTraceColumn_summable μ E hE rho hrho hfinite
  refine ⟨positiveNuclearSynthesis_isPositive _ hs, ?_⟩
  exact (positiveNuclearSynthesis_traceENN
    (intrinsicAllOccupationBasis μ (nestedKeptFrame μ E)
      (nestedKeptFrame_orthonormal μ E hE)) _ hs).trans
    (intrinsicPartialTraceColumn_energy μ E hE rho hrho)

end LiebLiniger.FixedPeriod.Quantum

end
