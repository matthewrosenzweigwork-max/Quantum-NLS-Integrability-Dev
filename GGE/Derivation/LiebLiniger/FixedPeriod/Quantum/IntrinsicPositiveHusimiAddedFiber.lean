import LiebLiniger.FixedPeriod.Quantum.Q2003PhysicalSqrtCoherence
import LiebLiniger.FixedPeriod.Quantum.IntrinsicNestedFockCoherent
import LiebLiniger.FixedPeriod.Quantum.IntrinsicPositivePartialTrace
import LiebLiniger.FixedPeriod.Quantum.FiniteTensorContraction

/-! Actual arbitrary-positive-state added-mode fiber integration. Every
fixed-kept-vector fiber is measurable by countable nonnegative Parseval;
added coherent resolution and Tonelli precede finite real integration.
No finite particle support, assumed factorization, L1 or marginal law.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

/-- Generic actual partial-bra coefficient identity, including infinite kept
and added Hilbert dimensions. It is proved on the completed tensor itself. -/
theorem completedTensorPartialInner_inner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (x : E) (y : F) (v : UniformSpace.Completion (E ⊗[ℂ] F)) :
    inner ℂ y (completedTensorPartialInner (F := F) x v) =
      inner ℂ (((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F)) : UniformSpace.Completion (E ⊗[ℂ] F)) v := by
  refine UniformSpace.Completion.induction_on v
    (p := fun v => inner ℂ y (completedTensorPartialInner (F := F) x v) =
      inner ℂ (((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F)) : UniformSpace.Completion (E ⊗[ℂ] F)) v)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [UniformSpace.Completion.coe_zero, map_zero, inner_zero_right]
  | tmul a b =>
      rw [completedTensorPartialInner_tmul, inner_smul_right,
        UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
  | add a b ha hb =>
      simp only [UniformSpace.Completion.coe_add, map_add, inner_add_right, ha, hb]

/-- Square-root column Parseval for an arbitrary genuine full Hilbert basis.
All sums are nonnegative extended sums; no finite-trace input is needed. -/
theorem positiveOperator_sqrt_column_quadratic {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (rho : H →L[ℂ] H) (hrho : rho.IsPositive) (x : H) :
    (∑' a : ι, ENNReal.ofReal (‖inner ℂ x (q2003PositiveSquareRoot rho (b a))‖ ^ 2)) =
      ENNReal.ofReal (inner ℂ x (rho x)).re := by
  have hS : (q2003PositiveSquareRoot rho).IsPositive :=
    q2003PositiveSquareRoot_isPositive rho
  have hquad : (inner ℂ x (rho x)).re = ‖q2003PositiveSquareRoot rho x‖ ^ 2 :=
    positiveOperator_sqrt_norm_sq rho hrho x
  rw [hquad,
    ← NlsGge.Pilot.ennreal_tsum_complex_norm_sq_inner_of_hilbertBasis b (q2003PositiveSquareRoot rho x)]
  apply tsum_congr
  intro a
  rw [← hS.inner_left_eq_inner_right, norm_inner_symm]

/-- Partial-bra Parseval for an actual unitary and the actual positive
square root, proved before specializing to the spatial Fock carrier. -/
private theorem q2003_unitary_partial_bra_columns {H E F ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : H ≃ₗᵢ[ℂ] UniformSpace.Completion (E ⊗[ℂ] F))
    (b : HilbertBasis ι ℂ H) (rho : H →L[ℂ] H) (hrho : rho.IsPositive)
    (x : E) (y : F) :
    ENNReal.ofReal (inner ℂ (U.symm (((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F)) :
        UniformSpace.Completion (E ⊗[ℂ] F)))
      (rho (U.symm (((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F)) :
        UniformSpace.Completion (E ⊗[ℂ] F))))).re =
      ∑' a : ι, ENNReal.ofReal
        (‖inner ℂ y (completedTensorPartialInner x (U (q2003PositiveSquareRoot rho (b a))))‖ ^ 2) := by
  rw [← positiveOperator_sqrt_column_quadratic b rho hrho]
  apply tsum_congr
  intro a
  rw [completedTensorPartialInner_inner]
  congr 2
  simpa only [U.apply_symm_apply] using
    congrArg (fun z : ℂ => ‖z‖)
      (U.inner_map_map
        (U.symm (((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F)) : UniformSpace.Completion (E ⊗[ℂ] F)))
        (q2003PositiveSquareRoot rho (b a))).symm

/-- The double Parseval sum for actual unitary partial-bra columns,
including Tonelli reordering, is proved on generic complete Hilbert carriers. -/
private theorem q2003_partial_bra_trace_columns {H E F ι κ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : H ≃ₗᵢ[ℂ] UniformSpace.Completion (E ⊗[ℂ] F))
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ F)
    (rho : H →L[ℂ] H) (hrho : rho.IsPositive) (x : E) :
    (∑' a : ι, ENNReal.ofReal
      (‖completedTensorPartialInner x (U (q2003PositiveSquareRoot rho (b a)))‖ ^ 2)) =
    ∑' j : κ, ENNReal.ofReal
      (inner ℂ (U.symm (((x ⊗ₜ[ℂ] c j : E ⊗[ℂ] F)) :
        UniformSpace.Completion (E ⊗[ℂ] F)))
        (rho (U.symm (((x ⊗ₜ[ℂ] c j : E ⊗[ℂ] F)) :
          UniformSpace.Completion (E ⊗[ℂ] F))))).re := by
  calc
    _ = ∑' a : ι, ∑' j : κ, ENNReal.ofReal
        (‖inner ℂ (c j) (completedTensorPartialInner x
          (U (q2003PositiveSquareRoot rho (b a))))‖ ^ 2) := by
      apply tsum_congr
      intro a
      exact (NlsGge.Pilot.ennreal_tsum_complex_norm_sq_inner_of_hilbertBasis c _).symm
    _ = ∑' j : κ, ∑' a : ι, ENNReal.ofReal
        (‖inner ℂ (c j) (completedTensorPartialInner x
          (U (q2003PositiveSquareRoot rho (b a))))‖ ^ 2) := ENNReal.tsum_comm
    _ = ∑' j : κ, ∑' a : ι, ENNReal.ofReal
        (‖inner ℂ (U.symm (((x ⊗ₜ[ℂ] c j : E ⊗[ℂ] F)) :
          UniformSpace.Completion (E ⊗[ℂ] F))) (q2003PositiveSquareRoot rho (b a))‖ ^ 2) := by
      apply tsum_congr
      intro j
      apply tsum_congr
      intro a
      rw [completedTensorPartialInner_inner]
      congr 2
      simpa only [U.apply_symm_apply] using
        congrArg (fun z : ℂ => ‖z‖)
          (U.inner_map_map
            (U.symm (((x ⊗ₜ[ℂ] c j : E ⊗[ℂ] F)) : UniformSpace.Completion (E ⊗[ℂ] F)))
            (q2003PositiveSquareRoot rho (b a)))
    _ = _ := by
      apply tsum_congr
      intro j
      exact positiveOperator_sqrt_column_quadratic b rho hrho _

/-- Nonnegative Tonelli for a countable collection of actual integrable
columns, established before specializing their physical Hilbert carriers. -/
private theorem q2003_lintegral_integrable_columns {Z ι : Type*}
    [MeasurableSpace Z] [Countable ι] (ν : Measure Z)
    (f : Z → ℝ≥0∞) (g : ι → Z → ℝ)
    (hpoint : ∀ z, f z = ∑' a : ι, ENNReal.ofReal (g a z))
    (hg : ∀ a, Integrable (g a) ν) (hnonneg : ∀ a z, 0 ≤ g a z) :
    (∫⁻ z, f z ∂ν) = ∑' a : ι, ENNReal.ofReal (∫ z, g a z ∂ν) := by
  calc
    _ = ∫⁻ z, ∑' a : ι, ENNReal.ofReal (g a z) ∂ν :=
      lintegral_congr_ae (Eventually.of_forall hpoint)
    _ = ∑' a : ι, ∫⁻ z, ENNReal.ofReal (g a z) ∂ν :=
      lintegral_tsum (fun a => (hg a).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    _ = _ := by
      apply tsum_congr
      intro a
      exact (ofReal_integral_eq_lintegral_ofReal (hg a)
        (Eventually.of_forall (hnonneg a))).symm

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The genuine full operator quadratic form along a tensor with fixed kept
vector and actual added coherent vector. No target property is stored here. -/
def intrinsicAddedQuadraticFiber {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E) (epsilon : ℝ)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (w : Fin k → ℂ) : ℝ :=
  let v := (intrinsicNestedFockTensorEquiv μ E hE).symm
    (((x ⊗ₜ[ℂ] intrinsicScaledCoherentVector μ (nestedAddedFrame μ E) epsilon w :
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
        IntrinsicFiniteModeFock μ (nestedAddedFrame μ E))) : IntrinsicNestedFockTensorSpace μ E)
  (inner ℂ v (rho v)).re

/-- Pointwise true nonnegative column expansion on every fixed kept vector. -/
theorem intrinsicAddedQuadraticFiber_ENN_eq_tsum {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E) (epsilon : ℝ)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrho : rho.IsPositive) (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E))
    (w : Fin k → ℂ) :
    ENNReal.ofReal (intrinsicAddedQuadraticFiber μ E hE epsilon rho x w) =
      ∑' a : AllModeOccupation (d+k), ENNReal.ofReal
        (‖inner ℂ (intrinsicScaledCoherentVector μ (nestedAddedFrame μ E) epsilon w)
          (completedTensorPartialInner x (intrinsicNestedFockTensorEquiv μ E hE
            (q2003PositiveSquareRoot rho (intrinsicAllOccupationBasis μ E hE a))))‖ ^ 2) := by
  unfold intrinsicAddedQuadraticFiber
  exact q2003_unitary_partial_bra_columns (intrinsicNestedFockTensorEquiv μ E hE)
    (intrinsicAllOccupationBasis μ E hE) rho hrho x
    (intrinsicScaledCoherentVector μ (nestedAddedFrame μ E) epsilon w)

/-- Each fiber column is genuinely L1 by the actual added-mode arbitrary-vector
coherent resolution. No ambient finite-dimensional kept-space premise. -/
theorem intrinsicAddedQuadraticFiber_column_integrable {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E))
    (a : AllModeOccupation (d+k)) :
    Integrable (fun w : Fin k → ℂ =>
      ‖inner ℂ (intrinsicScaledCoherentVector μ (nestedAddedFrame μ E) epsilon w)
        (completedTensorPartialInner x (intrinsicNestedFockTensorEquiv μ E hE
          (q2003PositiveSquareRoot rho (intrinsicAllOccupationBasis μ E hE a))))‖ ^ 2) volume :=
  (intrinsicCoherent_resolution μ (nestedAddedFrame μ E)
    (nestedAddedFrame_orthonormal μ E hE) epsilon hepsilon _).1

/-- Extended fiber integral is the genuine partial-trace quadratic diagonal.
Countable measurable columns and nonnegative Tonelli come BEFORE finiteness. -/
theorem intrinsicAddedQuadraticFiber_lintegral {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrho : rho.IsPositive) (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) :
    (∫⁻ w : Fin k → ℂ, ENNReal.ofReal (intrinsicAddedQuadraticFiber μ E hE epsilon rho x w)) =
      ∑' gamma : AllModeOccupation k, ENNReal.ofReal
        (inner ℂ
          ((intrinsicNestedFockTensorEquiv μ E hE).symm
            (((x ⊗ₜ[ℂ] intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
              (nestedAddedFrame_orthonormal μ E hE) gamma :
              IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
                IntrinsicFiniteModeFock μ (nestedAddedFrame μ E))) :
                IntrinsicNestedFockTensorSpace μ E))
          (rho ((intrinsicNestedFockTensorEquiv μ E hE).symm
            (((x ⊗ₜ[ℂ] intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
              (nestedAddedFrame_orthonormal μ E hE) gamma :
              IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
                IntrinsicFiniteModeFock μ (nestedAddedFrame μ E))) :
                IntrinsicNestedFockTensorSpace μ E)))).re := by
  let U := intrinsicNestedFockTensorEquiv μ E hE
  let bE := intrinsicAllOccupationBasis μ E hE
  let bC := intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
    (nestedAddedFrame_orthonormal μ E hE)
  let v := fun a : AllModeOccupation (d+k) =>
    completedTensorPartialInner x (U (q2003PositiveSquareRoot rho (bE a)))
  have hres (a : AllModeOccupation (d+k)) := intrinsicCoherent_resolution μ
    (nestedAddedFrame μ E) (nestedAddedFrame_orthonormal μ E hE)
    epsilon hepsilon (v a)
  have htonelli := q2003_lintegral_integrable_columns volume
    (fun w : Fin k → ℂ => ENNReal.ofReal (intrinsicAddedQuadraticFiber μ E hE epsilon rho x w))
    (fun a w => ‖inner ℂ (intrinsicScaledCoherentVector μ (nestedAddedFrame μ E) epsilon w)
      (v a)‖ ^ 2)
    (fun w => intrinsicAddedQuadraticFiber_ENN_eq_tsum μ E hE epsilon rho hrho x w)
    (fun a => (hres a).1) (fun _ _ => sq_nonneg _)
  calc
    _ = ∑' a : AllModeOccupation (d+k), ENNReal.ofReal
        (∫ w : Fin k → ℂ, ‖inner ℂ
          (intrinsicScaledCoherentVector μ (nestedAddedFrame μ E) epsilon w) (v a)‖ ^ 2) := htonelli
    _ = ∑' a : AllModeOccupation (d+k), ENNReal.ofReal (‖v a‖ ^ 2) := by
      apply tsum_congr
      intro a
      exact congrArg ENNReal.ofReal (hres a).2
    _ = ∑' gamma : AllModeOccupation k, ENNReal.ofReal
        (inner ℂ (U.symm (((x ⊗ₜ[ℂ] bC gamma :
          IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
            IntrinsicFiniteModeFock μ (nestedAddedFrame μ E))) :
            IntrinsicNestedFockTensorSpace μ E))
          (rho (U.symm (((x ⊗ₜ[ℂ] bC gamma :
            IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
              IntrinsicFiniteModeFock μ (nestedAddedFrame μ E))) :
              IntrinsicNestedFockTensorSpace μ E)))).re :=
      q2003_partial_bra_trace_columns U bE bC rho hrho x

end LiebLiniger.FixedPeriod.Quantum

end
