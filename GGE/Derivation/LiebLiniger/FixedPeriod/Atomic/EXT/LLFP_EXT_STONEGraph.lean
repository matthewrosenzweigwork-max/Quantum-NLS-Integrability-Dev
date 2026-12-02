import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! LLFP-EXT-STONE, part 1: closed-operator graphs in the graph norm and Bochner graph integrals.

The graph norm `‖(x, Tx)‖² = ‖x‖² + ‖Tx‖²` is the norm of `WithLp 2 (H × H)`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace
open MeasureTheory
namespace LiebLiniger.FixedPeriod.EXT.Stone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The graph of an unbounded operator, as a subspace of the Hilbert direct sum `H ⊕₂ H`
carrying the graph norm `‖x‖² + ‖Tx‖²`. -/
def graphL2 (T : H →ₗ.[ℂ] H) : Submodule ℂ (WithLp 2 (H × H)) :=
  T.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toLinearMap

theorem mem_graphL2 (T : H →ₗ.[ℂ] H) (z : WithLp 2 (H × H)) :
    z ∈ graphL2 T ↔ (z.fst, z.snd) ∈ T.graph := Iff.rfl

theorem mem_graphL2_iff (T : H →ₗ.[ℂ] H) (z : WithLp 2 (H × H)) :
    z ∈ graphL2 T ↔ ∃ h : z.fst ∈ T.domain, T ⟨z.fst, h⟩ = z.snd := by
  rw [mem_graphL2, LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    exact ⟨hx, h2⟩
  · rintro ⟨h, h2⟩
    exact ⟨⟨z.fst, h⟩, by simp [h2]⟩

/-- The graph norm: `‖(x, Tx)‖² = ‖x‖² + ‖Tx‖²`. -/
theorem graph_norm_sq (z : WithLp 2 (H × H)) :
    ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 z

theorem graphL2_isClosed_iff (T : H →ₗ.[ℂ] H) :
    IsClosed (graphL2 T : Set (WithLp 2 (H × H))) ↔ T.IsClosed := by
  constructor
  · intro h
    have h2 := h.preimage (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.continuous
    have : (T.graph : Set (H × H)) =
        (fun p => (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm p) ⁻¹'
          (graphL2 T : Set (WithLp 2 (H × H))) := by
      ext p
      show p ∈ T.graph ↔ _ ∈ T.graph
      simp [WithLp.prodContinuousLinearEquiv]
    unfold LinearPMap.IsClosed
    rw [this]; exact h2
  · intro h
    exact h.preimage (WithLp.prodContinuousLinearEquiv 2 ℂ H H).continuous

/-- Closed operators have complete graphs in the graph norm. -/
theorem completeSpace_graphL2 {T : H →ₗ.[ℂ] H} (hT : T.IsClosed) :
    CompleteSpace (graphL2 T) :=
  haveI : IsClosed (graphL2 T : Set (WithLp 2 (H × H))) := (graphL2_isClosed_iff T).2 hT
  this.completeSpace_coe

/-- A Bochner integral of a graph-valued function lies in a closed graph: if `f`, `g` are
Bochner integrable and `(f x, g x)` lies in the graph of the closed operator `T` almost
everywhere, then `∫ f ∈ Dom T` and `T ∫ f = ∫ g`. -/
theorem integral_mem_graph {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : H →ₗ.[ℂ] H}
    (hT : T.IsClosed) {f g : α → H} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, (f x, g x) ∈ T.graph) :
    (∫ x, f x ∂μ, ∫ x, g x ∂μ) ∈ T.graph := by
  set e := WithLp.prodContinuousLinearEquiv 2 ℂ H H with he
  set K := graphL2 T with hK
  haveI : IsClosed (K : Set (WithLp 2 (H × H))) := (graphL2_isClosed_iff T).2 hT
  haveI : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  set Z : α → WithLp 2 (H × H) := fun x => e.symm (f x, g x) with hZ
  have hfg : Integrable (fun x => (f x, g x)) μ := hf.prodMk hg
  have hZi : Integrable Z μ := (e.symm.integrable_comp_iff).2 hfg
  have hZint : ∫ x, Z x ∂μ = e.symm (∫ x, f x ∂μ, ∫ x, g x ∂μ) := by
    rw [hZ]
    simp only
    rw [ContinuousLinearEquiv.integral_comp_comm e.symm (fun x => (f x, g x)), integral_pair hf hg]
  have hP : (∫ x, K.starProjection (Z x) ∂μ) = K.starProjection (∫ x, Z x ∂μ) :=
    ContinuousLinearMap.integral_comp_comm K.starProjection hZi
  have hae : ∀ᵐ x ∂μ, K.starProjection (Z x) = Z x := by
    filter_upwards [h] with x hx
    exact Submodule.starProjection_eq_self_iff.2 hx
  have hint : ∫ x, K.starProjection (Z x) ∂μ = ∫ x, Z x ∂μ := integral_congr_ae hae
  have hmem : (∫ x, Z x ∂μ) ∈ K := by
    apply Submodule.starProjection_eq_self_iff.1
    rw [← hP, hint]
  rw [hZint] at hmem
  exact hmem

end LiebLiniger.FixedPeriod.EXT.Stone
