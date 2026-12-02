import LiebLiniger.FixedPeriod.Quantum.SymmetricSubspacePureSpan
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Concrete density tools for completing the mode/complement tensor isometry. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- A bounded linear map is determined by a set whose linear span is dense. -/
theorem clm_eq_zero_of_dense_span {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (L : E →L[ℂ] G) (s : Set E)
    (hs : (Submodule.span ℂ s).topologicalClosure = ⊤) (hL : ∀ x ∈ s, L x = 0) : L = 0 := by
  have hker : Submodule.span ℂ s ≤ L.ker := Submodule.span_le.mpr hL
  have hc := (Submodule.span ℂ s).topologicalClosure_minimal hker L.isClosed_ker
  rw [hs] at hc
  ext x
  change L x = 0
  exact hc Submodule.mem_top

/-- Actual elementary products of two total families span the completed Hilbert tensor product. -/
theorem completedTensor_dense_span {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (s : Set E) (t : Set F)
    (hs : (Submodule.span ℂ s).topologicalClosure = ⊤)
    (ht : (Submodule.span ℂ t).topologicalClosure = ⊤) :
    (Submodule.span ℂ {z : UniformSpace.Completion (E ⊗[ℂ] F) |
      ∃ a ∈ s, ∃ b ∈ t, ((a ⊗ₜ[ℂ] b : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) = z}).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  let C : (E ⊗[ℂ] F) →L[ℂ] UniformSpace.Completion (E ⊗[ℂ] F) :=
    UniformSpace.Completion.toComplL
  let J : (E ⊗[ℂ] F) →L[ℂ] ℂ := (innerSL ℂ y).comp C
  have hp (a : E) (ha : a ∈ s) (b : F) (hb : b ∈ t) : J (a ⊗ₜ[ℂ] b) = 0 :=
    (Submodule.span ℂ {z : UniformSpace.Completion (E ⊗[ℂ] F) |
      ∃ a ∈ s, ∃ b ∈ t, ((a ⊗ₜ[ℂ] b : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) = z}).inner_left_of_mem_orthogonal
        (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩) hy
  have hp' (a : E) (ha : a ∈ s) (b : F) : J (a ⊗ₜ[ℂ] b) = 0 := by
    let L : F →L[ℂ] ℂ := J.comp (TensorProduct.mkL ℂ E F a)
    have hL : L = 0 := clm_eq_zero_of_dense_span L t ht (fun b hb => hp a ha b hb)
    change L b = 0
    rw [hL]
    rfl
  have hpair (a : E) (b : F) : J (a ⊗ₜ[ℂ] b) = 0 := by
    let L : E →L[ℂ] ℂ := J.comp ((TensorProduct.mkL ℂ E F).flip b)
    have hL : L = 0 := clm_eq_zero_of_dense_span L s hs (fun a ha => hp' a ha b)
    change L a = 0
    rw [hL]
    rfl
  have hJ (z : E ⊗[ℂ] F) : J z = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero J
    | tmul a b => exact hpair a b
    | add x z hx hz => rw [map_add, hx, hz, add_zero]
  have hall (z : UniformSpace.Completion (E ⊗[ℂ] F)) : inner ℂ y z = 0 := by
    refine UniformSpace.Completion.induction_on z
      (p := fun z => inner ℂ y z = 0) ?_ ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · intro z
      exact hJ z
  exact inner_self_eq_zero.mp (hall y)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- A literal pure spatial tensor viewed inside its actual symmetric one-particle-subspace sector. -/
def pureSymmetricInSubspace (K : Submodule ℂ (Lp ℂ 2 μ)) (n : ℕ) (u : K) :
    symmetricSubspace μ K n :=
  ⟨pureSymmetricTensor μ n (u : Lp ℂ 2 μ),
    Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨(fun _ : Fin n => u), symmetricTensorContinuousMultilinear_diagonal μ n (u : Lp ℂ 2 μ)⟩)⟩

/-- Addition is continuous on the actual closed symmetric factor carrier. -/
instance symmetricSubspace_continuousAdd (K : Submodule ℂ (Lp ℂ 2 μ)) (n : ℕ) :
    ContinuousAdd (symmetricSubspace μ K n) := by
  constructor
  have h₁ : Continuous (fun z : (symmetricSubspace μ K n) × (symmetricSubspace μ K n) =>
      (z.1 : SymmetricSector μ n)) := continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun z : (symmetricSubspace μ K n) × (symmetricSubspace μ K n) =>
      (z.2 : SymmetricSector μ n)) := continuous_subtype_val.comp continuous_snd
  exact (h₁.add h₂).subtype_mk (fun z =>
    (symmetricSubspace μ K n).add_mem z.1.property z.2.property)

/-- The proved pure-power totality holds on the actual subtype factor carrier used in the completed tensor. -/
theorem pureSymmetricInSubspace_dense (K : Submodule ℂ (Lp ℂ 2 μ)) (n : ℕ) :
    (Submodule.span ℂ (Set.range (pureSymmetricInSubspace μ K n))).topologicalClosure = ⊤ := by
  let S := symmetricSubspace μ K n
  let w : K → S := pureSymmetricInSubspace μ K n
  have hmap : (Submodule.span ℂ (Set.range w)).map S.subtype =
      Submodule.span ℂ (Set.range (fun u : K => pureSymmetricTensor μ n (u : Lp ℂ 2 μ))) := by
    rw [Submodule.map_span]
    have him : S.subtype '' Set.range w =
        Set.range (fun u : K => pureSymmetricTensor μ n (u : Lp ℂ 2 μ)) := by
      ext z
      constructor
      · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨w u, ⟨u, rfl⟩, rfl⟩
    rw [him]
  have himage : ((↑) : S → SymmetricSector μ n) ''
      (Submodule.span ℂ (Set.range w) : Set S) =
      (Submodule.span ℂ (Set.range (fun u : K => pureSymmetricTensor μ n (u : Lp ℂ 2 μ))) :
        Set (SymmetricSector μ n)) := by
    change ((Submodule.span ℂ (Set.range w)).map S.subtype : Set (SymmetricSector μ n)) = _
    exact congrArg (fun P : Submodule ℂ (SymmetricSector μ n) => (P : Set (SymmetricSector μ n))) hmap
  apply top_unique
  intro z hz
  change z ∈ closure (Submodule.span ℂ (Set.range w) : Set S)
  rw [closure_subtype, himage]
  change (z : SymmetricSector μ n) ∈ symmetricPurePowerSpan μ K n
  rw [← symmetricSubspace_eq_purePowerSpan]
  exact z.property

end LiebLiniger.FixedPeriod.Quantum
