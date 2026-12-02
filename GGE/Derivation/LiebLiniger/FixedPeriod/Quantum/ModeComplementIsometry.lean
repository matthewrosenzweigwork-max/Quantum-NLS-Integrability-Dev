import LiebLiniger.FixedPeriod.Quantum.BinomialSymmetricMultiplication
import LiebLiniger.FixedPeriod.Quantum.CompletedTensorDensity

/-! The source binomial-rescaled actual mode/complement multiplication is an isometry. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- A bounded complex-linear map preserves all inner products once it preserves them on a total set. -/
theorem clm_inner_eq_of_dense_span {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (L : E →L[ℂ] F) (s : Set E)
    (hs : (Submodule.span ℂ s).topologicalClosure = ⊤)
    (hpair : ∀ a ∈ s, ∀ b ∈ s, inner ℂ (L a) (L b) = inner ℂ a b) :
    ∀ a b, inner ℂ (L a) (L b) = inner ℂ a b := by
  have hfirst (a : E) (ha : a ∈ s) (b : E) : inner ℂ (L a) (L b) = inner ℂ a b := by
    let J : E →L[ℂ] ℂ := (innerSL ℂ (L a)).comp L - innerSL ℂ a
    have hJ : J = 0 := clm_eq_zero_of_dense_span J s hs (by
      intro b hb
      change inner ℂ (L a) (L b) - inner ℂ a b = 0
      exact sub_eq_zero.mpr (hpair a ha b hb))
    have h := congrArg (fun T : E →L[ℂ] ℂ => T b) hJ
    change inner ℂ (L a) (L b) - inner ℂ a b = 0 at h
    exact sub_eq_zero.mp h
  intro a b
  let J : E →L[ℂ] ℂ := (innerSL ℂ (L a)).comp L - innerSL ℂ a
  have hJ : J = 0 := clm_eq_zero_of_dense_span J s hs (by
    intro z hz
    change inner ℂ (L a) (L z) - inner ℂ a z = 0
    apply sub_eq_zero.mpr
    calc
      _ = starRingEnd ℂ (inner ℂ (L z) (L a)) := (inner_conj_symm (L a) (L z)).symm
      _ = starRingEnd ℂ (inner ℂ z a) := congrArg (starRingEnd ℂ) (hfirst z hz a)
      _ = _ := inner_conj_symm a z)
  have h := congrArg (fun T : E →L[ℂ] ℂ => T b) hJ
  change inner ℂ (L a) (L b) - inner ℂ a b = 0 at h
  exact sub_eq_zero.mp h

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Fix the inherited normed-group structure on the actual nested spatial subspace. -/
instance symmetricSubspace_normedAddCommGroup (K : Submodule ℂ (Lp ℂ 2 μ)) (n : ℕ) :
    NormedAddCommGroup (symmetricSubspace μ K n) :=
  (symmetricSubspace μ K n).normedAddCommGroup

/-- Fix the matching inherited complex inner-product structure on that same carrier. -/
instance symmetricSubspace_innerProductSpace (K : Submodule ℂ (Lp ℂ 2 μ)) (n : ℕ) :
    InnerProductSpace ℂ (symmetricSubspace μ K n) :=
  (symmetricSubspace μ K n).innerProductSpace

/-- Coherent literal inclusion for the fixed Hilbert structures used by tensor completion. -/
def symmetricSubspaceInclusion (K : Submodule ℂ (Lp ℂ 2 μ)) (n : ℕ) :
    symmetricSubspace μ K n →ₗᵢ[ℂ] SymmetricSector μ n where
  toLinearMap :=
    { toFun := fun x => x.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  norm_map' := by intro x; rfl

/-- The genuine completed tensor product of the two actual symmetric subspace factors. -/
abbrev ModeComplementTensorSpace (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ) :=
  UniformSpace.Completion (symmetricSubspace μ K p ⊗[ℂ] symmetricSubspace μ Kᗮ k)

/-- Canonical inclusion of the two actual factors into the full spatial sector tensor carrier. -/
def modeComplementTensorInclusion (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ) :
    ModeComplementTensorSpace μ K p k →ₗᵢ[ℂ]
      UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k) :=
  (TensorProduct.mapIsometry (𝕜 := ℂ) (symmetricSubspaceInclusion μ K p)
    (symmetricSubspaceInclusion μ Kᗮ k)).completion

/-- Restrict the source-normalized genuine multiplication to actual mode/complement factors. -/
def modeComplementMultiplication (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ) :
    ModeComplementTensorSpace μ K p k →L[ℂ] SymmetricSector μ (p + k) :=
  (binomialSymmetricSectorMultiplication μ p k).comp
    (modeComplementTensorInclusion μ K p k).toContinuousLinearMap

/-- The restricted map has exactly the checked binomial-normalized pure-block action. -/
theorem modeComplementMultiplication_pure (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ)
    (u : K) (v : Kᗮ) :
    modeComplementMultiplication μ K p k
      (((pureSymmetricInSubspace μ K p u) ⊗ₜ[ℂ] (pureSymmetricInSubspace μ Kᗮ k v) :
        symmetricSubspace μ K p ⊗[ℂ] symmetricSubspace μ Kᗮ k) : ModeComplementTensorSpace μ K p k) =
      binomialSymmetricSectorMultiplication μ p k
        (pureSymmetricBlockTensor μ p k (u : Lp ℂ 2 μ) (v : Lp ℂ 2 μ)) := by
  change binomialSymmetricSectorMultiplication μ p k
    ((TensorProduct.mapIsometry (𝕜 := ℂ) (symmetricSubspaceInclusion μ K p)
      (symmetricSubspaceInclusion μ Kᗮ k)).completion _) = _
  rw [LinearIsometry.completion_apply_coe, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul]
  rfl

/-- The source binomial coefficient makes the actual restriction preserve every inner product. -/
theorem modeComplementMultiplication_inner (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ)
    (x y : ModeComplementTensorSpace μ K p k) :
    inner ℂ (modeComplementMultiplication μ K p k x) (modeComplementMultiplication μ K p k y) =
      inner ℂ x y := by
  let s := Set.range (pureSymmetricInSubspace μ K p)
  let t := Set.range (pureSymmetricInSubspace μ Kᗮ k)
  let U : Set (ModeComplementTensorSpace μ K p k) :=
    {z | ∃ a ∈ s, ∃ b ∈ t,
      ((a ⊗ₜ[ℂ] b : symmetricSubspace μ K p ⊗[ℂ] symmetricSubspace μ Kᗮ k) :
        ModeComplementTensorSpace μ K p k) = z}
  have hU : (Submodule.span ℂ U).topologicalClosure = ⊤ :=
    completedTensor_dense_span s t (pureSymmetricInSubspace_dense μ K p)
      (pureSymmetricInSubspace_dense μ Kᗮ k)
  apply clm_inner_eq_of_dense_span (modeComplementMultiplication μ K p k) U hU _ x y
  rintro a ⟨a, ⟨u, rfl⟩, b, ⟨v, rfl⟩, rfl⟩
    c ⟨c, ⟨u', rfl⟩, d, ⟨v', rfl⟩, rfl⟩
  rw [modeComplementMultiplication_pure, modeComplementMultiplication_pure,
    UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
  change inner ℂ (binomialSymmetricSectorMultiplication μ p k
      (pureSymmetricBlockTensor μ p k (u : Lp ℂ 2 μ) (v : Lp ℂ 2 μ)))
      (binomialSymmetricSectorMultiplication μ p k
        (pureSymmetricBlockTensor μ p k (u' : Lp ℂ 2 μ) (v' : Lp ℂ 2 μ))) =
    inner ℂ (pureSymmetricTensor μ p (u : Lp ℂ 2 μ))
      (pureSymmetricTensor μ p (u' : Lp ℂ 2 μ)) *
    inner ℂ (pureSymmetricTensor μ k (v : Lp ℂ 2 μ))
      (pureSymmetricTensor μ k (v' : Lp ℂ 2 μ))
  exact binomialSymmetricSectorMultiplication_mode_complement_inner μ K p k u u' v v'

/-- The concrete source-normalized mode/complement tensor multiplication is a genuine linear isometry. -/
def modeComplementMultiplicationIsometry (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ) :
    ModeComplementTensorSpace μ K p k →ₗᵢ[ℂ] SymmetricSector μ (p + k) :=
  (modeComplementMultiplication μ K p k).toLinearMap.isometryOfInner
    (modeComplementMultiplication_inner μ K p k)

end LiebLiniger.FixedPeriod.Quantum
