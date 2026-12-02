import LiebLiniger.FixedPeriod.Conditional.GBindParticle
import LiebLiniger.FixedPeriod.Quantum.Q2003CompletedTensorObservableColumns

/-!
# G-007 binding, part 2: the particle reduced density matrix `γ^(k)_ψ` (SUPPORT-ONLY)

See `GBindParticle.lean` for the overview.  Everything is over the repository objects
`Quantum.SymmetricSector`, `Quantum.unregroupL2`, `Quantum.wickSeparatedLeft`,
`Quantum.completedTensorRightPartialInner`; nothing is assumed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace TensorProduct ComplexConjugate ComplexOrder
namespace LiebLiniger.FixedPeriod.Conditional

open LiebLiniger.FixedPeriod.Quantum

section PartialInner

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The right partial bra commutes with an operator on the first factor. -/
theorem LLFPGBind_partialInner_rTensor (A : E →L[ℂ] E) (y : F)
    (v : UniformSpace.Completion (E ⊗[ℂ] F)) :
    completedTensorRightPartialInner (E := E) y ((A.rTensor F).completion v) =
      A (completedTensorRightPartialInner (E := E) y v) := by
  refine UniformSpace.Completion.induction_on v
    (p := fun v => completedTensorRightPartialInner (E := E) y ((A.rTensor F).completion v) =
      A (completedTensorRightPartialInner (E := E) y v))
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [UniformSpace.Completion.coe_zero, map_zero]
  | tmul u w =>
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.rTensor_tmul,
        completedTensorRightPartialInner_tmul, completedTensorRightPartialInner_tmul, map_smul]
  | add a b ha hb =>
      simp only [UniformSpace.Completion.coe_add, map_add, ha, hb]

/-- The left partial bra: adjoint of the insertion `w ↦ f ⊗ w`. -/
def LLFPGBind_leftPartialInner (f : E) :
    UniformSpace.Completion (E ⊗[ℂ] F) →L[ℂ] F :=
  ((UniformSpace.Completion.toComplL : (E ⊗[ℂ] F) →L[ℂ]
    UniformSpace.Completion (E ⊗[ℂ] F)).comp (TensorProduct.mkL ℂ E F f)).adjoint

theorem LLFPGBind_leftPartialInner_inner (f : E) (w : F) (v : UniformSpace.Completion (E ⊗[ℂ] F)) :
    inner ℂ w (LLFPGBind_leftPartialInner (F := F) f v) =
      inner ℂ (((f ⊗ₜ[ℂ] w : E ⊗[ℂ] F)) : UniformSpace.Completion (E ⊗[ℂ] F)) v :=
  ContinuousLinearMap.adjoint_inner_right _ w v

end PartialInner

section Particle

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Insertion `f ↦ f ⊗ e` of a symmetric `k`-block with a fixed spectator `e ∈ L²(μ^r)`, in the
regrouped `k + r` particle coordinates. -/
def LLFPGBind_particleInsertion (k r : ℕ) (e : ProductL2 μ (Fin r)) :
    SymmetricSector μ k →L[ℂ] ProductL2 μ (Fin (k + r)) :=
  (unregroupL2 μ k r).toContinuousLinearMap ∘L
    wickSeparatedLeft (sectorMeasure μ k) (sectorMeasure μ r) e ∘L
    (symmetricSectorInclusion μ k).toContinuousLinearMap

/-- The column `c_e = I_e^† ψ`; kernel `c_e(x) = ∫ conj(e(t)) ψ(x,t) dt`. -/
def LLFPGBind_particleColumn (k r : ℕ) (e : ProductL2 μ (Fin r))
    (ψ : SymmetricSector μ (k + r)) : SymmetricSector μ k :=
  (LLFPGBind_particleInsertion μ k r e).adjoint (ψ : ProductL2 μ (Fin (k + r)))

/-- `(N)_k ∑'_j |c_j⟩⟨c_j|` for `N = k + r`, with `(N)_k = N!/(N-k)!`. -/
def LLFPGBind_particleRDMPlus {ι : Type*} (k r : ℕ)
    (b : HilbertBasis ι ℂ (ProductL2 μ (Fin r))) (ψ : SymmetricSector μ (k + r)) :
    LLFPB6_TraceClass (SymmetricSector μ k) :=
  (((k + r).descFactorial k : ℕ) : ℝ) •
    ∑' j, LLFPB6_tcRankOne (LLFPGBind_particleColumn μ k r (b j) ψ)
      (LLFPGBind_particleColumn μ k r (b j) ψ)

/-- The `k`-particle RDM of `ψ ∈ Sym^N`, for an explicit family of spectator Hilbert bases;
zero for `k > N`.  Basis independence is `LLFPGBind_particleRDMPlus_basis_independent`. -/
def LLFPGBind_particleRDM (ι : ℕ → Type*)
    (b : ∀ r : ℕ, HilbertBasis (ι r) ℂ (ProductL2 μ (Fin r)))
    (N k : ℕ) (ψ : SymmetricSector μ N) : LLFPB6_TraceClass (SymmetricSector μ k) :=
  if h : k ≤ N then
    LLFPGBind_particleRDMPlus μ k (N - k) (b (N - k))
      (symmetricSectorCast μ (show N = k + (N - k) by omega) ψ)
  else 0

/-- The completed-tensor realization of `ψ` as `Sym^k-block ⊗̂ spectator`. -/
def LLFPGBind_tensorForm (k r : ℕ) (ψ : SymmetricSector μ (k + r)) :
    UniformSpace.Completion (ProductL2 μ (Fin k) ⊗[ℂ] ProductL2 μ (Fin r)) :=
  (spatialTensorEquiv (sectorMeasure μ k) (sectorMeasure μ r)).symm
    (regroupL2 μ k r (ψ : ProductL2 μ (Fin (k + r))))

theorem LLFPGBind_tensorForm_norm (k r : ℕ) (ψ : SymmetricSector μ (k + r)) :
    ‖LLFPGBind_tensorForm μ k r ψ‖ = ‖ψ‖ := by
  unfold LLFPGBind_tensorForm
  rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
  rfl

/-- First-block symmetry: the right partial bra of a symmetric state is symmetric. -/
theorem LLFPGBind_partialInner_symmetric (k r : ℕ) (e : ProductL2 μ (Fin r))
    (ψ : SymmetricSector μ (k + r)) :
    completedTensorRightPartialInner (E := ProductL2 μ (Fin k)) e (LLFPGBind_tensorForm μ k r ψ) ∈
      SymmetricSectorSpace μ k := by
  rw [mem_symmetricSectorSpace]
  have h := firstBlockTensorSymmetrization_fixed μ k r ψ
  have h2 := LLFPGBind_partialInner_rTensor (symmetrizeL2 (ι := Fin k) μ) e
    (LLFPGBind_tensorForm μ k r ψ)
  unfold LLFPGBind_tensorForm at h2 ⊢
  rw [h] at h2
  exact h2.symm

/-- The columns are exactly the repository's completed-tensor right partial bras. -/
theorem LLFPGBind_particleColumn_coe (k r : ℕ) (e : ProductL2 μ (Fin r))
    (ψ : SymmetricSector μ (k + r)) :
    ((LLFPGBind_particleColumn μ k r e ψ : SymmetricSector μ k) : ProductL2 μ (Fin k)) =
      completedTensorRightPartialInner (E := ProductL2 μ (Fin k)) e
        (LLFPGBind_tensorForm μ k r ψ) := by
  have hsym := LLFPGBind_partialInner_symmetric μ k r e ψ
  have : LLFPGBind_particleColumn μ k r e ψ =
      ⟨completedTensorRightPartialInner (E := ProductL2 μ (Fin k)) e
        (LLFPGBind_tensorForm μ k r ψ), hsym⟩ := by
    apply ext_inner_left ℂ
    intro f
    have h1 : inner ℂ f (LLFPGBind_particleColumn μ k r e ψ) =
        inner ℂ (((f : ProductL2 μ (Fin k)) ⊗ₜ[ℂ] e :
          ProductL2 μ (Fin k) ⊗[ℂ] ProductL2 μ (Fin r)) :
          UniformSpace.Completion (ProductL2 μ (Fin k) ⊗[ℂ] ProductL2 μ (Fin r)))
          (LLFPGBind_tensorForm μ k r ψ) := by
      unfold LLFPGBind_particleColumn
      rw [ContinuousLinearMap.adjoint_inner_right]
      unfold LLFPGBind_tensorForm
      rw [← LinearIsometryEquiv.inner_map_map
        (spatialTensorEquiv (sectorMeasure μ k) (sectorMeasure μ r)),
        LinearIsometryEquiv.apply_symm_apply]
      conv_lhs => rw [← unregroupL2_regroupL2 μ k r (ψ : ProductL2 μ (Fin (k + r)))]
      change inner ℂ (unregroupL2 μ k r (separatedL2 (sectorMeasure μ k) (sectorMeasure μ r)
          (f : ProductL2 μ (Fin k)) e)) (unregroupL2 μ k r _) = _
      rw [LinearIsometry.inner_map_map, ← spatialTensorEquiv_tmul]
    rw [h1, ← completedTensorRightPartialInner_inner]
    rfl
  rw [this]

/-- Particle Parseval: no mass is lost in the spectator-column decomposition. -/
theorem LLFPGBind_particleColumn_hasSum {ι : Type*} (k r : ℕ)
    (b : HilbertBasis ι ℂ (ProductL2 μ (Fin r))) (ψ : SymmetricSector μ (k + r)) :
    HasSum (fun j => ‖LLFPGBind_particleColumn μ k r (b j) ψ‖ ^ 2) (‖ψ‖ ^ 2) := by
  obtain ⟨w, bE, -⟩ := exists_hilbertBasis ℂ (ProductL2 μ (Fin k))
  have hE := completedTensorRightPartialInner_energy bE b (LLFPGBind_tensorForm μ k r ψ)
  rw [LLFPGBind_tensorForm_norm] at hE
  have hcol : ∀ j, ‖LLFPGBind_particleColumn μ k r (b j) ψ‖ =
      ‖completedTensorRightPartialInner (E := ProductL2 μ (Fin k)) (b j)
        (LLFPGBind_tensorForm μ k r ψ)‖ := fun j => by
    rw [← LLFPGBind_particleColumn_coe]
    rfl
  simp_rw [hcol]
  have hfin : (∑' j, ENNReal.ofReal (‖completedTensorRightPartialInner
      (E := ProductL2 μ (Fin k)) (b j) (LLFPGBind_tensorForm μ k r ψ)‖ ^ 2)) ≠ ⊤ := by
    rw [hE]; exact ENNReal.ofReal_ne_top
  have hsum : Summable (fun j => ‖completedTensorRightPartialInner
      (E := ProductL2 μ (Fin k)) (b j) (LLFPGBind_tensorForm μ k r ψ)‖ ^ 2) := by
    have := ENNReal.summable_toReal hfin
    refine this.congr (fun j => ?_)
    exact ENNReal.toReal_ofReal (by positivity)
  refine (hsum.hasSum_iff).mpr ?_
  have h2 := ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum
  rw [hE] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (fun j => sq_nonneg _)) (sq_nonneg _)).mp h2

section RDMPlus

variable {ι : Type*} (k r : ℕ) (b : HilbertBasis ι ℂ (ProductL2 μ (Fin r)))
  (ψ : SymmetricSector μ (k + r))

theorem LLFPGBind_particleColumn_summable :
    Summable fun j => ‖LLFPGBind_particleColumn μ k r (b j) ψ‖ ^ 2 :=
  (LLFPGBind_particleColumn_hasSum μ k r b ψ).summable

/-- Trace `Tr γ^(k) = (N)_k ‖ψ‖²`, `N = k + r`. -/
theorem LLFPGBind_particleRDMPlus_trace :
    LLFPB6_trace (LLFPGBind_particleRDMPlus μ k r b ψ) =
      ((((k + r).descFactorial k : ℕ) : ℝ) * ‖ψ‖ ^ 2 : ℝ) := by
  unfold LLFPGBind_particleRDMPlus
  rw [LLFPGBind_real_smul_eq, map_smul,
    LLFPGBind_trace_tsum _ (LLFPGBind_particleColumn_summable μ k r b ψ),
    (LLFPGBind_particleColumn_hasSum μ k r b ψ).tsum_eq, smul_eq_mul]
  push_cast
  rfl

/-- Quotient (trace) norm `‖γ^(k)‖₁ = (N)_k ‖ψ‖²`. -/
theorem LLFPGBind_particleRDMPlus_norm :
    ‖LLFPGBind_particleRDMPlus μ k r b ψ‖ = ((k + r).descFactorial k : ℝ) * ‖ψ‖ ^ 2 := by
  unfold LLFPGBind_particleRDMPlus
  rw [norm_smul, LLFPGBind_norm_tsum _ (LLFPGBind_particleColumn_summable μ k r b ψ),
    (LLFPGBind_particleColumn_hasSum μ k r b ψ).tsum_eq, Real.norm_of_nonneg (by positivity)]

/-- Positivity of the operator image of `γ^(k)`. -/
theorem LLFPGBind_particleRDMPlus_isPositive :
    (LLFPB6_toOperator (LLFPGBind_particleRDMPlus μ k r b ψ)).IsPositive := by
  unfold LLFPGBind_particleRDMPlus
  rw [LLFPGBind_real_smul_eq, map_smul]
  exact (LLFPGBind_toOperator_tsum_isPositive _
    (LLFPGBind_particleColumn_summable μ k r b ψ)).smul_of_nonneg
      (Complex.zero_le_real.mpr (by positivity))

/-- Phase independence: `ψ ↦ αψ`, `|α| = 1`, leaves each column projector, hence `γ`, unchanged. -/
theorem LLFPGBind_particleRDMPlus_phase (α : ℂ) (hα : ‖α‖ = 1) :
    LLFPGBind_particleRDMPlus μ k r b (α • ψ) = LLFPGBind_particleRDMPlus μ k r b ψ := by
  unfold LLFPGBind_particleRDMPlus
  congr 1
  refine tsum_congr (fun j => ?_)
  have hc : LLFPGBind_particleColumn μ k r (b j) (α • ψ) =
      α • LLFPGBind_particleColumn μ k r (b j) ψ := by
    unfold LLFPGBind_particleColumn
    exact (LLFPGBind_particleInsertion μ k r (b j)).adjoint.map_smul α _
  rw [hc]
  exact LLFPGBind_tcRankOne_phase _ α hα

/-- The (basis-independent) vector `g_f ∈ L²(μ^r)` with `⟨w, g_f⟩ = ⟨f ⊗ w, ψ⟩`. -/
def LLFPGBind_spectatorVector (f : SymmetricSector μ k) : ProductL2 μ (Fin r) :=
  LLFPGBind_leftPartialInner (E := ProductL2 μ (Fin k)) (F := ProductL2 μ (Fin r))
    (f : ProductL2 μ (Fin k)) (LLFPGBind_tensorForm μ k r ψ)

theorem LLFPGBind_particleColumn_inner (f : SymmetricSector μ k) (e : ProductL2 μ (Fin r)) :
    inner ℂ f (LLFPGBind_particleColumn μ k r e ψ) =
      inner ℂ e (LLFPGBind_spectatorVector μ k r ψ f) := by
  have h : inner ℂ f (LLFPGBind_particleColumn μ k r e ψ) =
      inner ℂ (f : ProductL2 μ (Fin k)) (completedTensorRightPartialInner
        (E := ProductL2 μ (Fin k)) e (LLFPGBind_tensorForm μ k r ψ)) := by
    rw [← LLFPGBind_particleColumn_coe]
    rfl
  rw [h, completedTensorRightPartialInner_inner]
  unfold LLFPGBind_spectatorVector
  rw [LLFPGBind_leftPartialInner_inner]

/-- `{|b_j⟩⟨b_j|}` Parseval for any Hilbert basis. -/
theorem LLFPGBind_basis_parseval {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {κ : Type*} (c : HilbertBasis κ ℂ F) (g : F) :
    HasSum (fun i => ‖inner ℂ (c i) g‖ ^ 2) (‖g‖ ^ 2) := by
  have h := c.hasSum_inner_mul_inner g g
  have e : ∀ i, inner ℂ g (c i) * inner ℂ (c i) g = ((‖inner ℂ (c i) g‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [← inner_conj_symm g (c i), RCLike.conj_mul]
    push_cast
    rfl
  have h2 : HasSum (fun i => (((‖inner ℂ (c i) g‖ ^ 2 : ℝ)) : ℂ)) ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    convert h using 1
    · funext i; exact (e i).symm
    · rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  exact Complex.hasSum_ofReal.mp h2

/-- The quadratic form of `γ^(k)` is the squared norm of the spectator vector. -/
theorem LLFPGBind_particleRDMPlus_quadForm (f : SymmetricSector μ k) :
    inner ℂ f ((LLFPB6_toOperator (∑' j, LLFPB6_tcRankOne
        (LLFPGBind_particleColumn μ k r (b j) ψ) (LLFPGBind_particleColumn μ k r (b j) ψ))) f) =
      ((‖LLFPGBind_spectatorVector μ k r ψ f‖ ^ 2 : ℝ) : ℂ) := by
  rw [LLFPGBind_quadForm _ (LLFPGBind_particleColumn_summable μ k r b ψ)]
  congr 1
  rw [← (LLFPGBind_basis_parseval b (LLFPGBind_spectatorVector μ k r ψ f)).tsum_eq]
  refine tsum_congr (fun j => ?_)
  rw [← norm_inner_symm, LLFPGBind_particleColumn_inner]

/-- Basis independence of the partial trace over the spectator variables. -/
theorem LLFPGBind_particleRDMPlus_basis_independent {κ : Type*}
    (c : HilbertBasis κ ℂ (ProductL2 μ (Fin r))) :
    LLFPGBind_particleRDMPlus μ k r b ψ = LLFPGBind_particleRDMPlus μ k r c ψ := by
  unfold LLFPGBind_particleRDMPlus
  congr 1
  apply LLFPGBind_eq_of_quadForm
  intro f
  rw [LLFPGBind_particleRDMPlus_quadForm μ k r b ψ f,
    LLFPGBind_particleRDMPlus_quadForm μ k r c ψ f]

end RDMPlus


section FullRDM

variable (ι : ℕ → Type*) (b : ∀ r : ℕ, HilbertBasis (ι r) ℂ (ProductL2 μ (Fin r)))

theorem LLFPGBind_particleRDM_of_lt {N k : ℕ} (h : N < k) (ψ : SymmetricSector μ N) :
    LLFPGBind_particleRDM μ ι b N k ψ = 0 :=
  dite_eq_right_iff.mpr (fun h' => absurd h' (by omega))

theorem LLFPGBind_particleRDM_of_le {N k : ℕ} (h : k ≤ N) (ψ : SymmetricSector μ N) :
    LLFPGBind_particleRDM μ ι b N k ψ =
      LLFPGBind_particleRDMPlus μ k (N - k) (b (N - k))
        (symmetricSectorCast μ (show N = k + (N - k) by omega) ψ) :=
  dif_pos h

/-- `Tr γ^(k) = N!/(N-k)! · ‖ψ‖²` for `k ≤ N` (the source normalization; `k = N` gives `N!`). -/
theorem LLFPGBind_particleRDM_trace {N k : ℕ} (h : k ≤ N) (ψ : SymmetricSector μ N) :
    LLFPB6_trace (LLFPGBind_particleRDM μ ι b N k ψ) =
      (((N.descFactorial k : ℕ) : ℝ) * ‖ψ‖ ^ 2 : ℝ) := by
  rw [LLFPGBind_particleRDM_of_le μ ι b h]
  have h1 := LLFPGBind_particleRDMPlus_trace μ k (N - k) (b (N - k))
    (symmetricSectorCast μ (show N = k + (N - k) by omega) ψ)
  have hN : (k + (N - k)).descFactorial k = N.descFactorial k := by rw [Nat.add_sub_cancel' h]
  have hn : ‖symmetricSectorCast μ (show N = k + (N - k) by omega) ψ‖ = ‖ψ‖ :=
    LinearIsometryEquiv.norm_map _ _
  refine h1.trans ?_
  rw [hN, hn]

theorem LLFPGBind_particleRDM_norm {N k : ℕ} (h : k ≤ N) (ψ : SymmetricSector μ N) :
    ‖LLFPGBind_particleRDM μ ι b N k ψ‖ = (N.descFactorial k : ℝ) * ‖ψ‖ ^ 2 := by
  rw [LLFPGBind_particleRDM_of_le μ ι b h]
  have h1 := LLFPGBind_particleRDMPlus_norm μ k (N - k) (b (N - k))
    (symmetricSectorCast μ (show N = k + (N - k) by omega) ψ)
  have hN : (k + (N - k)).descFactorial k = N.descFactorial k := by rw [Nat.add_sub_cancel' h]
  have hn : ‖symmetricSectorCast μ (show N = k + (N - k) by omega) ψ‖ = ‖ψ‖ :=
    LinearIsometryEquiv.norm_map _ _
  refine h1.trans ?_
  rw [hN, hn]

theorem LLFPGBind_particleRDM_isPositive {N k : ℕ} (ψ : SymmetricSector μ N) :
    (LLFPB6_toOperator (LLFPGBind_particleRDM μ ι b N k ψ)).IsPositive := by
  by_cases h : k ≤ N
  · rw [LLFPGBind_particleRDM_of_le μ ι b h]
    exact LLFPGBind_particleRDMPlus_isPositive μ k (N - k) (b (N - k)) _
  · have h0 := LLFPGBind_particleRDM_of_lt μ ι b (show N < k by omega) ψ
    have h00 : LLFPB6_toOperator (LLFPGBind_particleRDM μ ι b N k ψ) = 0 :=
      (congrArg (LLFPB6_toOperator (H := SymmetricSector μ k)) h0).trans
        (LLFPB6_toOperator (H := SymmetricSector μ k)).map_zero
    have hz : (0 : SymmetricSector μ k →L[ℂ] SymmetricSector μ k).IsPositive :=
      ContinuousLinearMap.isPositive_zero
    exact Eq.mpr (congrArg (fun T : SymmetricSector μ k →L[ℂ] SymmetricSector μ k => T.IsPositive)
      h00) hz

theorem LLFPGBind_particleRDM_phase {N k : ℕ} (ψ : SymmetricSector μ N) (α : ℂ) (hα : ‖α‖ = 1) :
    LLFPGBind_particleRDM μ ι b N k (α • ψ) = LLFPGBind_particleRDM μ ι b N k ψ := by
  by_cases h : k ≤ N
  · rw [LLFPGBind_particleRDM_of_le μ ι b h, LLFPGBind_particleRDM_of_le μ ι b h,
      map_smul]
    exact LLFPGBind_particleRDMPlus_phase μ k (N - k) (b (N - k)) _ α hα
  · rw [LLFPGBind_particleRDM_of_lt μ ι b (by omega), LLFPGBind_particleRDM_of_lt μ ι b (by omega)]

/-- The RDM does not depend on the chosen spectator Hilbert bases. -/
theorem LLFPGBind_particleRDM_basis_independent (ι' : ℕ → Type*)
    (b' : ∀ r : ℕ, HilbertBasis (ι' r) ℂ (ProductL2 μ (Fin r))) (N k : ℕ)
    (ψ : SymmetricSector μ N) :
    LLFPGBind_particleRDM μ ι b N k ψ = LLFPGBind_particleRDM μ ι' b' N k ψ := by
  by_cases h : k ≤ N
  · rw [LLFPGBind_particleRDM_of_le μ ι b h, LLFPGBind_particleRDM_of_le μ ι' b' h]
    exact LLFPGBind_particleRDMPlus_basis_independent μ k (N - k) (b (N - k)) _ (b' (N - k))
  · rw [LLFPGBind_particleRDM_of_lt μ ι b (by omega), LLFPGBind_particleRDM_of_lt μ ι' b' (by omega)]

end FullRDM

/-- A fixed choice of spectator Hilbert bases (existence only; any choice gives the same RDM). -/
def LLFPGBind_chosenIndex (r : ℕ) : Type _ :=
  ↥(Classical.choose (exists_hilbertBasis ℂ (ProductL2 μ (Fin r))))

def LLFPGBind_chosenBasis (r : ℕ) :
    HilbertBasis (LLFPGBind_chosenIndex μ r) ℂ (ProductL2 μ (Fin r)) :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ (ProductL2 μ (Fin r))))

end Particle

end LiebLiniger.FixedPeriod.Conditional
