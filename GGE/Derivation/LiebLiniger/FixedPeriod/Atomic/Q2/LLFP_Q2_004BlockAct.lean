import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Split
import LiebLiniger.FixedPeriod.Quantum.PhysicalModeObservables

/-! LLFP-Q2-004, step 11: the physical mode observable of Q2-001 acts on a mode/complement
piece by acting on its mode factor. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

local instance q2004BlockFact : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

private theorem q2004_tensor_count_transport (K : Submodule ℂ (Lp ℂ 2 μ))
    (m k N : ℕ) (hdeg : m + k = N) (t : ModeComplementTensorSpace μ K m k) :
    ((Eq.mp
      (congrArg (fun n : ℕ => ModeComplementTensorSpace μ K m k ≃ₗᵢ[ℂ]
        modeCountSector μ K n m) hdeg)
      (modeComplementTensorEquivCount μ K m k)) t : SymmetricSector μ N) =
      symmetricSectorCast μ hdeg (modeComplementMultiplication μ K m k t) := by
  subst N
  rfl

theorem q2004_tensorEquiv_coe {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1))
    (t : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val)) :
    ((fixedNModeTensorEquiv μ e N m t : modeCountSector μ (oneParticleModeSpace μ e) N m.val) :
      SymmetricSector μ N) =
      symmetricSectorCast μ (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt))
        (modeComplementMultiplication μ (oneParticleModeSpace μ e) m.val (N - m.val) t) :=
  q2004_tensor_count_transport μ (oneParticleModeSpace μ e) m.val (N - m.val) N
    (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)) t

theorem q2004_countEquiv_symm_single {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1))
    (z : modeCountSector μ (oneParticleModeSpace μ e) N m.val) :
    (fixedNModeCountEquiv μ e N).symm (lp.single 2 m z) = (z : SymmetricSector μ N) := by
  classical
  letI := oneParticleModeSpace_hasOrthogonalProjection μ e
  exact (modeCountSector_isHilbertSum μ (oneParticleModeSpace μ e) N).linearIsometryEquiv_symm_apply_single z

-- The producer's instance is local to its file; re-expose the same inherited estimate.
local instance q2004CountBoundedSMul {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) :
    ∀ m : Fin (N + 1), IsBoundedSMul ℂ
      (modeCountSector μ (oneParticleModeSpace μ e) N m.val) :=
  fun m => IsBoundedSMul.of_norm_smul_le
    (α := ℂ) (β := modeCountSector μ (oneParticleModeSpace μ e) N m.val)
    (fun (c : ℂ) (x : modeCountSector μ (oneParticleModeSpace μ e) N m.val) => by
      change ‖c • (x : SymmetricSector μ N)‖ ≤ ‖c‖ * ‖(x : SymmetricSector μ N)‖
      exact norm_smul_le c (x : SymmetricSector μ N))

section Act
variable {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ)

theorem q2004_piece_eq_tensorEquiv (m : Fin (N + 1)) (x : symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (y : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
    q2004Piece μ (oneParticleModeSpace μ e) N m.val (N - m.val) (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)) x y =
      ((fixedNModeTensorEquiv μ e N m
        ((x ⊗ₜ[ℂ] y : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
          symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
          ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val)) :
        modeCountSector μ (oneParticleModeSpace μ e) N m.val) : SymmetricSector μ N) :=
  (q2004_tensorEquiv_coe μ e N m _).symm

theorem q2004_countEquiv_coe (m : Fin (N + 1))
    (z : modeCountSector μ (oneParticleModeSpace μ e) N m.val) :
    fixedNModeCountEquiv μ e N (z : SymmetricSector μ N) = lp.single 2 m z := by
  have h := (fixedNModeCountEquiv μ e N).apply_symm_apply (lp.single 2 m z)
  rw [q2004_countEquiv_symm_single μ e N m z] at h
  exact h

theorem q2004_block_apply (mm : Fin (N + 1))
    (Am : symmetricSubspace μ (oneParticleModeSpace μ e) mm.val →L[ℂ] symmetricSubspace μ (oneParticleModeSpace μ e) mm.val)
    (ψ : SymmetricSector μ N) :
    physicalFixedNModeBlockObservable μ e N mm Am ψ =
      (fixedNModeCountEquiv μ e N).symm (lp.single 2 mm
        (fixedNModeTensorEquiv μ e N mm
          (completedTensorLeftObservable
            (F := symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - mm.val)) Am
            ((fixedNModeTensorEquiv μ e N mm).symm (fixedNModeCountEquiv μ e N ψ mm))))) := rfl

theorem q2004_block_self (m : Fin (N + 1))
    (Am : symmetricSubspace μ (oneParticleModeSpace μ e) m.val →L[ℂ]
      symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (t : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val)) :
    physicalFixedNModeBlockObservable μ e N m Am
        ((fixedNModeTensorEquiv μ e N m t : modeCountSector μ (oneParticleModeSpace μ e) N m.val) :
          SymmetricSector μ N) =
      ((fixedNModeTensorEquiv μ e N m
        (completedTensorLeftObservable
          (F := symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) Am t) :
        modeCountSector μ (oneParticleModeSpace μ e) N m.val) : SymmetricSector μ N) := by
  refine (q2004_block_apply μ e N m Am _).trans ?_
  simp only [q2004_countEquiv_coe, lp.single_apply_self, LinearIsometryEquiv.symm_apply_apply]
  exact q2004_countEquiv_symm_single μ e N m _

theorem q2004_block_other (m mm : Fin (N + 1)) (hne : mm ≠ m)
    (Am : symmetricSubspace μ (oneParticleModeSpace μ e) mm.val →L[ℂ]
      symmetricSubspace μ (oneParticleModeSpace μ e) mm.val)
    (t : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val)) :
    physicalFixedNModeBlockObservable μ e N mm Am
        ((fixedNModeTensorEquiv μ e N m t : modeCountSector μ (oneParticleModeSpace μ e) N m.val) :
          SymmetricSector μ N) = 0 := by
  have h2 : (fixedNModeCountEquiv μ e N
      ((fixedNModeTensorEquiv μ e N m t : modeCountSector μ (oneParticleModeSpace μ e) N m.val) :
        SymmetricSector μ N)) mm = 0 := by
    simp only [q2004_countEquiv_coe, lp.single_apply_ne 2 m _ hne]
  let F : modeCountSector μ (oneParticleModeSpace μ e) N mm.val →L[ℂ] SymmetricSector μ N :=
    (fixedNModeCountEquiv μ e N).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((lp.singleContinuousLinearMap ℂ
        (fun k : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N k.val) 2 mm).comp
        ((fixedNModeTensorEquiv μ e N mm).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((completedTensorLeftObservable
            (F := symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - mm.val)) Am).comp
            (fixedNModeTensorEquiv μ e N mm).symm.toContinuousLinearEquiv.toContinuousLinearMap)))
  have hF : ∀ ψ : SymmetricSector μ N, physicalFixedNModeBlockObservable μ e N mm Am ψ =
      F ((fixedNModeCountEquiv μ e N ψ) mm) := fun ψ => rfl
  rw [hF, h2]
  exact F.map_zero

theorem q2004_block_pure (m : Fin (N + 1))
    (Am : symmetricSubspace μ (oneParticleModeSpace μ e) m.val →L[ℂ]
      symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (x : symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (y : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
    physicalFixedNModeBlockObservable μ e N m Am
        ((fixedNModeTensorEquiv μ e N m
          ((x ⊗ₜ[ℂ] y : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
            symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
            ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val)) :
          modeCountSector μ (oneParticleModeSpace μ e) N m.val) : SymmetricSector μ N) =
      ((fixedNModeTensorEquiv μ e N m
        (((Am x) ⊗ₜ[ℂ] y : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
          symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
          ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val)) :
        modeCountSector μ (oneParticleModeSpace μ e) N m.val) : SymmetricSector μ N) := by
  refine (q2004_block_self μ e N m Am _).trans ?_
  have h := completedTensorLeftObservable_tmul
    (F := symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) Am x y
  exact congrArg (fun w => ((fixedNModeTensorEquiv μ e N m w :
    modeCountSector μ (oneParticleModeSpace μ e) N m.val) : SymmetricSector μ N)) h

theorem q2004_obs_apply (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (ψ : SymmetricSector μ N) :
    physicalFixedNModeObservable μ e N A ψ =
      ∑ mm : Fin (N + 1), physicalFixedNModeBlockObservable μ e N mm
        (intrinsicModeObservableBlock μ e A mm.val) ψ := by
  unfold physicalFixedNModeObservable
  exact ContinuousLinearMap.sum_apply _ _ _

theorem q2004_obs_tensor
    (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) (m : Fin (N + 1))
    (x : symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (y : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
    physicalFixedNModeObservable μ e N A
        ((fixedNModeTensorEquiv μ e N m
          ((x ⊗ₜ[ℂ] y : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
            symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
            ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val)) :
          modeCountSector μ (oneParticleModeSpace μ e) N m.val) : SymmetricSector μ N) =
      ((fixedNModeTensorEquiv μ e N m
        (((intrinsicModeObservableBlock μ e A m.val x) ⊗ₜ[ℂ] y :
          symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
          symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
          ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val)) :
        modeCountSector μ (oneParticleModeSpace μ e) N m.val) : SymmetricSector μ N) := by
  classical
  refine (q2004_obs_apply μ e N A _).trans ?_
  have h1 : ∀ mm ∈ (Finset.univ : Finset (Fin (N + 1))), mm ≠ m →
      physicalFixedNModeBlockObservable μ e N mm (intrinsicModeObservableBlock μ e A mm.val)
        ((fixedNModeTensorEquiv μ e N m
          ((x ⊗ₜ[ℂ] y : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
            symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
            ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val)) :
          modeCountSector μ (oneParticleModeSpace μ e) N m.val) : SymmetricSector μ N) = 0 :=
    fun mm _ hne => q2004_block_other μ e N m mm hne _ _
  have h2 : m ∉ (Finset.univ : Finset (Fin (N + 1))) →
      physicalFixedNModeBlockObservable μ e N m (intrinsicModeObservableBlock μ e A m.val)
        ((fixedNModeTensorEquiv μ e N m
          ((x ⊗ₜ[ℂ] y : symmetricSubspace μ (oneParticleModeSpace μ e) m.val ⊗[ℂ]
            symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
            ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val)) :
          modeCountSector μ (oneParticleModeSpace μ e) N m.val) : SymmetricSector μ N) = 0 :=
    fun hnot => absurd (Finset.mem_univ m) hnot
  refine (Finset.sum_eq_single m h1 h2).trans ?_
  exact q2004_block_pure μ e N m _ x y

/-- The physical mode observable acts on a mode/complement piece through its mode factor. -/
theorem q2004_physicalObservable_piece
    (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) (m : Fin (N + 1))
    (x : symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (y : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
    physicalFixedNModeObservable μ e N A
      (q2004Piece μ (oneParticleModeSpace μ e) N m.val (N - m.val)
        (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)) x y) =
      q2004Piece μ (oneParticleModeSpace μ e) N m.val (N - m.val)
        (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt))
        (intrinsicModeObservableBlock μ e A m.val x) y :=
  ((congrArg (physicalFixedNModeObservable μ e N A)
    (q2004_piece_eq_tensorEquiv μ e N m x y)).trans
    (q2004_obs_tensor μ e N A m x y)).trans
    (q2004_piece_eq_tensorEquiv μ e N m (intrinsicModeObservableBlock μ e A m.val x) y).symm

end Act

end LiebLiniger.FixedPeriod.Quantum
end
