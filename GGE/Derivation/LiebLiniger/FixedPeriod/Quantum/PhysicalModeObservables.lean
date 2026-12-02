import LiebLiniger.FixedPeriod.Quantum.PhysicalOccupationMatrixUnit

 


noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

section TensorCalculation
variable {E F ι : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Actual bounded tensor-observable expectation, earned from the complete
spatial occupation basis rather than a supplied trace or matrix identity. -/
theorem completedTensor_observable_expectation (b : OrthonormalBasis ι ℂ E)
    (χ : UniformSpace.Completion (E ⊗[ℂ] F)) (A : E →L[ℂ] E) :
    inner ℂ χ (completedTensorLeftObservable (F := F) A χ) =
      ∑ a : ι, ∑ c : ι, inner ℂ (b a) (A (b c)) *
        inner ℂ (finiteTensorBasisEquiv b χ a) (finiteTensorBasisEquiv b χ c) := by
  classical
  have hχ := finiteTensorBasis_reconstruction b χ
  have heq := congrArg₂
    (fun u v : UniformSpace.Completion (E ⊗[ℂ] F) =>
      inner ℂ u (completedTensorLeftObservable (F := F) A v)) hχ hχ
  refine heq.trans ?_
  rw [map_sum, sum_inner]
  simp_rw [inner_sum, completedTensorLeftObservable_tmul,
    UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
end TensorCalculation

private theorem observable_lp_inner_single_same {ι : Type*} [DecidableEq ι]
    {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (i : ι) (a b : G i) :
    inner ℂ (lp.single (E := G) 2 i a) (lp.single (E := G) 2 i b) = inner ℂ a b := by
  rw [lp.inner_single_left]
  exact congrArg (fun v : G i => inner ℂ a v) (lp.single_apply_self (E := G) 2 i b)

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

-- The producer's instance is intentionally local to its file. Re-expose the
-- same earned inherited estimate on this exact dependent count family.
local instance observableCountFamily_isBoundedSMul {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (N : ℕ) :
    ∀ m : Fin (N + 1), IsBoundedSMul ℂ
      (modeCountSector μ (oneParticleModeSpace μ e) N m.val) :=
  fun m => IsBoundedSMul.of_norm_smul_le
    (α := ℂ) (β := modeCountSector μ (oneParticleModeSpace μ e) N m.val)
    (fun (c : ℂ) (x : modeCountSector μ (oneParticleModeSpace μ e) N m.val) => by
      change ‖c • (x : SymmetricSector μ N)‖ ≤ ‖c‖ * ‖(x : SymmetricSector μ N)‖
      exact norm_smul_le c (x : SymmetricSector μ N))

/-- Genuine all-sector Fock space of the original finite-dimensional mode
subspace, with its actual spatial symmetric-sector carrier in every degree.
It is not replaced by an abstract occupation/coefficient space. -/
abbrev IntrinsicFiniteModeFock {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :=
  lp (fun n : ℕ => symmetricSubspace μ (oneParticleModeSpace μ e) n) 2

/-- Actual occupation vectors in the intrinsic PH Fock factor. -/
def intrinsicFixedNOccupationVector {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) (a : FixedNModeOccupationIndex N d) :
    IntrinsicFiniteModeFock μ e :=
  lp.single 2 a.1.val (modeFactorOccupationBasis (n := a.1.val) μ e he a.2)

/-- Actual same-count compression of an arbitrary bounded PH-Fock observable.
Number-changing A is permitted; fixed-total-N expectation uses its equal-count
blocks because the complementary particle number is unchanged. -/
def intrinsicModeObservableBlock {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) (m : ℕ) :
    symmetricSubspace μ (oneParticleModeSpace μ e) m →L[ℂ]
      symmetricSubspace μ (oneParticleModeSpace μ e) m :=
  (lp.evalCLM ℂ (fun n : ℕ => symmetricSubspace μ (oneParticleModeSpace μ e) n) 2 m).comp
    (A.comp (lp.singleContinuousLinearMap ℂ
      (fun n : ℕ => symmetricSubspace μ (oneParticleModeSpace μ e) n) 2 m))

/-- One physical spatial count block with its genuine bounded mode observable,
constructed ONLY through existing physical count/spatial tensor unitaries. -/
def physicalFixedNModeBlockObservable {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (N : ℕ) (m : Fin (N + 1))
    (A : symmetricSubspace μ (oneParticleModeSpace μ e) m.val →L[ℂ]
      symmetricSubspace μ (oneParticleModeSpace μ e) m.val) :
    SymmetricSector μ N →L[ℂ] SymmetricSector μ N :=
  (fixedNModeCountEquiv μ e N).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.singleContinuousLinearMap ℂ
      (fun k : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N k.val) 2 m).comp
      ((fixedNModeTensorEquiv μ e N m).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((completedTensorLeftObservable
          (F := symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) A).comp
          ((fixedNModeTensorEquiv μ e N m).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((lp.evalCLM ℂ
              (fun k : Fin (N + 1) => modeCountSector μ (oneParticleModeSpace μ e) N k.val) 2 m).comp
              (fixedNModeCountEquiv μ e N).toContinuousLinearEquiv.toContinuousLinearMap)))))

/-- The original fixed-N physical compression of any bounded intrinsic mode
observable. Its definition is independent of the new tensor state and rho. -/
def physicalFixedNModeObservable {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ)
    (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) :
    SymmetricSector μ N →L[ℂ] SymmetricSector μ N :=
  ∑ m : Fin (N + 1), physicalFixedNModeBlockObservable μ e N m
    (intrinsicModeObservableBlock μ e A m.val)

/-- Literal intrinsic occupation compression of A, including count-changing
matrix entries. The reduced state will annihilate precisely those entries. -/
def intrinsicModeObservableMatrix {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ)
    (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) :
    Matrix (FixedNModeOccupationIndex N d) (FixedNModeOccupationIndex N d) ℂ :=
  fun a b => inner ℂ (intrinsicFixedNOccupationVector μ e he N a)
    (A (intrinsicFixedNOccupationVector μ e he N b))

/-- Actual physical spatial block expectation, including every offdiagonal
occupation correlation of original psi. -/
theorem physicalFixedNModeBlockObservable_expectation {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ) (m : Fin (N + 1))
    (A : symmetricSubspace μ (oneParticleModeSpace μ e) m.val →L[ℂ]
      symmetricSubspace μ (oneParticleModeSpace μ e) m.val) (ψ : SymmetricSector μ N) :
    inner ℂ ψ (physicalFixedNModeBlockObservable μ e N m A ψ) =
      ∑ α : RealizedOccupation m.val d, ∑ β : RealizedOccupation m.val d,
        inner ℂ (modeFactorOccupationBasis (n := m.val) μ e he α)
          (A (modeFactorOccupationBasis (n := m.val) μ e he β)) *
        fixedNReducedMatrix μ e he N ψ ⟨m, β⟩ ⟨m, α⟩ := by
  classical
  let b : OrthonormalBasis (RealizedOccupation m.val d) ℂ
      (symmetricSubspace μ (oneParticleModeSpace μ e) m.val) :=
    modeFactorOccupationBasis (n := m.val) μ e he
  let χ : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) m.val (N - m.val) :=
    (fixedNModeTensorEquiv μ e N m).symm (fixedNModeCountEquiv μ e N ψ m)
  have hcount : fixedNModeCountEquiv μ e N
      (physicalFixedNModeBlockObservable μ e N m A ψ) =
      lp.single 2 m (fixedNModeTensorEquiv μ e N m (completedTensorLeftObservable A χ)) := by
    simp only [physicalFixedNModeBlockObservable, ContinuousLinearMap.comp_apply]
    exact (fixedNModeCountEquiv μ e N).apply_symm_apply _
  have hcountInner (u v : SymmetricSector μ N) :
      inner ℂ (fixedNModeCountEquiv μ e N u) (fixedNModeCountEquiv μ e N v) =
        inner ℂ u v := by
    simp only [inner_eq_sum_norm_sq_div_four, ← map_add, ← map_sub, ← map_smul,
      (fixedNModeCountEquiv μ e N).norm_map]
  have hc : fixedNModeCountEquiv μ e N ψ m = fixedNModeTensorEquiv μ e N m χ :=
    ((fixedNModeTensorEquiv μ e N m).apply_symm_apply _).symm
  have htensor (u v : ModeComplementTensorSpace μ (oneParticleModeSpace μ e)
      m.val (N - m.val)) :
      inner ℂ (fixedNModeTensorEquiv μ e N m u) (fixedNModeTensorEquiv μ e N m v) =
        inner ℂ u v := by
    have hd (u v : ModeComplementTensorSpace μ (oneParticleModeSpace μ e)
        m.val (N - m.val)) :
        ‖fixedNModeTensorEquiv μ e N m u - fixedNModeTensorEquiv μ e N m v‖ = ‖u - v‖ := by
      simpa only [dist_eq_norm] using (fixedNModeTensorEquiv μ e N m).isometry.dist_eq u v
    simp only [inner_eq_sum_norm_sq_div_four, ← map_add, ← map_smul,
      (fixedNModeTensorEquiv μ e N m).norm_map, hd]
  have hspatial : inner ℂ ψ (physicalFixedNModeBlockObservable μ e N m A ψ) =
      inner ℂ χ (completedTensorLeftObservable A χ) := by
    calc
      _ = inner ℂ (fixedNModeCountEquiv μ e N ψ)
          (fixedNModeCountEquiv μ e N (physicalFixedNModeBlockObservable μ e N m A ψ)) :=
        (hcountInner ψ (physicalFixedNModeBlockObservable μ e N m A ψ)).symm
      _ = inner ℂ (fixedNModeCountEquiv μ e N ψ)
          (lp.single 2 m (fixedNModeTensorEquiv μ e N m (completedTensorLeftObservable A χ))) :=
        congrArg (fun v : lp (fun k : Fin (N + 1) =>
          modeCountSector μ (oneParticleModeSpace μ e) N k.val) 2 =>
          inner ℂ (fixedNModeCountEquiv μ e N ψ) v) hcount
      _ = inner ℂ (fixedNModeCountEquiv μ e N ψ m)
          (fixedNModeTensorEquiv μ e N m (completedTensorLeftObservable A χ)) :=
        lp.inner_single_right m _ _
      _ = inner ℂ (fixedNModeTensorEquiv μ e N m χ)
          (fixedNModeTensorEquiv μ e N m (completedTensorLeftObservable A χ)) :=
        congrArg (fun v : modeCountSector μ (oneParticleModeSpace μ e) N m.val =>
          inner ℂ v (fixedNModeTensorEquiv μ e N m (completedTensorLeftObservable A χ))) hc
      _ = _ := htensor χ (completedTensorLeftObservable A χ)
  have hmatrix : inner ℂ χ (completedTensorLeftObservable A χ) =
      ∑ α : RealizedOccupation m.val d, ∑ β : RealizedOccupation m.val d,
        inner ℂ (b α) (A (b β)) *
          inner ℂ (fixedNModeCoefficients μ e he N ψ m α)
            (fixedNModeCoefficients μ e he N ψ m β) :=
    completedTensor_observable_expectation b χ A
  have hreduced (α β : RealizedOccupation m.val d) :
      inner ℂ (fixedNModeCoefficients μ e he N ψ m α)
        (fixedNModeCoefficients μ e he N ψ m β) =
        fixedNReducedMatrix μ e he N ψ ⟨m, β⟩ ⟨m, α⟩ := by
    symm
    change inner ℂ
      (lp.single (E := fun k : Fin (N + 1) =>
        symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - k.val))
        2 m (fixedNModeCoefficients μ e he N ψ m α))
      (lp.single (E := fun k : Fin (N + 1) =>
        symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - k.val))
        2 m (fixedNModeCoefficients μ e he N ψ m β)) = _
    exact observable_lp_inner_single_same
      (G := fun k : Fin (N + 1) =>
        symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - k.val)) m _ _
  calc
    _ = inner ℂ χ (completedTensorLeftObservable A χ) := hspatial
    _ = _ := hmatrix.trans (by
      apply Finset.sum_congr rfl
      intro α hα
      apply Finset.sum_congr rfl
      intro β hβ
      exact congrArg (fun z : ℂ => inner ℂ (b α) (A (b β)) * z) (hreduced α β))

/-- All bounded observables on the ACTUAL intrinsic PH Fock factor have their
original spatial-state expectation given by the SAME concrete reduced matrix.
No abstract physical expectation or partial-trace identity is a premise. -/
theorem physicalFixedNModeObservable_trace {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) :
    inner ℂ ψ (physicalFixedNModeObservable μ e N A ψ) =
      Matrix.trace (fixedNReducedMatrix μ e he N ψ * intrinsicModeObservableMatrix μ e he N A) := by
  classical
  let R : Matrix (FixedNModeOccupationIndex N d) (FixedNModeOccupationIndex N d) ℂ :=
    fixedNReducedMatrix μ e he N ψ
  let M : Matrix (FixedNModeOccupationIndex N d) (FixedNModeOccupationIndex N d) ℂ :=
    intrinsicModeObservableMatrix μ e he N A
  let b (m : Fin (N + 1)) : RealizedOccupation m.val d →
      symmetricSubspace μ (oneParticleModeSpace μ e) m.val :=
    fun α => (modeFactorOccupationBasis (n := m.val) μ e he α :
      symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
  have hcompress (m : Fin (N + 1)) (α β : RealizedOccupation m.val d) :
      inner ℂ (b m α) (intrinsicModeObservableBlock μ e A m.val (b m β)) =
        M ⟨m, α⟩ ⟨m, β⟩ := by
    change inner ℂ (b m α)
      (A (lp.single (E := fun n : ℕ =>
        symmetricSubspace μ (oneParticleModeSpace μ e) n) 2 m.val (b m β)) m.val) =
      inner ℂ (lp.single (E := fun n : ℕ =>
        symmetricSubspace μ (oneParticleModeSpace μ e) n) 2 m.val (b m α))
        (A (lp.single (E := fun n : ℕ =>
          symmetricSubspace μ (oneParticleModeSpace μ e) n) 2 m.val (b m β)))
    exact (lp.inner_single_left (𝕜 := ℂ)
      (G := fun n : ℕ => symmetricSubspace μ (oneParticleModeSpace μ e) n)
      m.val (b m α)
      (A (lp.single (E := fun n : ℕ =>
        symmetricSubspace μ (oneParticleModeSpace μ e) n) 2 m.val (b m β)))).symm
  have hrows (a : FixedNModeOccupationIndex N d) :
      (∑ z : FixedNModeOccupationIndex N d, R a z * M z a) =
      ∑ β : RealizedOccupation a.1.val d, R a ⟨a.1, β⟩ * M ⟨a.1, β⟩ a := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_single a.1 ?_ ?_
    · intro n hn hna
      apply Finset.sum_eq_zero
      intro β hβ
      have hz : R a ⟨n, β⟩ = 0 :=
        fixedNReducedMatrix_off_count μ e he N ψ a ⟨n, β⟩ (Ne.symm hna)
      exact (congrArg (fun z : ℂ => z * M ⟨n, β⟩ a) hz).trans (zero_mul _)
    · simp
  have hblock (m : Fin (N + 1)) :
      inner ℂ ψ (physicalFixedNModeBlockObservable μ e N m
        (intrinsicModeObservableBlock μ e A m.val) ψ) =
        ∑ α : RealizedOccupation m.val d, ∑ β : RealizedOccupation m.val d,
          M ⟨m, α⟩ ⟨m, β⟩ * R ⟨m, β⟩ ⟨m, α⟩ := by
    have hb := physicalFixedNModeBlockObservable_expectation μ e he N m
      (intrinsicModeObservableBlock μ e A m.val) ψ
    refine hb.trans ?_
    apply Finset.sum_congr rfl
    intro α hα
    apply Finset.sum_congr rfl
    intro β hβ
    exact congrArg (fun z : ℂ => z * R ⟨m, β⟩ ⟨m, α⟩) (hcompress m α β)
  have hleft : inner ℂ ψ (physicalFixedNModeObservable μ e N A ψ) =
      ∑ m : Fin (N + 1), ∑ α : RealizedOccupation m.val d, ∑ β : RealizedOccupation m.val d,
        M ⟨m, α⟩ ⟨m, β⟩ * R ⟨m, β⟩ ⟨m, α⟩ := by
    have hs : physicalFixedNModeObservable μ e N A ψ =
        ∑ m : Fin (N + 1), physicalFixedNModeBlockObservable μ e N m
          (intrinsicModeObservableBlock μ e A m.val) ψ := by
      rw [physicalFixedNModeObservable, ContinuousLinearMap.sum_apply]
    calc
      _ = inner ℂ ψ (∑ m : Fin (N + 1), physicalFixedNModeBlockObservable μ e N m
          (intrinsicModeObservableBlock μ e A m.val) ψ) :=
        congrArg (fun v : SymmetricSector μ N => inner ℂ ψ v) hs
      _ = ∑ m : Fin (N + 1), inner ℂ ψ (physicalFixedNModeBlockObservable μ e N m
          (intrinsicModeObservableBlock μ e A m.val) ψ) := inner_sum _ _ _
      _ = _ := Finset.sum_congr rfl (fun m hm => hblock m)
  have htrace : Matrix.trace (R * M) =
      ∑ m : Fin (N + 1), ∑ α : RealizedOccupation m.val d, ∑ β : RealizedOccupation m.val d,
        R ⟨m, α⟩ ⟨m, β⟩ * M ⟨m, β⟩ ⟨m, α⟩ := by
    change (∑ a : FixedNModeOccupationIndex N d,
      ∑ z : FixedNModeOccupationIndex N d, R a z * M z a) = _
    calc
      _ = ∑ a : FixedNModeOccupationIndex N d, ∑ β : RealizedOccupation a.1.val d,
          R a ⟨a.1, β⟩ * M ⟨a.1, β⟩ a :=
        Finset.sum_congr rfl (fun a ha => hrows a)
      _ = _ := by rw [Fintype.sum_sigma]
  refine hleft.trans (Eq.trans ?_ htrace.symm)
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α hα
  apply Finset.sum_congr rfl
  intro β hβ
  exact mul_comm _ _

end LiebLiniger.FixedPeriod.Quantum
