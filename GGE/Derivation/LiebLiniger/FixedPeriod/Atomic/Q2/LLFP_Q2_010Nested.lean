import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Join

/-! LLFP-Q2-010 support: nested frame geometry `E = K ⊔ A`, the joins, and the three-block
coherence of the fixed-N tensor charts of `K` and `E`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Containment of the symmetric tensor subspaces (as in `symmetricSubspace_mono`). -/
theorem symmetricSubspace_mono' {K J : Submodule ℂ (Lp ℂ 2 μ)}
    (hKJ : K ≤ J) (n : ℕ) : symmetricSubspace μ K n ≤ symmetricSubspace μ J n := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro ψ ⟨u, rfl⟩
  exact Submodule.subset_span ⟨(fun i => (⟨u i, hKJ (u i).property⟩ : J)), rfl⟩

theorem fixedNTau_eq {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ) (m : Fin (N + 1))
    (f : symmetricSubspace μ (oneParticleModeSpace μ e) m.val)
    (w : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m.val)) :
    fixedNTau μ e N m f w =
      symCast μ (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt))
        (binMul μ m.val (N - m.val) (f : SymmetricSector μ m.val)
          (w : SymmetricSector μ (N - m.val))) :=
  fixedNModeTensorEquiv_tmul μ e N m f w

variable {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)

theorem nestedKept_le (E : Fin (d + k) → Lp ℂ 2 μ) :
    oneParticleModeSpace μ (nestedKeptFrame μ E) ≤ oneParticleModeSpace μ E := by
  rw [nestedModeSpace_eq_sup μ E]
  exact le_sup_left

theorem nestedAdded_le (E : Fin (d + k) → Lp ℂ 2 μ) :
    oneParticleModeSpace μ (nestedAddedFrame μ E) ≤ oneParticleModeSpace μ E := by
  rw [nestedModeSpace_eq_sup μ E]
  exact le_sup_right

theorem nestedAdded_le_kept_orthogonal (E : Fin (d + k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E) :
    oneParticleModeSpace μ (nestedAddedFrame μ E) ≤
      (oneParticleModeSpace μ (nestedKeptFrame μ E))ᗮ := by
  rw [← Submodule.isOrtho_iff_le]
  unfold oneParticleModeSpace
  apply Submodule.isOrtho_span.mpr
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have hne : (Fin.natAdd d i : Fin (d + k)) ≠ Fin.castAdd k j := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    have hj := j.isLt
    omega
  exact hE.inner_eq_zero hne

/-- Join of a kept-mode block and an added-mode block, as a block of the larger mode space. -/
def joinKA (p q : ℕ)
    (f : symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) p)
    (g : symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q) :
    symmetricSubspace μ (oneParticleModeSpace μ E) (p + q) :=
  ⟨binMul μ p q (f : SymmetricSector μ p) (g : SymmetricSector μ q),
    binomialMult_mem_symmetricSubspace μ _ p q _ _
      (symmetricSubspace_mono' μ (nestedKept_le μ E) p f.2)
      (symmetricSubspace_mono' μ (nestedAdded_le μ E) q g.2)⟩

/-- Join of an added-mode block and an `E`-complement block, as a block of the `K`-complement. -/
def joinAE (hE : Orthonormal ℂ E) (n q r : ℕ) (hr : q + r = n)
    (g : symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q)
    (h : symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ r) :
    symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E))ᗮ n :=
  ⟨symCast μ hr (binMul μ q r (g : SymmetricSector μ q) (h : SymmetricSector μ r)),
    symCast_mem μ hr _ _
      (binomialMult_mem_symmetricSubspace μ _ q r _ _
        (symmetricSubspace_mono' μ (nestedAdded_le_kept_orthogonal μ E hE) q g.2)
        (symmetricSubspace_mono' μ (Submodule.orthogonal_le (nestedKept_le μ E)) r h.2))⟩

/-- Three-block coherence of the fixed-N charts of `E` and of its kept frame `K`. -/
theorem fixedNTau_nested (hE : Orthonormal ℂ E) (N p q : ℕ) (hpq : p + q ≤ N)
    (f : symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) p)
    (g : symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q)
    (h : symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ (N - (p + q))) :
    fixedNTau μ E N ⟨p + q, Nat.lt_succ_of_le hpq⟩ (joinKA μ E p q f g) h =
      fixedNTau μ (nestedKeptFrame μ E) N ⟨p, Nat.lt_succ_of_le (le_trans (Nat.le_add_right p q) hpq)⟩ f
        (joinAE μ E hE (N - p) q (N - (p + q)) (by omega) g h) := by
  rw [fixedNTau_eq, fixedNTau_eq]
  change symCast μ _ (binMul μ (p + q) (N - (p + q)) (binMul μ p q (f : SymmetricSector μ p)
      (g : SymmetricSector μ q)) (h : SymmetricSector μ (N - (p + q)))) =
    symCast μ _ (binMul μ p (N - p) (f : SymmetricSector μ p)
      (symCast μ (by omega) (binMul μ q (N - (p + q)) (g : SymmetricSector μ q)
        (h : SymmetricSector μ (N - (p + q))))))
  rw [binMul_symCast_right, binMul_assoc, symCast_symCast, symCast_symCast]

theorem joinAE_inner_same (hE : Orthonormal ℂ E) (n q r : ℕ) (hr : q + r = n)
    (g g' : symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q)
    (h h' : symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ r) :
    inner ℂ (joinAE μ E hE n q r hr g h) (joinAE μ E hE n q r hr g' h') =
      inner ℂ g g' * inner ℂ h h' := by
  have hA : (symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ r) ≤
      symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E))ᗮ r :=
    symmetricSubspace_mono' μ (Submodule.orthogonal_le (nestedAdded_le μ E)) r
  have h1 := binMul_inner_modeComplement μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q r g g'
    ⟨(h : SymmetricSector μ r), hA h.2⟩ ⟨(h' : SymmetricSector μ r), hA h'.2⟩
  have h2 : inner ℂ (joinAE μ E hE n q r hr g h) (joinAE μ E hE n q r hr g' h') =
      inner ℂ (binMul μ q r (g : SymmetricSector μ q) (h : SymmetricSector μ r))
        (binMul μ q r (g' : SymmetricSector μ q) (h' : SymmetricSector μ r)) :=
    symCast_inner μ hr _ _
  exact h2.trans h1

theorem joinAE_inner_ne (hE : Orthonormal ℂ E) (n q r q' r' : ℕ) (hr : q + r = n)
    (hr' : q' + r' = n) (hq : q ≠ q')
    (g : symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q)
    (g' : symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q')
    (h : symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ r)
    (h' : symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ r') :
    inner ℂ (joinAE μ E hE n q r hr g h) (joinAE μ E hE n q' r' hr' g' h') = 0 := by
  have hA : ∀ s, (symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ s) ≤
      symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E))ᗮ s := fun s =>
    symmetricSubspace_mono' μ (Submodule.orthogonal_le (nestedAdded_le μ E)) s
  have hx : symCast μ hr (binMul μ q r (g : SymmetricSector μ q) (h : SymmetricSector μ r)) ∈
      modeCountSector μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) n q :=
    symCast_mem_count μ hr _ q _
      (binMul_mem_count μ _ q r g ⟨(h : SymmetricSector μ r), hA r h.2⟩)
  have hy : symCast μ hr' (binMul μ q' r' (g' : SymmetricSector μ q') (h' : SymmetricSector μ r')) ∈
      modeCountSector μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) n q' :=
    symCast_mem_count μ hr' _ q' _
      (binMul_mem_count μ _ q' r' g' ⟨(h' : SymmetricSector μ r'), hA r' h'.2⟩)
  have hq1 : q < n + 1 := by omega
  have hq2 : q' < n + 1 := by omega
  have hne : (⟨q, hq1⟩ : Fin (n + 1)) ≠ ⟨q', hq2⟩ := fun h => hq (Fin.mk.inj h)
  exact (modeCountSector_orthogonal μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) n) hne
    ⟨_, hx⟩ ⟨_, hy⟩

end LiebLiniger.FixedPeriod.Quantum
end
