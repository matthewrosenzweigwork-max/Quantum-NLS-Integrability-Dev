import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Vanish

/-! LLFP-Q2-010: the Parseval identity between the kept-frame partial inner product and the
larger-frame partial inner products,
`‖κ^K_p(f)‖² = ∑_{q,γ} ‖κ^E_{p+q}(f ∨ b_γ)‖²`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]
variable {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)

theorem kappa_nested (hE : Orthonormal ℂ E) (N p q : ℕ) (hpq : p + q ≤ N) (ψ : SymmetricSector μ N)
    (f : symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) p)
    (g : symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q)
    (h : symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ (N - (p + q))) :
    inner ℂ h (fixedNKappa μ E hE N ψ ⟨p + q, Nat.lt_succ_of_le hpq⟩ (joinKA μ E p q f g)) =
      inner ℂ (joinAE μ E hE (N - p) q (N - (p + q)) (by omega) g h)
        (fixedNKappa μ (nestedKeptFrame μ E) (nestedKeptFrame_orthonormal μ E hE) N ψ
          ⟨p, Nat.lt_succ_of_le (le_trans (Nat.le_add_right p q) hpq)⟩ f) := by
  have e1 := fixedNKappa_inner μ E hE N ψ ⟨p + q, Nat.lt_succ_of_le hpq⟩ (joinKA μ E p q f g) h
  have e2 := fixedNKappa_inner μ (nestedKeptFrame μ E) (nestedKeptFrame_orthonormal μ E hE) N ψ
    ⟨p, Nat.lt_succ_of_le (le_trans (Nat.le_add_right p q) hpq)⟩ f
    (joinAE μ E hE (N - p) q (N - (p + q)) (by omega) g h)
  exact e1.trans ((congrArg (fun z => inner ℂ z ψ) (fixedNTau_nested μ E hE N p q hpq f g h)).trans
    e2.symm)

/-- The occupation basis of the added-mode symmetric space. -/
abbrev bAdd (hE : Orthonormal ℂ E) (q : ℕ) :
    OrthonormalBasis (RealizedOccupation q k) ℂ
      (symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q) :=
  modeFactorOccupationBasis (n := q) μ (nestedAddedFrame μ E) (nestedAddedFrame_orthonormal μ E hE)

/-- The join `h ↦ b_γ ∨ h` with fixed added-mode occupation `γ` of count `q`. -/
def Jfix (hE : Orthonormal ℂ E) (N p : ℕ) (q : Fin (N - p + 1)) (γ : RealizedOccupation q.val k)
    (h : symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ (N - (p + q.val))) :
    symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E))ᗮ (N - p) :=
  joinAE μ E hE (N - p) q.val (N - (p + q.val)) (by have := q.isLt; omega)
    (bAdd μ E hE q.val γ) h

/-- The larger-frame partial inner product of the join `f ∨ b_γ`. -/
def Yfix (hE : Orthonormal ℂ E) (N p : ℕ) (hp : p ≤ N) (ψ : SymmetricSector μ N)
    (f : symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) p)
    (q : Fin (N - p + 1)) (γ : RealizedOccupation q.val k) :
    symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ (N - (p + q.val)) :=
  fixedNKappa μ E hE N ψ ⟨p + q.val, by have := q.isLt; omega⟩
    (joinKA μ E p q.val f (bAdd μ E hE q.val γ))

theorem fixedN_nested_parseval (hE : Orthonormal ℂ E) (N p : ℕ) (hp : p ≤ N)
    (ψ : SymmetricSector μ N)
    (f : symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) p) :
    ‖fixedNKappa μ (nestedKeptFrame μ E) (nestedKeptFrame_orthonormal μ E hE) N ψ
        ⟨p, Nat.lt_succ_of_le hp⟩ f‖ ^ 2 =
      ∑ q : Fin (N - p + 1), ∑ γ : RealizedOccupation q.val k,
        ‖Yfix μ E hE N p hp ψ f q γ‖ ^ 2 := by
  classical
  let u := fixedNKappa μ (nestedKeptFrame μ E) (nestedKeptFrame_orthonormal μ E hE) N ψ
    ⟨p, Nat.lt_succ_of_le hp⟩ f
  let u' : symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E))ᗮ (N - p) :=
    ∑ q : Fin (N - p + 1), ∑ γ : RealizedOccupation q.val k,
      Jfix μ E hE N p q γ (Yfix μ E hE N p hp ψ f q γ)
  have ha : ∀ (q : Fin (N - p + 1)) (γ : RealizedOccupation q.val k)
      (h : symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ (N - (p + q.val))),
      inner ℂ (Jfix μ E hE N p q γ h) u = inner ℂ h (Yfix μ E hE N p hp ψ f q γ) := by
    intro q γ h
    have hq := q.isLt
    exact (kappa_nested μ E hE N p q.val (by omega) ψ f (bAdd μ E hE q.val γ) h).symm
  have hb : ∀ (q : Fin (N - p + 1)) (γ : RealizedOccupation q.val k)
      (h : symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ (N - (p + q.val))),
      inner ℂ (Jfix μ E hE N p q γ h) u' = inner ℂ h (Yfix μ E hE N p hp ψ f q γ) := by
    intro q γ h
    have hon := orthonormal_iff_ite.mp (bAdd μ E hE q.val).orthonormal
    change inner ℂ (Jfix μ E hE N p q γ h) (∑ q' : Fin (N - p + 1),
      ∑ γ' : RealizedOccupation q'.val k,
        Jfix μ E hE N p q' γ' (Yfix μ E hE N p hp ψ f q' γ')) = _
    rw [inner_sum, Finset.sum_eq_single q]
    · rw [inner_sum, Finset.sum_eq_single γ]
      · unfold Jfix
        rw [joinAE_inner_same, hon γ γ]
        simp
      · intro γ' _ hγ'
        unfold Jfix
        rw [joinAE_inner_same, hon γ γ']
        simp [Ne.symm hγ']
      · intro h; exact absurd (Finset.mem_univ γ) h
    · intro q' _ hq'
      rw [inner_sum]
      refine Finset.sum_eq_zero fun γ' _ => ?_
      unfold Jfix
      exact joinAE_inner_ne μ E hE (N - p) q.val _ q'.val _ _ _ (fun h => hq' (Fin.ext h.symm))
        _ _ _ _
    · intro h; exact absurd (Finset.mem_univ q) h
  -- t = u - u' is orthogonal to every join
  have ht : ∀ (q : Fin (N - p + 1)) (γ : RealizedOccupation q.val k)
      (h : symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ (N - (p + q.val))),
      inner ℂ (Jfix μ E hE N p q γ h) (u - u') = 0 := by
    intro q γ h
    rw [inner_sub_right, ha, hb, sub_self]
  have hut : inner ℂ (u - u') u = 0 := by
    have h1 := fixedNKappa_inner μ (nestedKeptFrame μ E) (nestedKeptFrame_orthonormal μ E hE) N ψ
      ⟨p, Nat.lt_succ_of_le hp⟩ f (u - u')
    refine h1.trans ?_
    apply inner_state_eq_zero μ E hE N ψ
    intro n hn a c
    refine tau_vanish μ E hE N p (Nat.lt_succ_of_le hp) f (u - u') ?_ n hn a c
    intro q hq γ h
    exact ht ⟨q, by omega⟩ γ h
  have htu' : inner ℂ (u - u') u' = 0 := by
    change inner ℂ (u - u') (∑ q : Fin (N - p + 1), ∑ γ : RealizedOccupation q.val k,
        Jfix μ E hE N p q γ (Yfix μ E hE N p hp ψ f q γ)) = 0
    rw [inner_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [← inner_conj_symm, ht, map_zero]
  have htt : u = u' := by
    have h0 : inner ℂ (u - u') (u - u') = 0 := by
      rw [inner_sub_right, hut, htu', sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  -- Parseval
  have hnorm : inner ℂ u u = ∑ q : Fin (N - p + 1), ∑ γ : RealizedOccupation q.val k,
      ((‖Yfix μ E hE N p hp ψ f q γ‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : inner ℂ u u = inner ℂ u u' := by rw [← htt]
    rw [h1]
    change inner ℂ u (∑ q : Fin (N - p + 1), ∑ γ : RealizedOccupation q.val k,
        Jfix μ E hE N p q γ (Yfix μ E hE N p hp ψ f q γ)) = _
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← inner_conj_symm, ha, inner_self_eq_norm_sq_to_K]
    simp
  have h2 : ((‖u‖ ^ 2 : ℝ) : ℂ) = inner ℂ u u := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have h3 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ((∑ q : Fin (N - p + 1), ∑ γ : RealizedOccupation q.val k,
        ‖Yfix μ E hE N p hp ψ f q γ‖ ^ 2 : ℝ) : ℂ) := by
    refine (h2.trans hnorm).trans ?_
    simp only [Complex.ofReal_sum]
  exact Complex.ofReal_injective h3

end LiebLiniger.FixedPeriod.Quantum
end
