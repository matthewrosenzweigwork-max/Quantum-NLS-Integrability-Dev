import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Recon

/-! LLFP-Q2-010 support: every occupation vector of the larger frame `E` is the join of an
occupation vector of the kept frame and one of the added frame, and the resulting vanishing test. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

variable {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)

theorem exists_nested_decomposition (hE : Orthonormal ℂ E) (n : ℕ)
    (a : RealizedOccupation n (d + k)) :
    ∃ (p q : ℕ) (hpq : p + q = n) (α : RealizedOccupation p d) (γ : RealizedOccupation q k),
      ((modeFactorOccupationBasis (n := n) μ E hE a :
          symmetricSubspace μ (oneParticleModeSpace μ E) n) : SymmetricSector μ n) =
        symCast μ hpq
          (binMul μ p q
            ((modeFactorOccupationBasis (n := p) μ (nestedKeptFrame μ E)
              (nestedKeptFrame_orthonormal μ E hE) α :
              symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) p) :
              SymmetricSector μ p)
            ((modeFactorOccupationBasis (n := q) μ (nestedAddedFrame μ E)
              (nestedAddedFrame_orthonormal μ E hE) γ :
              symmetricSubspace μ (oneParticleModeSpace μ (nestedAddedFrame μ E)) q) :
              SymmetricSector μ q)) := by
  obtain ⟨s, hs⟩ : ∃ s : AllModeOccupation d × AllModeOccupation k,
      s = allModeOccupationSplitEquiv d k ⟨n, a⟩ := ⟨_, rfl⟩
  obtain ⟨⟨p, α⟩, ⟨q, γ⟩⟩ := s
  have hsymm : (allModeOccupationSplitEquiv d k).symm (⟨p, α⟩, ⟨q, γ⟩) = ⟨n, a⟩ := by
    rw [hs]
    exact (allModeOccupationSplitEquiv d k).symm_apply_apply _
  rw [allModeOccupationSplitEquiv_symm] at hsymm
  obtain ⟨hpq, hheq⟩ := Sigma.mk.inj_iff.mp hsymm
  subst hpq
  have ha : nestedOccupationConcat α γ = a := eq_of_heq hheq
  subst ha
  refine ⟨p, q, rfl, α, γ, ?_⟩
  rw [modeFactorOccupationBasis_coe, modeFactorOccupationBasis_coe, modeFactorOccupationBasis_coe]
  exact (binomialSymmetricSectorMultiplication_nested_occupations μ E α γ).symm

theorem tau_vanish (hE : Orthonormal ℂ E) (N p : ℕ) (hp : p < N + 1)
    (f : symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E)) p)
    (t : symmetricSubspace μ (oneParticleModeSpace μ (nestedKeptFrame μ E))ᗮ (N - p))
    (ht : ∀ (q : ℕ) (hq : p + q ≤ N) (γ : RealizedOccupation q k)
      (h : symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ (N - (p + q))),
      inner ℂ (joinAE μ E hE (N - p) q (N - (p + q)) (by omega)
        (modeFactorOccupationBasis (n := q) μ (nestedAddedFrame μ E)
          (nestedAddedFrame_orthonormal μ E hE) γ) h) t = 0)
    (n : ℕ) (hn : n < N + 1) (a : RealizedOccupation n (d + k))
    (c : symmetricSubspace μ (oneParticleModeSpace μ E)ᗮ (N - n)) :
    inner ℂ (fixedNTau μ (nestedKeptFrame μ E) N ⟨p, hp⟩ f t)
      (fixedNTau μ E N ⟨n, hn⟩ (modeFactorOccupationBasis (n := n) μ E hE a) c) = 0 := by
  obtain ⟨p', q', hpq, α, γ, hb⟩ := exists_nested_decomposition μ E hE n a
  subst hpq
  have hb' : modeFactorOccupationBasis (n := p' + q') μ E hE a =
      joinKA μ E p' q'
        (modeFactorOccupationBasis (n := p') μ (nestedKeptFrame μ E)
          (nestedKeptFrame_orthonormal μ E hE) α)
        (modeFactorOccupationBasis (n := q') μ (nestedAddedFrame μ E)
          (nestedAddedFrame_orthonormal μ E hE) γ) := Subtype.ext hb
  rw [hb', fixedNTau_nested μ E hE N p' q' (Nat.lt_succ_iff.mp hn)]
  by_cases hpp : p = p'
  · subst hpp
    rw [fixedNTau_inner]
    have := ht q' (Nat.lt_succ_iff.mp hn) γ c
    rw [inner_eq_zero_symm.mp this, mul_zero]
  · exact fixedNTau_orthogonal μ (nestedKeptFrame μ E) N ⟨p, hp⟩
      ⟨p', Nat.lt_succ_of_le (le_trans (Nat.le_add_right p' q') (Nat.lt_succ_iff.mp hn))⟩
      (fun h => hpp (Fin.mk.inj h)) f _ t _

end LiebLiniger.FixedPeriod.Quantum
end
