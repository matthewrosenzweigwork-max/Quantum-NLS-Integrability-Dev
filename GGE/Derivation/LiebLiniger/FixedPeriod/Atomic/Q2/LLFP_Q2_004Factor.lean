import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004BlockAct
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Alg

/-! LLFP-Q2-004, step 13: on pure powers, the physical N-th sector block of the accepted
Weyl operator `exponentialWeyl` for `f ∈ PH` equals the Q2-001 physical mode observable of the
d-mode Weyl operator. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

private instance q2004FactNormedSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    NormedSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004FactInnerProduct {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    InnerProductSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

theorem q2004Inclusion_single {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (m : ℕ)
    (x : symmetricSubspace μ (oneParticleModeSpace μ e) m) :
    q2004Inclusion μ e (lp.single 2 m x) =
      lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 m (x : SymmetricSector μ m) := by
  apply lp.ext
  funext n
  by_cases h : n = m
  · subst h
    simp [q2004Inclusion_apply]
  · rw [q2004Inclusion_apply, lp.single_apply_ne 2 m _ h,
      lp.single_apply_ne (E := fun n : ℕ => SymmetricSector μ n) 2 m _ h]
    rfl

/-- The `m`-th mode block of the d-mode Weyl operator is the corresponding diagonal sector block
of the physical Weyl operator. -/
theorem q2004_modeBlock_inner {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ)
    (f : oneParticleModeSpace μ e) (m : ℕ) (x y : symmetricSubspace μ (oneParticleModeSpace μ e) m) :
    inner ℂ x (intrinsicModeObservableBlock μ e (q2004ModeWeyl μ e ε f) m y) =
      inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 m (x : SymmetricSector μ m))
        (exponentialWeyl μ ε (f : Lp ℂ 2 μ)
          (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 m (y : SymmetricSector μ m))) := by
  have h1 : inner ℂ x (intrinsicModeObservableBlock μ e (q2004ModeWeyl μ e ε f) m y) =
      inner ℂ (lp.single (E := fun n : ℕ => symmetricSubspace μ (oneParticleModeSpace μ e) n) 2 m x)
        (q2004ModeWeyl μ e ε f (lp.single 2 m y)) := by
    rw [lp.inner_single_left]
    rfl
  rw [h1, q2004ModeWeyl_inner, q2004Inclusion_single, q2004Inclusion_single]

section Pairing
variable {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (N : ℕ)
  (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)

theorem q2004_S2_term (p : oneParticleModeSpace μ e) (q : (oneParticleModeSpace μ e)ᗮ) (m : ℕ)
    (hm : m ≤ N) :
    physicalFixedNModeObservable μ e N A (q2004SplitTerm μ (oneParticleModeSpace μ e) N p q m) =
      q2004Piece μ (oneParticleModeSpace μ e) N m (N - m) (Nat.add_sub_of_le hm)
        (intrinsicModeObservableBlock μ e A m
          (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) m p))
        (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m) q) := by
  unfold q2004SplitTerm
  rw [dif_pos hm]
  exact q2004_physicalObservable_piece μ e N A ⟨m, Nat.lt_succ_of_le hm⟩ _ _

theorem q2004_term_S2term (p' p : oneParticleModeSpace μ e) (q' q : (oneParticleModeSpace μ e)ᗮ)
    (m m' : ℕ) (hm : m ≤ N) (hm' : m' ≤ N) :
    inner ℂ (q2004SplitTerm μ (oneParticleModeSpace μ e) N p' q' m')
      (physicalFixedNModeObservable μ e N A (q2004SplitTerm μ (oneParticleModeSpace μ e) N p q m)) =
      if m' = m then
        inner ℂ (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) m p')
            (intrinsicModeObservableBlock μ e A m
              (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) m p)) *
          inner ℂ (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m) q')
            (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m) q)
      else 0 := by
  rw [q2004_S2_term μ e N A p q m hm]
  unfold q2004SplitTerm
  rw [dif_pos hm']
  by_cases h : m' = m
  · subst h
    rw [if_pos rfl, q2004Piece_inner]
  · rw [if_neg h]
    exact q2004Piece_orthogonal μ (oneParticleModeSpace μ e) N m' (N - m') m (N - m)
      (Nat.add_sub_of_le hm') (Nat.add_sub_of_le hm) h _ _ _ _

theorem q2004_term_value (ε : ℝ) (f : oneParticleModeSpace μ e)
    (p' p : oneParticleModeSpace μ e) (q' q : (oneParticleModeSpace μ e)ᗮ) (m : ℕ) (hm : m ≤ N)
    (hε : 0 ≤ ε) :
    inner ℂ (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) m p')
        (intrinsicModeObservableBlock μ e (q2004ModeWeyl μ e ε f) m
          (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) m p)) *
      inner ℂ (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m) q')
        (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - m) q) =
      q2004DiagCoeff (Complex.exp (-(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2))
        (Complex.I * (Real.sqrt ε : ℂ) * inner ℂ (f : Lp ℂ 2 μ) (p : Lp ℂ 2 μ))
        (inner ℂ (p' : Lp ℂ 2 μ) (p : Lp ℂ 2 μ))
        (Complex.I * (Real.sqrt ε : ℂ) * inner ℂ (p' : Lp ℂ 2 μ) (f : Lp ℂ 2 μ)) m m *
      ((inner ℂ (q' : Lp ℂ 2 μ) (q : Lp ℂ 2 μ)) ^ (N - m) / ((N - m).factorial : ℂ)) := by
  rw [q2004_modeBlock_inner]
  congr 1
  · exact q2004_blockDiag μ ε hε (f : Lp ℂ 2 μ) (p' : Lp ℂ 2 μ) (p : Lp ℂ 2 μ) m
  · exact inner_exponentialSector μ (N - m) (q' : Lp ℂ 2 μ) (q : Lp ℂ 2 μ)

theorem q2004_pure_pairing_pq (ε : ℝ) (hε : 0 ≤ ε) (f : oneParticleModeSpace μ e)
    (p' p : oneParticleModeSpace μ e) (q' q : (oneParticleModeSpace μ e)ᗮ) :
    inner ℂ (exponentialSector μ N ((p' : Lp ℂ 2 μ) + (q' : Lp ℂ 2 μ)))
        (physicalFixedNModeObservable μ e N (q2004ModeWeyl μ e ε f)
          (exponentialSector μ N ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)))) =
      inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N
          (exponentialSector μ N ((p' : Lp ℂ 2 μ) + (q' : Lp ℂ 2 μ))))
        (exponentialWeyl μ ε (f : Lp ℂ 2 μ)
          (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N
            (exponentialSector μ N ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ))))) := by
  classical
  have hfq : inner ℂ (f : Lp ℂ 2 μ) (q : Lp ℂ 2 μ) = 0 :=
    (oneParticleModeSpace μ e).inner_right_of_mem_orthogonal f.property q.property
  have hq'f : inner ℂ (q' : Lp ℂ 2 μ) (f : Lp ℂ 2 μ) = 0 :=
    (oneParticleModeSpace μ e).inner_left_of_mem_orthogonal f.property q'.property
  have hp'q : inner ℂ (p' : Lp ℂ 2 μ) (q : Lp ℂ 2 μ) = 0 :=
    (oneParticleModeSpace μ e).inner_right_of_mem_orthogonal p'.property q.property
  have hq'p : inner ℂ (q' : Lp ℂ 2 μ) (p : Lp ℂ 2 μ) = 0 :=
    (oneParticleModeSpace μ e).inner_left_of_mem_orthogonal p.property q'.property
  -- right-hand side: closed form
  have hu1 : inner ℂ (f : Lp ℂ 2 μ) ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)) =
      inner ℂ (f : Lp ℂ 2 μ) (p : Lp ℂ 2 μ) := by rw [inner_add_right, hfq, add_zero]
  have hu2 : inner ℂ ((p' : Lp ℂ 2 μ) + (q' : Lp ℂ 2 μ)) (f : Lp ℂ 2 μ) =
      inner ℂ (p' : Lp ℂ 2 μ) (f : Lp ℂ 2 μ) := by rw [inner_add_left, hq'f, add_zero]
  have hu3 : inner ℂ ((p' : Lp ℂ 2 μ) + (q' : Lp ℂ 2 μ)) ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)) =
      inner ℂ (p' : Lp ℂ 2 μ) (p : Lp ℂ 2 μ) + inner ℂ (q' : Lp ℂ 2 μ) (q : Lp ℂ 2 μ) := by
    rw [inner_add_left, inner_add_right, inner_add_right, hp'q, hq'p]
    ring
  rw [q2004_blockDiag μ ε hε (f : Lp ℂ 2 μ), hu1, hu2, hu3, q2004DiagCoeff_add,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  -- left-hand side: pieces
  rw [q2004_split μ (oneParticleModeSpace μ e) N p q, q2004_split μ (oneParticleModeSpace μ e) N p' q', map_sum, sum_inner]
  apply Finset.sum_congr rfl
  intro m' hm'
  have hmN' : m' ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')
  rw [inner_sum, Finset.sum_eq_single m']
  · rw [q2004_term_S2term μ e N _ p' p q' q m' m' hmN' hmN', if_pos rfl,
      q2004_term_value μ e N ε f p' p q' q m' hmN' hε]
  · intro m hm hne
    rw [q2004_term_S2term μ e N _ p' p q' q m m' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmN',
      if_neg (Ne.symm hne)]
  · intro hnot
    exact absurd hm' hnot


end Pairing

end LiebLiniger.FixedPeriod.Quantum
end
