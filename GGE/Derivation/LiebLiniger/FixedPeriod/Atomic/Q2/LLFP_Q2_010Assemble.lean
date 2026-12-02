import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Component
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Limit

/-! LLFP-Q2-010: the fixed-N reduced operator of the kept frame is the Q2-003 intrinsic partial
trace of the fixed-N reduced operator of the larger frame, for the same state. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]
variable {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)

/-- Triangular summand: the squared larger-frame partial inner product of the join of the
kept block `x_p` with the added occupation `b_γ` of count `q`. -/
def Tn (hE : Orthonormal ℂ E) (N : ℕ) (ψ : SymmetricSector μ N)
    (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (q : ℕ) (γ : RealizedOccupation q k)
    (p : ℕ) : ℝ :=
  if h : p + q ≤ N then
    ‖fixedNKappa μ E hE N ψ ⟨p + q, Nat.lt_succ_of_le h⟩
      (joinKA μ E p q (x p) (bAdd μ E hE q γ))‖ ^ 2
  else 0

theorem fixedNKappa_zero {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (ψ : SymmetricSector μ N) (m : Fin (N + 1)) :
    fixedNKappa μ e he N ψ m 0 = 0 := by
  unfold fixedNKappa
  simp

theorem nestedFockJoin_quadratic (hE : Orthonormal ℂ E) (N : ℕ) (ψ : SymmetricSector μ N)
    (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (q : ℕ) (γ : RealizedOccupation q k) :
    (inner ℂ (nestedFockJoin μ E hE x ⟨q, γ⟩)
        (intrinsicFixedNReducedOperator μ E hE N ψ (nestedFockJoin μ E hE x ⟨q, γ⟩))).re =
      ∑ p ∈ Finset.range (N + 1), Tn μ E hE N ψ x q γ p := by
  classical
  rw [fixedNReduced_quadratic_re]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin (N + 1) => q ≤ m.val)]
  have h0 : ∑ m ∈ Finset.univ.filter (fun m : Fin (N + 1) => ¬ q ≤ m.val),
      ‖fixedNKappa μ E hE N ψ m ((nestedFockJoin μ E hE x ⟨q, γ⟩) m.val)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hq : ¬ q ≤ m.val := (Finset.mem_filter.mp hm).2
    rw [nestedFockJoin_component_lt μ E hE x q m.val (by omega) γ, fixedNKappa_zero]
    simp
  rw [h0, add_zero]
  have hsub : ∑ p ∈ Finset.range (N + 1), Tn μ E hE N ψ x q γ p =
      ∑ p ∈ Finset.range (N + 1 - q), Tn μ E hE N ψ x q γ p := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      simp only [Finset.mem_range] at hp ⊢
      omega
    · intro p hp hp'
      simp only [Finset.mem_range] at hp hp'
      simp only [Tn]
      rw [dif_neg (by omega)]
  rw [hsub]
  symm
  refine Finset.sum_bij (fun p hp => (⟨p + q, by simp only [Finset.mem_range] at hp; omega⟩ :
    Fin (N + 1))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro a _ b _ h
    have := congrArg Fin.val h
    simp only at this
    omega
  · intro m hm
    have hq : q ≤ m.val := (Finset.mem_filter.mp hm).2
    refine ⟨m.val - q, ?_, ?_⟩
    · simp only [Finset.mem_range]
      have := m.isLt
      omega
    · apply Fin.ext
      simp only
      omega
  · intro p hp
    simp only [Finset.mem_range] at hp
    have hpq : p + q ≤ N := by omega
    simp only [Tn]
    rw [dif_pos hpq]
    show _ = ‖fixedNKappa μ E hE N ψ ⟨p + q, _⟩ ((nestedFockJoin μ E hE x ⟨q, γ⟩) (p + q))‖ ^ 2
    rw [nestedFockJoin_component]

theorem Tn_nonneg (hE : Orthonormal ℂ E) (N : ℕ) (ψ : SymmetricSector μ N)
    (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (q : ℕ) (γ : RealizedOccupation q k)
    (p : ℕ) : 0 ≤ Tn μ E hE N ψ x q γ p := by
  unfold Tn
  split_ifs
  · positivity
  · exact le_refl _

theorem Tn_eq_zero (hE : Orthonormal ℂ E) (N : ℕ) (ψ : SymmetricSector μ N)
    (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (q : ℕ) (γ : RealizedOccupation q k)
    (p : ℕ) (h : N < p + q) : Tn μ E hE N ψ x q γ p = 0 := by
  unfold Tn
  rw [dif_neg (by omega)]

theorem keptQuadratic_eq_triangle (hE : Orthonormal ℂ E) (N : ℕ) (ψ : SymmetricSector μ N)
    (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) :
    (inner ℂ x (intrinsicFixedNReducedOperator μ (nestedKeptFrame μ E)
        (nestedKeptFrame_orthonormal μ E hE) N ψ x)).re =
      ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        ∑ γ : RealizedOccupation q k, Tn μ E hE N ψ x q γ p := by
  classical
  rw [fixedNReduced_quadratic_re]
  let h : ℕ → ℝ := fun p => ∑ q ∈ Finset.range (N + 1),
    ∑ γ : RealizedOccupation q k, Tn μ E hE N ψ x q γ p
  have hh : ∀ p : Fin (N + 1), ‖fixedNKappa μ (nestedKeptFrame μ E)
      (nestedKeptFrame_orthonormal μ E hE) N ψ p (x p.val)‖ ^ 2 = h p.val := by
    intro p
    have hp : p.val ≤ N := Nat.lt_succ_iff.mp p.isLt
    have hP := fixedN_nested_parseval μ E hE N p.val hp ψ (x p.val)
    have hP' : ‖fixedNKappa μ (nestedKeptFrame μ E) (nestedKeptFrame_orthonormal μ E hE) N ψ p
        (x p.val)‖ ^ 2 = _ := hP
    refine hP'.trans ?_
    let F : ℕ → ℝ := fun q => ∑ γ : RealizedOccupation q k, Tn μ E hE N ψ x q γ p.val
    have hF : ∀ q : Fin (N - p.val + 1), ∑ γ : RealizedOccupation q.val k,
        ‖Yfix μ E hE N p.val hp ψ (x p.val) q γ‖ ^ 2 = F q.val := by
      intro q
      have hq := q.isLt
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Tn, Yfix]
      rw [dif_pos (by omega)]
    rw [Finset.sum_congr rfl fun q _ => hF q]
    rw [Fin.sum_univ_eq_sum_range F (N - p.val + 1)]
    show _ = ∑ q ∈ Finset.range (N + 1), F q
    refine Finset.sum_subset ?_ ?_
    · intro q hq
      simp only [Finset.mem_range] at hq ⊢
      omega
    · intro q hq hq'
      simp only [Finset.mem_range] at hq hq'
      refine Finset.sum_eq_zero fun γ _ => ?_
      exact Tn_eq_zero μ E hE N ψ x q γ p.val (by omega)
  rw [Finset.sum_congr rfl fun p _ => hh p]
  exact Fin.sum_univ_eq_sum_range h (N + 1)

theorem nestedPartialTrace_core (hE : Orthonormal ℂ E) (N : ℕ)
    (ψ : SymmetricSector μ N) (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) :
    ENNReal.ofReal (inner ℂ x (intrinsicFixedNReducedOperator μ (nestedKeptFrame μ E)
      (nestedKeptFrame_orthonormal μ E hE) N ψ x)).re =
    ∑' γ : AllModeOccupation k, ENNReal.ofReal (inner ℂ (nestedFockJoin μ E hE x γ)
      (intrinsicFixedNReducedOperator μ E hE N ψ (nestedFockJoin μ E hE x γ))).re := by
  classical
  have hterm : ∀ γ : AllModeOccupation k,
      ENNReal.ofReal (inner ℂ (nestedFockJoin μ E hE x γ)
        (intrinsicFixedNReducedOperator μ E hE N ψ (nestedFockJoin μ E hE x γ))).re =
      ENNReal.ofReal (∑ p ∈ Finset.range (N + 1), Tn μ E hE N ψ x γ.1 γ.2 p) := by
    rintro ⟨q, γq⟩
    rw [nestedFockJoin_quadratic]
  refine Eq.trans ?_ (tsum_congr hterm).symm
  rw [ENNReal.tsum_sigma']
  have hzero : ∀ q : ℕ, q ∉ Finset.range (N + 1) →
      ∑' γq : RealizedOccupation q k,
        ENNReal.ofReal (∑ p ∈ Finset.range (N + 1), Tn μ E hE N ψ x q γq p) = 0 := by
    intro q hq
    simp only [Finset.mem_range, not_lt] at hq
    refine ENNReal.tsum_eq_zero.mpr fun γq => ?_
    rw [Finset.sum_eq_zero fun p hp => Tn_eq_zero μ E hE N ψ x q γq p (by
      simp only [Finset.mem_range] at hp; omega)]
    simp
  rw [tsum_eq_sum hzero]
  simp only [tsum_fintype]
  rw [keptQuadratic_eq_triangle μ E hE N ψ x]
  have hnn : ∀ q (γq : RealizedOccupation q k),
      0 ≤ ∑ p ∈ Finset.range (N + 1), Tn μ E hE N ψ x q γq p :=
    fun q γq => Finset.sum_nonneg fun p _ => Tn_nonneg μ E hE N ψ x q γq p
  have h1 : ∀ q ∈ Finset.range (N + 1), ∑ γq : RealizedOccupation q k,
      ENNReal.ofReal (∑ p ∈ Finset.range (N + 1), Tn μ E hE N ψ x q γq p) =
      ENNReal.ofReal (∑ γq : RealizedOccupation q k,
        ∑ p ∈ Finset.range (N + 1), Tn μ E hE N ψ x q γq p) :=
    fun q _ => (ENNReal.ofReal_sum_of_nonneg (fun γq _ => hnn q γq)).symm
  rw [Finset.sum_congr rfl h1,
    ← ENNReal.ofReal_sum_of_nonneg (fun q _ => Finset.sum_nonneg fun γq _ => hnn q γq)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]

end LiebLiniger.FixedPeriod.Quantum
end
