import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Claim1
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Phys
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_007

/-! LLFP-Q2-004, step 15: the basis trace of the Q2-001 reduced operator against a bounded
observable `A` of Fock(PH) equals the physical expectation of the Q2-001 physical mode
observable `A_phys`, and therefore (step 14) the physical `<ψ, B_ε(f) ψ>`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ComplexOrder BigOperators
open scoped Classical
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

private instance q2004TrNormedSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    NormedSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004TrInnerProduct {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    InnerProductSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

section GenericTrace
variable {H κ ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι]

/-- The basis trace of a finite matrix operator against a bounded operator. -/
theorem q2004_trace_matrixOperator (b : HilbertBasis κ ℂ H) (g : ι → κ)
    (hg : Function.Injective g) (ρ : Matrix ι ι ℂ) (A : H →L[ℂ] H) :
    (∑' a : κ, inner ℂ (b a) (matrixOperator b g ρ (A (b a)))) =
      ∑ c : ι, ∑ c' : ι, ρ c c' * inner ℂ (b (g c')) (A (b (g c))) := by
  have hon : ∀ a a' : κ, inner ℂ (b a) (b a') = if a = a' then (1 : ℂ) else 0 :=
    fun a a' => orthonormal_iff_ite.mp b.orthonormal a a'
  have hF : ∀ a : κ,
      inner ℂ (b a) (matrixOperator b g ρ (A (b a))) =
        ∑ c, ∑ c', ρ c c' * inner ℂ (b (g c')) (A (b a)) * inner ℂ (b a) (b (g c)) := by
    intro a
    rw [matrixOperator_apply, inner_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro c' _
    rw [inner_smul_right]
  have hsupp : Function.support (fun a : κ =>
      inner ℂ (b a) (matrixOperator b g ρ (A (b a)))) ⊆ Set.range g := by
    intro a ha
    by_contra hnot
    have h0 : inner ℂ (b a) (matrixOperator b g ρ (A (b a))) = 0 := by
      rw [hF]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ => ?_
      have hne : a ≠ g c := fun h => hnot ⟨c, h.symm⟩
      rw [hon]
      simp [hne]
    exact ha h0
  rw [← hg.tsum_eq hsupp, tsum_fintype]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  rw [hF, Finset.sum_eq_single c₀]
  · refine Finset.sum_congr rfl fun c' _ => ?_
    rw [hon]
    simp
  · intro c _ hne
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [hon]
    simp [hg.eq_iff, Ne.symm hne]
  · intro hnot
    exact absurd (Finset.mem_univ c₀) hnot

end GenericTrace

theorem q2004Trace_occupationOperator {ι : Type*} [Fintype ι] {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (g : ι → AllModeOccupation d) (hg : Function.Injective g)
    (ρ : Matrix ι ι ℂ)
    (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) :
    q2004Trace μ e he (occupationOperator μ e he g ρ) A =
      ∑ c : ι, ∑ c' : ι, ρ c c' * inner ℂ (intrinsicAllOccupationBasis μ e he (g c'))
        (A (intrinsicAllOccupationBasis μ e he (g c))) :=
  q2004_trace_matrixOperator (intrinsicAllOccupationBasis μ e he) g hg ρ A

end LiebLiniger.FixedPeriod.Quantum
end
