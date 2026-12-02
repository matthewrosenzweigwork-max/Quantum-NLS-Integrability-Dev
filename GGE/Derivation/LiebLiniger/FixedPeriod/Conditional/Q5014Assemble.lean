/-
`LLFP-Q5-014`, part 1: the CONTRACT-FREE assembly (support-only, not rooted, no ledger credit).
Source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.1182-1183 (end of the proof of `fld:prop:Haar`):
if a Borel probability `rho` on the product of circles over the ACTIVE indices (`I_n > 0`) has zero expectation of every nonzero finite active-phase character,
then `rho` is the countable product of uniform circle laws.  Steps: a finite active set `s` and an integer vector `ell : s -> Z` are extended by zero to a
finitely supported `ell' : Z ->0 Z` supported on active indices (`LLFPQ5014_extend`); `LLFPPhaseCharacter I ell' = prod_{i in s} theta_i^(ell_i)`; Q5-012
(`finiteTorus_probability_eq_haar_of_fourier`) gives the uniform finite marginals; Q5-013 (`countableTorus_probability_eq_haar`) gives the countable product law.
No Birkhoff hypothesis is used; inactive coordinates are absent from the product (zero actions allowed, including no active index at all).
-/
import LiebLiniger.FixedPeriod.Conditional.Q5007Torus
import LiebLiniger.FixedPeriod.Quantum.CountableTorusHaar

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory
open LiebLiniger.FixedPeriod.FiniteRotations
open LLFPUnitTorusCandidate

section Assemble

variable (I : ℤ → ℝ)

/-- Extension by zero of an integer vector on a finite set `s` of active indices to a finitely supported integer function on `ℤ`. -/
def LLFPQ5014_extend (s : Finset (ActiveAction I)) (ell : s → ℤ) : ℤ →₀ ℤ :=
  Finsupp.mapDomain (fun i : s => (((i : ActiveAction I)) : ℤ)) (Finsupp.equivFunOnFinite.symm ell)

theorem LLFPQ5014_val_injective (s : Finset (ActiveAction I)) :
    Function.Injective (fun i : s => (((i : ActiveAction I)) : ℤ)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem LLFPQ5014_extend_apply (s : Finset (ActiveAction I)) (ell : s → ℤ) (i : s) :
    LLFPQ5014_extend I s ell (((i : ActiveAction I)) : ℤ) = ell i := by
  unfold LLFPQ5014_extend
  exact (Finsupp.mapDomain_apply_of_injective (LLFPQ5014_val_injective I s) (Finsupp.equivFunOnFinite.symm ell) i).trans rfl

theorem LLFPQ5014_extend_apply_of_not (s : Finset (ActiveAction I)) (ell : s → ℤ) (n : ℤ)
    (hn : ∀ i : s, (((i : ActiveAction I)) : ℤ) ≠ n) : LLFPQ5014_extend I s ell n = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, rfl⟩; exact hn i rfl)

theorem LLFPQ5014_extend_active (s : Finset (ActiveAction I)) (ell : s → ℤ) :
    ∀ n ∈ (LLFPQ5014_extend I s ell).support, 0 < I n := by
  intro n hn
  by_cases h : ∃ i : s, (((i : ActiveAction I)) : ℤ) = n
  · obtain ⟨i, rfl⟩ := h
    exact (i : ActiveAction I).2
  · exact absurd (LLFPQ5014_extend_apply_of_not I s ell n fun i hi => h ⟨i, hi⟩)
      (Finsupp.mem_support_iff.mp hn)

theorem LLFPQ5014_extend_ne_zero (s : Finset (ActiveAction I)) (ell : s → ℤ) (h : ell ≠ 0) :
    LLFPQ5014_extend I s ell ≠ 0 := by
  intro h0
  apply h
  funext i
  have := LLFPQ5014_extend_apply I s ell i
  rw [h0] at this
  exact this.symm

/-- The Birkhoff-free phase character of the zero extension is the finite product of integer powers over `s`. -/
theorem LLFPQ5014_phaseCharacter_extend (s : Finset (ActiveAction I)) (ell : s → ℤ) (θ : ActionPhases I) :
    LLFPPhaseCharacter I (LLFPQ5014_extend I s ell) θ = ∏ i : s, ((θ i : Circle) : ℂ) ^ ell i := by
  unfold LLFPPhaseCharacter
  have hsub : (LLFPQ5014_extend I s ell).support ⊆ s.image (fun j : ActiveAction I => (j : ℤ)) := by
    intro n hn
    by_contra hnT
    exact (Finsupp.mem_support_iff.mp hn)
      (LLFPQ5014_extend_apply_of_not I s ell n fun i hi => hnT (Finset.mem_image.mpr ⟨i, i.2, hi⟩))
  rw [Finset.prod_subset hsub (fun n _ hn => by
    rw [Finsupp.notMem_support_iff.mp hn]
    split_ifs <;> simp)]
  rw [Finset.prod_image (fun a _ b _ h => Subtype.ext h), ← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [dite_cond_eq_true (eq_true (i : ActiveAction I).2), LLFPQ5014_extend_apply]

/-- **`LLFP-Q5-014`, contract-free assembly**: a Borel probability `ρ` on the active phase product with zero expectation of every nonzero finite
active-phase character is the countable product of uniform circle laws (`countableCircleHaar`). -/
theorem LLFPQ5014_phaseLaw_eq_haar (ρ : ProbabilityMeasure (ActionPhases I))
    (hchar : ∀ ell : ℤ →₀ ℤ, ell ≠ 0 → (∀ n ∈ ell.support, 0 < I n) →
      ∫ θ, LLFPPhaseCharacter I ell θ ∂(ρ : Measure (ActionPhases I)) = 0) :
    ρ = countableCircleHaar (ActiveAction I) := by
  refine countableTorus_probability_eq_haar (ActiveAction I) ρ fun s => ?_
  refine finiteTorus_probability_eq_haar_of_fourier (finiteCircleMarginal ρ s) fun ell => ?_
  by_cases h : ell = 0
  · subst h
    simp
  rw [if_neg h]
  have hmeas : Measurable (s.restrict : (ActiveAction I → Circle) → (s → Circle)) := Finset.measurable_restrict s
  have hcont : Continuous fun x : s → Circle => ∏ i, ((x i : Circle) : ℂ) ^ ell i := by
    refine continuous_finsetProd _ fun i _ => ?_
    simp only [← Circle.coe_zpow]
    exact continuous_subtype_val.comp ((continuous_apply i).zpow (ell i))
  have hmap : ((finiteCircleMarginal ρ s : ProbabilityMeasure (s → Circle)) : Measure (s → Circle)) =
      Measure.map s.restrict (ρ : Measure (ActionPhases I)) := by
    exact ProbabilityMeasure.toMeasure_map ρ (f := s.restrict)
  rw [hmap, integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
  have := hchar _ (LLFPQ5014_extend_ne_zero I s ell h) (LLFPQ5014_extend_active I s ell)
  simp only [LLFPQ5014_phaseCharacter_extend] at this
  exact this

end Assemble

end LiebLiniger.FixedPeriod.Conditional
