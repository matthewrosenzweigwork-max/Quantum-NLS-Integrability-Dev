import LiebLiniger.FixedPeriod.Quantum.FixedNReducedMatrix
import Mathlib.Data.Fin.Tuple.Basic

/-! Actual one-particle geometry for the SAME-state nested fixed-N reduction.
The full matrix marginal is not assumed here. The physical next step is the
three-block coherence of the existing binomial spatial multiplication maps.
Source-only author candidate; no compiler run. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Literal kept coordinates of the larger orthonormal frame. -/
def nestedKeptFrame {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ) :
    Fin d → Lp ℂ 2 μ := fun i => E (Fin.castAdd k i)

/-- Literal added coordinates of the same larger orthonormal frame. -/
def nestedAddedFrame {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ) :
    Fin k → Lp ℂ 2 μ := fun i => E (Fin.natAdd d i)

lemma nestedKeptFrame_orthonormal {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)
    (hE : Orthonormal ℂ E) : Orthonormal ℂ (nestedKeptFrame μ E) :=
  hE.comp (Fin.castAdd k) (Fin.castAdd_injective d k)

lemma nestedAddedFrame_orthonormal {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)
    (hE : Orthonormal ℂ E) : Orthonormal ℂ (nestedAddedFrame μ E) := by
  apply hE.comp (Fin.natAdd d)
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  simpa using Nat.add_left_cancel h

/-- The larger physical mode space is literally the sum of kept and added
spans; no abstract identification is introduced. -/
theorem nestedModeSpace_eq_sup {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ) :
    oneParticleModeSpace μ E = oneParticleModeSpace μ (nestedKeptFrame μ E) ⊔
      oneParticleModeSpace μ (nestedAddedFrame μ E) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨Fin.castAdd k i, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨Fin.natAdd d i, rfl⟩

/-- Actual added and kept one-particle spaces are orthogonal. -/
theorem nestedModeSpaces_isOrtho {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)
    (hE : Orthonormal ℂ E) :
    Submodule.IsOrtho (oneParticleModeSpace μ (nestedKeptFrame μ E))
      (oneParticleModeSpace μ (nestedAddedFrame μ E)) := by
  apply Submodule.isOrtho_span.mpr
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  apply hE.inner_eq_zero
  intro hij
  have hh := congrArg Fin.val hij
  have hi := i.isLt
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
  omega

/-- The actual added-mode component of a vector in the kept complement. -/
def nestedAddedComponent {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)
    (x : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ∑ j : Fin k, inner ℂ (E (Fin.natAdd d j)) x • E (Fin.natAdd d j)

lemma nestedAddedComponent_mem {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)
    (x : Lp ℂ 2 μ) :
    nestedAddedComponent μ E x ∈ oneParticleModeSpace μ (nestedAddedFrame μ E) := by
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Removing the actual added-mode orthogonal component from a kept-complement
vector leaves the literal orthogonal complement of the larger mode space.
This is valid for zero kept/added dimensions and uses the same original L². -/
theorem nestedComplementResidual_mem {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)
    (hE : Orthonormal ℂ E) (x : Lp ℂ 2 μ)
    (hx : x ∈ (oneParticleModeSpace μ (nestedKeptFrame μ E))ᗮ) :
    x - nestedAddedComponent μ E x ∈ (oneParticleModeSpace μ E)ᗮ := by
  classical
  have hgen (i : Fin (d + k)) :
      inner ℂ (E i) (x - nestedAddedComponent μ E x) = 0 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hjx : inner ℂ (E (Fin.castAdd k j)) x = 0 :=
        (oneParticleModeSpace μ (nestedKeptFrame μ E)).inner_right_of_mem_orthogonal
          (Submodule.subset_span ⟨j, rfl⟩) hx
      have hcross (q : Fin k) :
          inner ℂ (E (Fin.castAdd k j)) (E (Fin.natAdd d q)) = 0 := by
        apply hE.inner_eq_zero
        intro hij
        have hh := congrArg Fin.val hij
        have hj := j.isLt
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
        omega
      simp only [nestedAddedComponent, inner_sub_right, inner_sum, inner_smul_right,
        hjx, hcross, mul_zero, Finset.sum_const_zero, sub_self]
    · have htail (q : Fin k) :
          inner ℂ (E (Fin.natAdd d j)) (E (Fin.natAdd d q)) = if j = q then 1 else 0 := by
        rw [orthonormal_iff_ite.mp hE]
        congr 1
        apply propext
        constructor
        · intro hij
          apply Fin.ext
          have h := congrArg Fin.val hij
          simpa using Nat.add_left_cancel h
        · exact congrArg (Fin.natAdd d)
      simp only [nestedAddedComponent, inner_sub_right, inner_sum, inner_smul_right, htail]
      simp
  have hle : oneParticleModeSpace μ E ≤
      (innerSL ℂ (x - nestedAddedComponent μ E x)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change inner ℂ (x - nestedAddedComponent μ E x) (E i) = 0
    exact inner_eq_zero_symm.mpr (hgen i)
  exact (Submodule.mem_orthogonal' _ _).mpr (fun u hu => hle hu)

/-- The genuine one-particle complement splits into the actual added modes
and the actual larger complement, rather than an assumed environment. -/
theorem nestedComplement_eq_sup {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)
    (hE : Orthonormal ℂ E) :
    (oneParticleModeSpace μ (nestedKeptFrame μ E))ᗮ =
      oneParticleModeSpace μ (nestedAddedFrame μ E) ⊔ (oneParticleModeSpace μ E)ᗮ := by
  apply le_antisymm
  · intro x hx
    have h1 := nestedAddedComponent_mem μ E x
    have h2 := nestedComplementResidual_mem μ E hE x hx
    have hs := Submodule.add_mem_sup h1 h2
    have hsum : nestedAddedComponent μ E x + (x - nestedAddedComponent μ E x) = x := by
      abel
    rwa [hsum] at hs
  · apply sup_le
    · exact (nestedModeSpaces_isOrtho μ E hE).symm
    · apply Submodule.orthogonal_le
      rw [nestedModeSpace_eq_sup]
      exact le_sup_left

end LiebLiniger.FixedPeriod.Quantum
