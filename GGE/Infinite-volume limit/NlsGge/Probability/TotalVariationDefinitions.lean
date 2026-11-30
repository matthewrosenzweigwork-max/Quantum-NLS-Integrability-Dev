import Mathlib

/-!
# DEF-TV: probability total variation and uniform mutual absolute continuity
(CP7, spec `sections/04_specification_uniqueness.tex`, def:DEF-TV; registry B04 "DEF-TV")

* ALL public definitions are on the source's domain: probability measures, carried as
  `[IsProbabilityMeasure _]` instance arguments (for every member of a family).
* `probabilityTV P Q = sup_D |P(D) - Q(D)|` over measurable events `D` of ONE measurable space.
  It lies in `[0,1]` and equals half the `L¹` distance of densities.
  It is the total variation of the two LAWS on the given measurable space; it is not the `L¹`
  norm of any densities on a common auxiliary space, and no library signed total-variation norm
  is used (Mathlib has none for probability laws at this pin).
* `UniformMutualAC P Q ω` (carriers may depend on the index): one nondecreasing `ω : [0,1] → [0,1]` with `ω 0 = 0` and
  `ω(t) → 0` as `t ↓ 0`, with `P_i(D) ≤ ω(Q_i(D))` and `Q_i(D) ≤ ω(P_i(D))` for every index
  `i` and every measurable `D`.  The function is modelled as `ℝ → ℝ`; only its restriction to
  `[0,1]` is constrained, and for probability measures all arguments lie in `[0,1]`.
No topology is imposed on the measurable space.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace NlsGge.Probability

variable {α : Type*} [MeasurableSpace α]

/-- `d_TV(P,Q) = sup_{D measurable} |P(D) - Q(D)|` (real valued; meaningful for probability
measures, for which the set of values is bounded by one). -/
noncomputable def probabilityTV (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : ℝ :=
  ⨆ D : {D : Set α // MeasurableSet D}, |P.real D.1 - Q.real D.1|

/-- Shape of a mutual absolute-continuity modulus on `[0,1]`: nondecreasing, `[0,1]`-valued,
`ω 0 = 0` and `lim_{t ↓ 0} ω t = 0`. -/
structure IsMutualACModulus (ω : ℝ → ℝ) : Prop where
  mono : MonotoneOn ω (Icc (0 : ℝ) 1)
  mem : ∀ t ∈ Icc (0 : ℝ) 1, ω t ∈ Icc (0 : ℝ) 1
  zero : ω 0 = 0
  tendsto_zero : Tendsto ω (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- `ω` is a common mutual absolute-continuity modulus for the indexed family of pairs
`(P i, Q i)` of measures, the `i`-th pair living on the measurable space `α i` (the carriers may
vary with the member of the family; constant carrier is the special case `α i = α`):
`P i D ≤ ω (Q i D)` and `Q i D ≤ ω (P i D)` for all measurable `D` and all `i`. -/
def UniformMutualAC {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P Q : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (ω : ℝ → ℝ) : Prop :=
  IsMutualACModulus ω ∧
    ∀ (i : ι) (D : Set (α i)), MeasurableSet D →
      (P i).real D ≤ ω ((Q i).real D) ∧ (Q i).real D ≤ ω ((P i).real D)

/-- Modulus for a single pair. -/
def MutualACModulus (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ω : ℝ → ℝ) : Prop :=
  UniformMutualAC (α := fun _ : Unit => α) (fun _ => P) (fun _ => Q) ω

section sanity

variable (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem abs_real_sub_le_one (D : Set α) : |P.real D - Q.real D| ≤ 1 := by
  have h1 : P.real D ≤ 1 := measureReal_le_one
  have h2 : Q.real D ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ P.real D := measureReal_nonneg
  have h4 : 0 ≤ Q.real D := measureReal_nonneg
  rw [abs_le]; constructor <;> linarith

theorem probabilityTV_nonneg : 0 ≤ probabilityTV P Q :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem probabilityTV_le_one : probabilityTV P Q ≤ 1 :=
  Real.iSup_le (fun D => abs_real_sub_le_one P Q D.1) zero_le_one

theorem abs_real_sub_le_probabilityTV {D : Set α} (hD : MeasurableSet D) :
    |P.real D - Q.real D| ≤ probabilityTV P Q :=
  le_ciSup (f := fun D : {D : Set α // MeasurableSet D} => |P.real D.1 - Q.real D.1|)
    ⟨1, by rintro _ ⟨D, rfl⟩; exact abs_real_sub_le_one P Q D.1⟩ ⟨D, hD⟩

theorem probabilityTV_self : probabilityTV P P = 0 := by
  simp [probabilityTV]

end sanity

end NlsGge.Probability
