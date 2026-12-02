import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_011Kolmogorov

/-! LLFP-Q2-011: projective extension of a consistent family of finite-dimensional laws.

Source (frozen TeX line 1021): a consistent family of finite-dimensional Borel probabilities
`ν_d` on `ℂ^d` (with `ν_d` the coordinate projection of `ν_e` for `d ≤ e`) has a unique
probability on `ℂ^ℕ` whose first `d` coordinates have law `ν_d`.

Route. The existence part is the countable Ionescu-Tulcea/Kolmogorov extension proved in
`LLFP_Q2_011Kolmogorov` (`LLFPQ2011.exists_probability_of_consistent`), applied to the block
laws `Π i : Iic n, ℂ` (the `(n+1)`-dimensional laws, transported along `Fin (n+1) ≃ Iic n`).
The uniqueness part is `MeasureTheory.IsProjectiveLimit.unique` (π-λ on finite-coordinate
cylinders), applied to the projective family of finite-coordinate marginals.

This is a general probability-library theorem. It is not an imported bosonic Wigner theorem:
the Q2-010 consistency hypothesis is the only input from the physical construction. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2011

/-- Transport `Fin (n+1) → ℂ` to the block `Iic n → ℂ`. -/
def blockOfFin (n : ℕ) (z : Fin (n + 1) → ℂ) : Π _ : Iic n, ℂ :=
  fun i => z ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.1 i.2)⟩

/-- Transport the block `Iic n → ℂ` back to `Fin (n+1) → ℂ`. -/
def finOfBlock (n : ℕ) (w : Π _ : Iic n, ℂ) : Fin (n + 1) → ℂ :=
  fun i => w ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩

lemma measurable_blockOfFin (n : ℕ) : Measurable (blockOfFin n) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma measurable_finOfBlock (n : ℕ) : Measurable (finOfBlock n) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma finOfBlock_blockOfFin (n : ℕ) : finOfBlock n ∘ blockOfFin n = id := rfl

/-- The block law of index `n`: the `(n+1)`-dimensional law, transported to `Iic n`. -/
def blockLaw (ν : (d : ℕ) → ProbabilityMeasure (Fin d → ℂ)) (n : ℕ) :
    Measure (Π _ : Iic n, ℂ) :=
  (ν (n + 1) : Measure (Fin (n + 1) → ℂ)).map (blockOfFin n)

instance blockLaw_isProbabilityMeasure (ν : (d : ℕ) → ProbabilityMeasure (Fin d → ℂ))
    (n : ℕ) : IsProbabilityMeasure (blockLaw ν n) := by
  unfold blockLaw
  infer_instance

/-- Projection of `Fin e → ℂ` onto its first `d` coordinates. -/
lemma measurable_castLE_proj {d e : ℕ} (h : d ≤ e) :
    Measurable (fun z : Fin e → ℂ => fun i : Fin d => z (Fin.castLE h i)) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- The consistency hypothesis of the Q2-010 limit laws, at the level of block laws. -/
lemma blockLaw_consistent (ν : (d : ℕ) → ProbabilityMeasure (Fin d → ℂ))
    (hν : ∀ (d e : ℕ) (h : d ≤ e),
      ν d = (ν e).map (fun z : Fin e → ℂ => fun i : Fin d => z (Fin.castLE h i)))
    (n m : ℕ) (h : n ≤ m) :
    (blockLaw ν m).map (Preorder.frestrictLe₂ (π := fun _ : ℕ => ℂ) h) = blockLaw ν n := by
  have hν' : (ν (n + 1) : Measure (Fin (n + 1) → ℂ)) =
      (ν (m + 1) : Measure (Fin (m + 1) → ℂ)).map
        (fun z : Fin (m + 1) → ℂ => fun i : Fin (n + 1) => z (Fin.castLE (by omega) i)) :=
    congrArg (fun p : ProbabilityMeasure (Fin (n + 1) → ℂ) => (p : Measure (Fin (n + 1) → ℂ)))
      (hν (n + 1) (m + 1) (by omega))
  unfold blockLaw
  rw [Measure.map_map (Preorder.measurable_frestrictLe₂ (X := fun _ : ℕ => ℂ) h) (measurable_blockOfFin m),
    hν', Measure.map_map (measurable_blockOfFin n)
      (measurable_castLE_proj (d := n + 1) (e := m + 1) (by omega))]
  congr 1

lemma measurable_first (d : ℕ) : Measurable (fun z : ℕ → ℂ => fun i : Fin d => z i) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- Restriction of a function on `Fin d` to the finite index set `I ⊆ [0, d)`. -/
def restrictBelow (d : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i < d) : (Fin d → ℂ) → (Π _ : I, ℂ) :=
  fun w i => w ⟨i.1, hI i.1 i.2⟩

lemma measurable_restrictBelow (d : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i < d) :
    Measurable (restrictBelow d I hI) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- The finite-coordinate marginal on `I` factors through the first `d` coordinates. -/
lemma map_restrict_eq_map_first (ρ : Measure (ℕ → ℂ)) (d : ℕ) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < d) :
    ρ.map I.restrict = (ρ.map (fun z : ℕ → ℂ => fun i : Fin d => z i)).map
      (restrictBelow d I hI) := by
  rw [Measure.map_map (measurable_restrictBelow d I hI) (measurable_first d)]
  rfl

/-- **LLFP-Q2-011 (projective extension).** A consistent family `ν_d` of probabilities on `ℂ^d`
(`ν_d` is the coordinate projection of `ν_e` for `d ≤ e`) has exactly one probability `μ` on
`ℂ^ℕ` whose first `d` coordinates have law `ν_d`, for every `d : ℕ` (including `d = 0`). -/
theorem llfpQ2011_projective_extension (ν : (d : ℕ) → ProbabilityMeasure (Fin d → ℂ))
    (hν : ∀ (d e : ℕ) (h : d ≤ e),
      ν d = (ν e).map (fun z : Fin e → ℂ => fun i : Fin d => z (Fin.castLE h i))) :
    ∃! μ : ProbabilityMeasure (ℕ → ℂ),
      ∀ d : ℕ, μ.map (fun z : ℕ → ℂ => fun i : Fin d => z i) = ν d := by
  obtain ⟨μ₁, hμ₁prob, hμ₁⟩ := LLFPQ2011.exists_probability_of_consistent (X := fun _ : ℕ => ℂ)
    (blockLaw ν) (blockLaw_consistent ν hν)
  -- The first `n+1` coordinates have law `ν (n+1)`.
  have hfirst : ∀ n : ℕ, μ₁.map (fun z : ℕ → ℂ => fun i : Fin (n + 1) => z i) =
      (ν (n + 1) : Measure (Fin (n + 1) → ℂ)) := by
    intro n
    have hfac : (fun z : ℕ → ℂ => fun i : Fin (n + 1) => z i) =
        finOfBlock n ∘ Preorder.frestrictLe n := rfl
    rw [hfac, ← Measure.map_map (measurable_finOfBlock n) (Preorder.measurable_frestrictLe n),
      hμ₁ n, blockLaw, Measure.map_map (measurable_finOfBlock n) (measurable_blockOfFin n),
      finOfBlock_blockOfFin, Measure.map_id]
  -- Every coordinate block, in particular `d = 0`, follows from the block `d + 1`.
  have hall : ∀ d : ℕ, μ₁.map (fun z : ℕ → ℂ => fun i : Fin d => z i) =
      (ν d : Measure (Fin d → ℂ)) := by
    intro d
    have hcomp : (fun z : ℕ → ℂ => fun i : Fin d => z i) =
        (fun w : Fin (d + 1) → ℂ => fun i : Fin d => w (Fin.castLE (Nat.le_succ d) i)) ∘
          (fun z : ℕ → ℂ => fun i : Fin (d + 1) => z i) := rfl
    rw [hcomp, ← Measure.map_map (measurable_castLE_proj (Nat.le_succ d)) (measurable_first (d + 1)),
      hfirst d]
    exact congrArg (fun p : ProbabilityMeasure (Fin d → ℂ) => (p : Measure (Fin d → ℂ)))
      (hν d (d + 1) (Nat.le_succ d)).symm
  refine ⟨⟨μ₁, hμ₁prob⟩, fun d => Subtype.ext (hall d), ?_⟩
  intro μ' hμ'
  have hμ'm : ∀ d : ℕ, (μ' : Measure (ℕ → ℂ)).map (fun z : ℕ → ℂ => fun i : Fin d => z i) =
      (ν d : Measure (Fin d → ℂ)) :=
    fun d => congrArg Subtype.val (hμ' d)
  -- Uniqueness: both laws have the same finite-coordinate marginals, so the projective-limit
  -- uniqueness (π-λ on cylinders) applies.
  have hP : ∀ I : Finset ℕ, (μ' : Measure (ℕ → ℂ)).map I.restrict =
      μ₁.map I.restrict := by
    intro I
    have hI : ∀ i ∈ I, i < I.sup id + 1 := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    rw [map_restrict_eq_map_first _ _ I hI, hμ'm, ← hall, map_restrict_eq_map_first _ _ I hI]
  have hμ'P : MeasureTheory.IsProjectiveLimit (μ' : Measure (ℕ → ℂ))
      (fun I : Finset ℕ => μ₁.map I.restrict) := hP
  have hμ₁P : MeasureTheory.IsProjectiveLimit μ₁ (fun I : Finset ℕ => μ₁.map I.restrict) :=
    fun I => rfl
  exact Subtype.ext (MeasureTheory.IsProjectiveLimit.unique (α := fun _ : ℕ => ℂ) hμ'P hμ₁P)

/-- The product σ-algebra on `ℕ → ℂ` (and on each `Fin d → ℂ`) is the Borel σ-algebra of the
product topology: `ℂ` is second countable and the index sets are countable. So the probabilities
above are Borel probabilities in the sense of the source. -/
theorem measurableSpace_pi_eq_borel : (MeasurableSpace.pi : MeasurableSpace (ℕ → ℂ)) = borel (ℕ → ℂ) :=
  BorelSpace.measurable_eq (α := ℕ → ℂ)

/-- Likewise for each finite-dimensional space `ℂ^d`. -/
theorem measurableSpace_fin_pi_eq_borel (d : ℕ) :
    (MeasurableSpace.pi : MeasurableSpace (Fin d → ℂ)) = borel (Fin d → ℂ) :=
  BorelSpace.measurable_eq (α := Fin d → ℂ)

/-- The unique point of `Fin 0 → ℂ`. -/
def emptyPt : Fin 0 → ℂ := fun i => i.elim0

/-- Every probability law on the one-point space `Fin 0 → ℂ` is the Dirac mass at `emptyPt`. -/
lemma map_to_fin_zero {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → (Fin 0 → ℂ)) : μ.map f = Measure.dirac emptyPt := by
  have hf : f = fun _ => emptyPt := funext fun a => funext fun i => i.elim0
  rw [hf, Measure.map_const, measure_univ, one_smul]

/-- Extend a family indexed by `1 ≤ d` to all `d`, using the Dirac law on `Fin 0 → ℂ` at `d = 0`. -/
def extendPos (ν : (d : ℕ) → 1 ≤ d → ProbabilityMeasure (Fin d → ℂ)) (d : ℕ) :
    ProbabilityMeasure (Fin d → ℂ) :=
  if hd : 1 ≤ d then ν d hd else ⟨Measure.dirac (fun _ => 0), inferInstance⟩

lemma extendPos_of_pos (ν : (d : ℕ) → 1 ≤ d → ProbabilityMeasure (Fin d → ℂ)) {d : ℕ}
    (hd : 1 ≤ d) : extendPos ν d = ν d hd := by
  simp [extendPos, hd]

lemma extendPos_zero (ν : (d : ℕ) → 1 ≤ d → ProbabilityMeasure (Fin d → ℂ)) :
    (extendPos ν 0 : Measure (Fin 0 → ℂ)) = Measure.dirac emptyPt := by
  have h0 : ¬ (1 ≤ (0 : ℕ)) := by norm_num
  simp only [extendPos, h0, ↓reduceDIte]
  exact congrArg Measure.dirac (funext fun i => i.elim0)

/-- **LLFP-Q2-011 (Q2-010 packaging).** The same extension theorem for a family indexed only by
`1 ≤ d`, which is the packaging of the accepted LLFP-Q2-010 output
(`llfpQ2010_projective_limit`). The `d = 0` coordinate is the trivial Dirac law, forced by
consistency; the conclusion is the unique `μ` whose first `d` coordinates have law `ν d` for
every `d ≥ 1`. -/
theorem llfpQ2011_projective_extension_pos (ν : (d : ℕ) → 1 ≤ d → ProbabilityMeasure (Fin d → ℂ))
    (hν : ∀ (d e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (h : d ≤ e),
      ν d hd = (ν e he).map (fun z : Fin e → ℂ => fun i : Fin d => z (Fin.castLE h i))) :
    ∃! μ : ProbabilityMeasure (ℕ → ℂ),
      ∀ (d : ℕ) (hd : 1 ≤ d), μ.map (fun z : ℕ → ℂ => fun i : Fin d => z i) = ν d hd := by
  have hext : ∀ (d e : ℕ) (h : d ≤ e), extendPos ν d =
      (extendPos ν e).map (fun z : Fin e → ℂ => fun i : Fin d => z (Fin.castLE h i)) := by
    intro d e h
    by_cases hd : 1 ≤ d
    · have he : 1 ≤ e := le_trans hd h
      rw [extendPos_of_pos ν hd, extendPos_of_pos ν he]
      exact hν d e hd he h
    · have hd0 : d = 0 := by omega
      subst hd0
      refine Subtype.ext ?_
      change (extendPos ν 0 : Measure (Fin 0 → ℂ)) = (extendPos ν e : Measure (Fin e → ℂ)).map
        (fun z : Fin e → ℂ => fun i : Fin 0 => z (Fin.castLE h i))
      rw [extendPos_zero]
      exact (map_to_fin_zero _ _).symm
  obtain ⟨μ, hμ, huniq⟩ := llfpQ2011_projective_extension (extendPos ν) hext
  refine ⟨μ, fun d hd => ?_, fun μ' hμ' => huniq μ' fun d => ?_⟩
  · rw [← extendPos_of_pos ν hd]
    exact hμ d
  · by_cases hd : 1 ≤ d
    · rw [extendPos_of_pos ν hd]
      exact hμ' d hd
    · have hd0 : d = 0 := by omega
      subst hd0
      refine Subtype.ext ?_
      change (μ' : Measure (ℕ → ℂ)).map (fun z : ℕ → ℂ => fun i : Fin 0 => z i) =
        (extendPos ν 0 : Measure (Fin 0 → ℂ))
      rw [extendPos_zero]
      exact map_to_fin_zero _ _

end LLFPQ2011

end LiebLiniger.FixedPeriod.Quantum
