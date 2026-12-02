import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.CondDistrib

/-! LLFP-Q2-011 (general input): countable projective extension for standard Borel coordinates.

Let `X n` be standard Borel and nonempty, and let `ρ n` be probability measures on the finite
coordinate blocks `Π i : Iic n, X i`. If the family is projectively consistent
(`ρ n` is the restriction of `ρ m` for `n ≤ m`), then there is a probability measure `μ` on
`Π n, X n` whose block marginals are the `ρ n`.

Route (Ionescu-Tulcea with regular conditional distributions). The step kernel `κ n` is the
conditional law of coordinate `n+1` given the block `Iic n` under `ρ (n+1)`; it exists because
`X (n+1)` is standard Borel (`ProbabilityTheory.condDistrib`). Mathlib's `Kernel.trajMeasure` with
initial law `ρ 0` then has block marginals `ρ n`, by induction on `n`: the compound identity
`(μ.map (frestrictLe n)) ⊗ₘ κ n = μ.map (x ↦ (frestrictLe n x, x (n+1)))` together with
`compProd_map_condDistrib` reproduces `ρ (n+1)`.

This is a general probability-library result. It is not a bosonic or Wigner-type theorem. -/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory Preorder
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2011

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]

omit [∀ n, MeasurableSpace (X n)] in
/-- Transport of a coordinate value along an equality of indices. -/
lemma cast_apply_of_eq {j k : ℕ} (h : j = k) (f : ∀ m, X m) :
    cast (congrArg X h) (f j) = f k := by
  subst h
  rfl

/-- Glue a block `Iic n` and one further coordinate into a block `Iic (n+1)`. -/
def joinBlocks (n : ℕ) (p : (Π i : Iic n, X i) × X (n + 1)) : Π i : Iic (n + 1), X i :=
  fun i => if h : (i : ℕ) = n + 1 then cast (congrArg X h.symm) p.2
    else p.1 ⟨i, Finset.mem_Iic.2 (by have := Finset.mem_Iic.1 i.2; omega)⟩

lemma measurable_cast_of_eq {j k : ℕ} (h : j = k) :
    Measurable (fun y : X j => (cast (congrArg X h) y : X k)) := by
  subst h
  exact measurable_id

lemma measurable_joinBlocks (n : ℕ) : Measurable (joinBlocks (X := X) n) := by
  refine measurable_pi_iff.2 (fun i => ?_)
  by_cases h : (i : ℕ) = n + 1
  · simp only [joinBlocks, h, ↓reduceDIte]
    exact (measurable_cast_of_eq h.symm).comp measurable_snd
  · simp only [joinBlocks, h, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_fst

omit [∀ n, MeasurableSpace (X n)] in
/-- Gluing the restrictions of a trajectory recovers its restriction to `Iic (n+1)`. -/
lemma joinBlocks_frestrictLe (n : ℕ) (x : Π k, X k) :
    joinBlocks n (frestrictLe n x, x (n + 1)) = frestrictLe (n + 1) x := by
  funext i
  by_cases h : (i : ℕ) = n + 1
  · simp only [joinBlocks, h, ↓reduceDIte, frestrictLe_apply]
    exact cast_apply_of_eq h.symm x
  · simp only [joinBlocks, h, ↓reduceDIte, frestrictLe_apply]

omit [∀ n, MeasurableSpace (X n)] in
/-- Gluing the restrictions of a block `Iic (n+1)` recovers the block. -/
lemma joinBlocks_comp_split (n : ℕ) :
    joinBlocks (X := X) n ∘ (fun x : Π i : Iic (n + 1), X i =>
      (frestrictLe₂ (π := X) (Nat.le_succ n) x, x ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩)) = id := by
  funext x
  funext i
  obtain ⟨i, hi⟩ := i
  by_cases h : i = n + 1
  · subst h
    simp only [Function.comp_apply, joinBlocks, id, ↓reduceDIte, cast_eq]
  · simp only [Function.comp_apply, joinBlocks, id, frestrictLe₂_apply, h, ↓reduceDIte]

/-- Step kernel: the conditional law of coordinate `n+1` given the block `Iic n`, under `ρ (n+1)`. -/
def stepKernel [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]
    (ρ : (n : ℕ) → Measure (Π i : Iic n, X i)) [∀ n, IsFiniteMeasure (ρ n)] (n : ℕ) :
    Kernel (Π i : Iic n, X i) (X (n + 1)) :=
  condDistrib (fun x : Π i : Iic (n + 1), X i => x ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩)
    (frestrictLe₂ (π := X) (Nat.le_succ n)) (ρ (n + 1))

/-- The initial law on `X 0`: the block `Iic 0` is a single coordinate. -/
def initLaw (ρ : (n : ℕ) → Measure (Π i : Iic n, X i)) : Measure (X 0) :=
  (ρ 0).map (MeasurableEquiv.piUnique (fun i : Iic (0 : ℕ) => X i))

instance initLaw_isProbabilityMeasure (ρ : (n : ℕ) → Measure (Π i : Iic n, X i))
    [IsProbabilityMeasure (ρ 0)] : IsProbabilityMeasure (initLaw ρ) := by
  unfold initLaw
  infer_instance

/-- **Countable projective extension (general form).** A projectively consistent family of
probability measures on the finite blocks `Π i : Iic n, X i` of a sequence of standard Borel,
nonempty coordinate spaces is the family of block marginals of a probability measure on
`Π n, X n`. -/
theorem exists_probability_of_consistent [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]
    (ρ : (n : ℕ) → Measure (Π i : Iic n, X i)) [∀ n, IsProbabilityMeasure (ρ n)]
    (hρ : ∀ (n m : ℕ) (h : n ≤ m), (ρ m).map (frestrictLe₂ (π := X) h) = ρ n) :
    ∃ μ : Measure (Π n, X n), IsProbabilityMeasure μ ∧ ∀ n, μ.map (frestrictLe n) = ρ n := by
  have hκ : ∀ n, IsMarkovKernel (stepKernel ρ n) := fun n => by
    unfold stepKernel
    infer_instance
  refine ⟨ProbabilityTheory.Kernel.trajMeasure (initLaw ρ) (stepKernel ρ), inferInstance, ?_⟩
  have hsymm : ⇑(MeasurableEquiv.piUnique (fun i : Iic (0 : ℕ) => X i)).symm ∘
      ⇑(MeasurableEquiv.piUnique (fun i : Iic (0 : ℕ) => X i)) = id :=
    funext fun f => (MeasurableEquiv.piUnique (fun i : Iic (0 : ℕ) => X i)).symm_apply_apply f
  have base : (ProbabilityTheory.Kernel.trajMeasure (initLaw ρ) (stepKernel ρ)).map
      (frestrictLe 0) = ρ 0 := by
    rw [ProbabilityTheory.Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
      ProbabilityTheory.Kernel.traj_map_frestrictLe, ProbabilityTheory.Kernel.partialTraj_self,
      Measure.id_comp, initLaw,
      Measure.map_map (MeasurableEquiv.piUnique _).symm.measurable
        (MeasurableEquiv.piUnique _).measurable, hsymm, Measure.map_id]
  have step : ∀ n, (ProbabilityTheory.Kernel.trajMeasure (initLaw ρ) (stepKernel ρ)).map
      (frestrictLe n) = ρ n → (ProbabilityTheory.Kernel.trajMeasure (initLaw ρ) (stepKernel ρ)).map
      (frestrictLe (n + 1)) = ρ (n + 1) := by
    intro n hn
    have hcomp := ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (μ₀ := initLaw ρ) (κ := stepKernel ρ) (a := n)
    have hfac : frestrictLe (n + 1) = joinBlocks (X := X) n ∘
        (fun x : Π k, X k => (frestrictLe n x, x (n + 1))) := by
      funext x
      exact (joinBlocks_frestrictLe n x).symm
    have hρn : ρ n = (ρ (n + 1)).map (frestrictLe₂ (π := X) (Nat.le_succ n)) :=
      (hρ n (n + 1) (Nat.le_succ n)).symm
    rw [hfac, ← Measure.map_map (measurable_joinBlocks n)
      ((measurable_frestrictLe n).prodMk (measurable_pi_apply _)), ← hcomp, hn, hρn]
    unfold stepKernel
    rw [compProd_map_condDistrib (μ := ρ (n + 1))
      (X := frestrictLe₂ (π := X) (Nat.le_succ n))
      (Y := fun x : Π i : Iic (n + 1), X i => x ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩)
      (measurable_frestrictLe₂ _).aemeasurable (measurable_pi_apply _).aemeasurable,
      Measure.map_map (measurable_joinBlocks n)
        ((measurable_frestrictLe₂ _).prodMk (measurable_pi_apply _)),
      joinBlocks_comp_split, Measure.map_id]
  intro n
  induction n with
  | zero => exact base
  | succ n ih => exact step n ih

end LLFPQ2011

end LiebLiniger.FixedPeriod.Quantum
end
