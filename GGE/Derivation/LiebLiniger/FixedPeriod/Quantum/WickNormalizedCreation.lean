import LiebLiniger.FixedPeriod.Quantum.WickGeometricCreation

/-!
# Geometric creation on the actual normalized occupation basis

The √(α_i+1) coefficient is derived from symmetrized tensor insertion, literal
occupation counts and factorial normalization. It is not a weighted-shift or
CCR hypothesis. Mode-subspace invariance is proved from actual word action.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- The product of all occupation factorials changes by exactly α_i+1 when
one actual particle is inserted in mode i. -/
theorem occupationFactorialProduct_snoc {n d : ℕ} (f : Fin n → Fin d) (i : Fin d) :
    (∏ k, (occupationWordCount (Fin.snoc f i) k).factorial) =
      (occupationWordCount f i + 1) * ∏ k, (occupationWordCount f k).factorial := by
  classical
  have hfac (k : Fin d) : (occupationWordCount (Fin.snoc f i) k).factorial =
      (if i = k then occupationWordCount f i + 1 else 1) *
        (occupationWordCount f k).factorial := by
    rw [occupationWordCount_snoc]
    by_cases h : i = k
    · subst k
      simp only [ite_true, Nat.factorial_succ]
    · simp only [if_neg h, Nat.add_zero, one_mul]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib]
  simp

/-- The exact real square-root normalization step; no asymptotics or omitted
factorials enter the creation coefficient. -/
theorem occupationCreation_sqrt_step (n k : ℕ) (P : ℝ) (hP : 0 < P) :
    Real.sqrt (n + 1 : ℕ) * Real.sqrt ((n.factorial : ℝ) / P) =
      Real.sqrt (k + 1 : ℕ) *
        Real.sqrt (((n + 1).factorial : ℝ) / (((k + 1 : ℕ) : ℝ) * P)) := by
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ)),
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ))]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hP.ne', hk]

/-- The next occupation is represented by an actual appended particle word. -/
def occupationRaise {n d : ℕ} (i : Fin d) (α : RealizedOccupation n d) :
    RealizedOccupation (n + 1) d :=
  ⟨occupationWordCount (Fin.snoc (occupationRepresentative α) i),
    ⟨Fin.snoc (occupationRepresentative α) i, rfl⟩⟩

@[simp] theorem occupationRaise_apply {n d : ℕ} (i k : Fin d)
    (α : RealizedOccupation n d) :
    (occupationRaise i α).val k = α.val k + if i = k then 1 else 0 := by
  change occupationWordCount (Fin.snoc (occupationRepresentative α) i) k = _
  rw [occupationWordCount_snoc, occupationRepresentative_count]

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Actual geometric creation has exactly the source normalized occupation
coefficient. This includes the vacuum word and uses no commutator assumption. -/
theorem geometricCreationSector_normalizedWord {n d : ℕ} (epsilon : ℝ)
    (e : Fin d → Lp ℂ 2 μ) (f : Fin n → Fin d) (i : Fin d) :
    geometricCreationSector μ epsilon (e i) n (normalizedOccupationWordVector μ e f) =
      ((Real.sqrt epsilon * Real.sqrt (occupationWordCount f i + 1 : ℕ) : ℝ) : ℂ) •
        normalizedOccupationWordVector μ e (Fin.snoc f i) := by
  let P : ℝ := ∏ k, (occupationWordCount f k).factorial
  have hP : 0 < P := by
    exact Finset.prod_pos (fun k hk => by exact_mod_cast Nat.factorial_pos (occupationWordCount f k))
  have hprod : (∏ k, ((occupationWordCount (Fin.snoc f i) k).factorial : ℝ)) =
      ((occupationWordCount f i + 1 : ℕ) : ℝ) * P := by
    dsimp only [P]
    exact_mod_cast occupationFactorialProduct_snoc f i
  have hs := occupationCreation_sqrt_step n (occupationWordCount f i) P hP
  have hr : Real.sqrt ((n.factorial : ℝ) / P) *
        (Real.sqrt epsilon * Real.sqrt (n + 1 : ℕ)) =
      (Real.sqrt epsilon * Real.sqrt (occupationWordCount f i + 1 : ℕ)) *
        Real.sqrt (((n + 1).factorial : ℝ) /
          ∏ k, ((occupationWordCount (Fin.snoc f i) k).factorial : ℝ)) := by
    rw [hprod]
    calc
      _ = Real.sqrt epsilon *
          (Real.sqrt (n + 1 : ℕ) * Real.sqrt ((n.factorial : ℝ) / P)) := by ring
      _ = _ := by rw [hs]; ring
  unfold normalizedOccupationWordVector
  rw [map_smul, geometricCreationSector_word, smul_smul, smul_smul]
  apply congrArg (fun c : ℂ => c • occupationWordVector μ e (Fin.snoc f i))
  dsimp only [P] at hr
  exact_mod_cast hr

/-- The complete physical occupation basis inherits that geometric action. -/
theorem geometricCreationSector_occupationBasisVector {n d : ℕ} (epsilon : ℝ)
    (e : Fin d → Lp ℂ 2 μ) (i : Fin d) (α : RealizedOccupation n d) :
    geometricCreationSector μ epsilon (e i) n (occupationBasisVector μ e α) =
      ((Real.sqrt epsilon * Real.sqrt (α.val i + 1 : ℕ) : ℝ) : ℂ) •
        occupationBasisVector μ e (occupationRaise i α) := by
  unfold occupationBasisVector
  rw [geometricCreationSector_normalizedWord, occupationRepresentative_count]
  congr 1
  apply normalizedOccupationWordVector_eq_of_count_eq μ e
  exact (occupationRepresentative_count (occupationRaise i α)).symm

/-- Geometric creation preserves the concrete finite-mode subspaces, with the
particle number increased by one and no extra cutoff on the sector. -/
theorem geometricCreationSector_maps_wordSpace {n d : ℕ} (epsilon : ℝ)
    (e : Fin d → Lp ℂ 2 μ) (i : Fin d) :
    finiteModeWordSpace μ e n ≤
      (finiteModeWordSpace μ e (n + 1)).comap
        (geometricCreationSector μ epsilon (e i) n).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, rfl⟩
  change geometricCreationSector μ epsilon (e i) n (occupationWordVector μ e f) ∈
    finiteModeWordSpace μ e (n + 1)
  rw [geometricCreationSector_word]
  exact (finiteModeWordSpace μ e (n + 1)).smul_mem _
    (Submodule.subset_span ⟨Fin.snoc f i, rfl⟩)

/-- Restriction of the same geometric sector operator to its actual physical
finite-mode domain and codomain, after the proved invariance statement. -/
def geometricCreationMode {n d : ℕ} (epsilon : ℝ)
    (e : Fin d → Lp ℂ 2 μ) (i : Fin d) :
    finiteModeWordSpace μ e n →L[ℂ] finiteModeWordSpace μ e (n + 1) :=
  ((geometricCreationSector μ epsilon (e i) n).domRestrict (finiteModeWordSpace μ e n)).codRestrict
    (finiteModeWordSpace μ e (n + 1))
    (fun x => geometricCreationSector_maps_wordSpace μ epsilon e i x.property)

end LiebLiniger.FixedPeriod.Quantum
