import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! Finite ordered product integrals for the source Dyson/kernel bridge.
The Fubini exchange is used only after the actual product integrand has been
proved integrable. This is a generic lemma consumed by the literal source
coefficient; it is not a replacement for its physical ordered-kernel identity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- Earlier switch times are strictly ordered and below the current endpoint. -/
def orderedScalarCut (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i < t}

/-- Actual scalar product integrand, set to zero off the strict order chamber. -/
def orderedScalarIntegrand {n : ℕ} (f : Fin n → ℝ → ℂ) (t : ℝ) :
    (Fin n → ℝ) → ℂ := by
  classical
  exact (orderedScalarCut n t).indicator (fun x => ∏ i, f i (x i))

/-- Actual finite product-measure integral, without a prescribed recursion. -/
def orderedScalarIntegral (μ : Measure ℝ) (n : ℕ) (f : Fin n → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x, orderedScalarIntegrand f t x ∂Measure.pi (fun _ : Fin n => μ)

theorem measurableSet_orderedScalarCut (n : ℕ) (t : ℝ) :
    MeasurableSet (orderedScalarCut n t) := by
  apply measurableSet_setOfPred.mpr
  refine Measurable.and ?_ ?_
  · apply Measurable.forall
    intro i
    apply Measurable.forall
    intro j
    exact measurable_const.imp (measurableSet_setOfPred.mp
      (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)))
  · apply Measurable.forall
    intro i
    exact measurableSet_setOfPred.mp (measurableSet_lt (measurable_pi_apply i) measurable_const)

theorem strictMono_snoc_iff {n : ℕ} (x : Fin n → ℝ) (s : ℝ) :
    StrictMono (Fin.snoc x s) ↔ StrictMono x ∧ ∀ i, x i < s := by
  constructor
  · intro h
    constructor
    · intro i j hij
      simpa only [Fin.snoc_castSucc] using h (Fin.castSucc_lt_castSucc_iff.mpr hij)
    · intro i
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using h (Fin.castSucc_lt_last i)
  · rintro ⟨hx, hs⟩ i j hij
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · simpa only [Fin.snoc_castSucc] using hx (Fin.castSucc_lt_castSucc_iff.mp hij)
      · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hs i
    · exact False.elim (not_lt_of_ge (Fin.le_last j) hij)

theorem snoc_mem_orderedScalarCut_iff {n : ℕ} (x : Fin n → ℝ) (s t : ℝ) :
    Fin.snoc x s ∈ orderedScalarCut (n+1) t ↔
      s < t ∧ x ∈ orderedScalarCut n s := by
  change (StrictMono (Fin.snoc x s : Fin (n+1) → ℝ) ∧
    ∀ i : Fin (n+1), (Fin.snoc x s : Fin (n+1) → ℝ) i < t) ↔ _
  rw [strictMono_snoc_iff]
  constructor
  · rintro ⟨⟨hm, hs⟩, ht⟩
    exact ⟨by simpa only [Fin.snoc_last] using ht (Fin.last n), hm, hs⟩
  · rintro ⟨hst, hm, hs⟩
    refine ⟨⟨hm, hs⟩, ?_⟩
    intro i
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · simpa only [Fin.snoc_castSucc] using (hs i).trans hst
    · simpa only [Fin.snoc_last] using hst

theorem orderedScalarIntegrand_snoc {n : ℕ} (f : Fin (n+1) → ℝ → ℂ)
    (x : Fin n → ℝ) (s t : ℝ) :
    orderedScalarIntegrand f t (Fin.snoc x s) =
      if s < t then f (Fin.last n) s * orderedScalarIntegrand (fun i => f i.castSucc) s x else 0 := by
  classical
  unfold orderedScalarIntegrand
  rw [Set.indicator_apply, snoc_mem_orderedScalarCut_iff]
  by_cases hst : s < t
  · by_cases hx : x ∈ orderedScalarCut n s
    · simp only [hst, hx, and_self, ↓reduceIte, Set.indicator_of_mem hx,
        Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      ring
    · simp [hst, hx]
  · simp [hst]

theorem orderedScalarIntegrand_integrable (μ : Measure ℝ) [SigmaFinite μ]
    {n : ℕ} (f : Fin n → ℝ → ℂ) (hf : ∀ i, Integrable (f i) μ) (t : ℝ) :
    Integrable (orderedScalarIntegrand f t) (Measure.pi (fun _ : Fin n => μ)) :=
  (Integrable.fintype_prod hf).indicator (measurableSet_orderedScalarCut n t)

/-- Genuine Fubini recursion at the last switch time. No ordered-integral
identity is supplied as an input, and no integrability is presumed silently. -/
theorem orderedScalarIntegral_succ (μ : Measure ℝ) [SigmaFinite μ]
    (n : ℕ) (f : Fin (n+1) → ℝ → ℂ) (hf : ∀ i, Integrable (f i) μ) (t : ℝ) :
    orderedScalarIntegral μ (n+1) f t =
      ∫ s, (if s < t then f (Fin.last n) s *
        orderedScalarIntegral μ n (fun i => f i.castSucc) s else 0) ∂μ := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin (n+1) => μ))
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)
  have hF := orderedScalarIntegrand_integrable μ f hf t
  have hcomp := he.symm.integrable_comp_of_integrable hF
  have heapply (z : ℝ × (Fin n → ℝ)) : e.symm z = Fin.snoc z.2 z.1 := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_last']
    rfl
  unfold orderedScalarIntegral
  rw [← he.symm.integral_comp' (orderedScalarIntegrand f t)]
  have hprod := integral_prod (orderedScalarIntegrand f t ∘ e.symm) hcomp
  simp only [Function.comp_apply] at hprod
  rw [hprod]
  apply integral_congr_ae
  filter_upwards [] with s
  simp_rw [heapply, orderedScalarIntegrand_snoc]
  by_cases hst : s < t
  · simp only [hst, ↓reduceIte]
    exact integral_const_mul _ _
  · simp [hst]

end LiebLiniger.FixedPeriod.Quantum
