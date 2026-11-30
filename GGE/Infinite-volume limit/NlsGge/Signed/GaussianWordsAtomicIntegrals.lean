import NlsGge.Hierarchy.Positive.DerivativePlacements
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Integrability of finite covariance word multipliers

These results apply to the literal finite atomic covariance measures, without
assuming a Gaussian contribution identity. Continuity of every raw multiplier is
proved from its scalar recurrence, and compact support is proved before any
Bochner integral is used. The labels of a product measure are arbitrary finite
types, so coincident atom values do not identify pairing labels.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace NlsGge.Signed.Periodic
open NlsGge.Hierarchy.Positive.DerivativePlacement

/-- Continuous functions are integrable under a finite product of finite
measures supported on specified compact sets. -/
theorem integrable_continuous_pi_of_ae_compact {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (K : ι → Set ℝ) (hK : ∀ i, IsCompact (K i))
    (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ K i)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (Measure.pi μ) := by
  have hae : ∀ᵐ x ∂Measure.pi μ, x ∈ Set.univ.pi K := by
    have h := Filter.eventually_all.mpr (fun i =>
      (Measure.tendsto_eval_ae_ae (μ := μ) (i := i)).eventually (hμ i))
    filter_upwards [h] with x hx
    exact fun i _ => hx i
  have hcompact : IsCompact (Set.univ.pi K) := by
    convert isCompact_pi_infinite hK using 1
    ext x
    simp
  have hi := hf.continuousOn.integrableOn_compact hcompact (μ := Measure.pi μ)
  exact (Measure.restrict_eq_self_of_ae_mem hae) ▸ hi

/-- A finite atomic product has integrable continuous functions, with no
positivity premise on the atom locations or nonzero premise on the weights. -/
theorem integrable_continuous_finite_atomic_pi {ι α : Type*} [Fintype ι]
    (U : Finset α) (a : α → ℝ) (w : ι → α → ℝ≥0∞)
    (hw : ∀ i j, w i j ≠ ⊤) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (Measure.pi (fun i => ∑ j ∈ U, w i j • Measure.dirac (a j))) := by
  classical
  let μ : ι → Measure ℝ := fun i => ∑ j ∈ U, w i j • Measure.dirac (a j)
  have hfinite (i : ι) : IsFiniteMeasure (μ i) := by
    constructor
    dsimp only [μ]
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun j _ => by simpa using (hw i j).lt_top)
  let : ∀ i, IsFiniteMeasure (μ i) := hfinite
  have hμ (i : ι) : ∀ᵐ x ∂μ i, x ∈ a '' (U : Set α) := by
    dsimp only [μ]
    apply ae_finsetSum_measure_iff.mpr
    intro j hj
    apply Measure.ae_smul_measure _ (w i j)
    exact (ae_dirac_iff (U.finite_toSet.image a).measurableSet).mpr ⟨j, hj, rfl⟩
  exact integrable_continuous_pi_of_ae_compact μ (fun _ => a '' (U : Set α))
    (fun _ => (U.finite_toSet.image a).isCompact) hμ hf

/-- Continuity of the raw numerical multiplier with continuous frequency
assignments. The number component of the recurrence is independent of them. -/
theorem continuous_word_multiplier {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (grade : ℕ → ℕ) (xi : X → ℕ → ℝ) (hxi : ∀ t, Continuous (fun x => xi x t))
    (v : Fin (2 * n) → Option (Fin (2 * k))) :
    Continuous (fun x => multiplier grade (xi x) v) := by
  have hfold (l : List (Option (Fin (2 * k)))) (s : ℕ) (c : X → ℝ)
      (hc : Continuous c) :
      Continuous (fun x => (l.foldl (scalarStep grade (xi x)) (s, c x)).2) := by
    induction l generalizing s c with
    | nil => exact hc
    | cons letter l ih =>
      cases letter with
      | none =>
        have hq : Continuous (fun x => suffixFrequency (xi x) s) := by
          exact continuous_finsetSum _ (fun t _ => hxi t)
        exact ih s (fun x => -(suffixFrequency (xi x) s / ((grade s : ℝ) + 1)) * c x)
          ((hq.div_const ((grade s : ℝ) + 1)).neg.mul hc)
      | some r => exact ih (s + 1) c hc
  exact hfold (List.ofFn v) 0 (fun _ => 1) continuous_const

/-- Each raw multiplier is integrable for finite atomic paired frequencies,
prior to any absolute-contribution estimate. -/
theorem integrable_word_multiplier_finite_atomic {ι α : Type*} [Fintype ι]
    {n k : ℕ} (U : Finset α) (a : α → ℝ) (w : ι → α → ℝ≥0∞)
    (hw : ∀ i j, w i j ≠ ⊤) (grade : ℕ → ℕ)
    (xi : (ι → ℝ) → ℕ → ℝ) (hxi : ∀ t, Continuous (fun x => xi x t))
    (v : Fin (2 * n) → Option (Fin (2 * k))) :
    Integrable (fun x => multiplier grade (xi x) v)
      (Measure.pi (fun i => ∑ j ∈ U, w i j • Measure.dirac (a j))) :=
  integrable_continuous_finite_atomic_pi U a w hw
    (continuous_word_multiplier grade xi hxi v)

end NlsGge.Signed.Periodic
