import NlsGge.Signed.GaussianWordsLabelledWick
import NlsGge.Signed.PeriodicGaussian
import NlsGge.Hierarchy.FiniteOrderGaussianTail38

/-!
# Proper-complex Wick formula under the actual physical coordinate law

The finite block is injectively enumerated, including its zero coordinate if
present. Coefficients are arbitrary; in particular they can be differentiated
Fourier waves. Endpoint labels remain distinct throughout restriction to a block.
No Gaussian-sector or contribution definition is imported.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace NlsGge.Signed.Periodic
open NlsGge.HierarchyRiccati.Core

/-- The physical coordinate law restricted to any enumerated finite block. -/
theorem fourierCoordinateLaw_map_block (S : ℝ → ℝ) (L : ℝ) (U : Finset ℤ)
    (e : Fin U.card ≃ U) :
    (fourierCoordinateLaw S L).map
        (fun z : ℤ → ℂ => fun n : Fin U.card => z (e n)) =
      cgPi (fun n => S (physicalFrequency L (e n))) := by
  exact countableComplexGaussian_map_enum38 (fun n => S (physicalFrequency L n)) U e

/-- Every finite labelled polynomial product is integrable under the full
physical law, before applying the moment formula. -/
theorem integrable_physical_labelled_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : ℝ → ℝ) (L : ℝ) (U : Finset ℤ) (e : Fin U.card ≃ U)
    (c : ι → Fin U.card → ℂ) (d : κ → Fin U.card → ℂ) :
    Integrable (fun z : ℤ → ℂ =>
      (∏ i, ∑ n, c i n * z (e n)) *
        ∏ j, star (∑ n, d j n * z (e n))) (fourierCoordinateLaw S L) := by
  let f : (Fin U.card → ℂ) → ℂ := fun g =>
    (∏ i, ∑ n, c i n * g n) * ∏ j, star (∑ n, d j n * g n)
  have hf : Continuous f := by fun_prop
  have hblock : Measurable (fun z : ℤ → ℂ => fun n : Fin U.card => z (e n)) := by
    fun_prop
  have hi : Integrable f ((fourierCoordinateLaw S L).map
      (fun z : ℤ → ℂ => fun n : Fin U.card => z (e n))) := by
    rw [fourierCoordinateLaw_map_block]
    exact integrable_labelled_proper_complex_product _ c d
  exact (integrable_map_measure hf.aestronglyMeasurable hblock.aemeasurable).mp hi

/-- Wick contractions for arbitrary finite labelled linear forms of the
physical Fourier coefficients. The precision remains `S(2πn/L)`. -/
theorem physical_labelled_wick {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (pair : ι ≃ κ)
    (S : ℝ → ℝ) (L : ℝ) (U : Finset ℤ) (e : Fin U.card ≃ U)
    (hS : ∀ n ∈ U, 0 < S (physicalFrequency L n))
    (c : ι → Fin U.card → ℂ) (d : κ → Fin U.card → ℂ) :
    (∫ z : ℤ → ℂ,
      (∏ i, ∑ n, c i n * z (e n)) *
        ∏ j, star (∑ n, d j n * z (e n)) ∂fourierCoordinateLaw S L) =
      ∑ f : ι ≃ κ, ∏ i, ∑ n,
        c i n * star (d (f i) n) / (S (physicalFrequency L (e n)) : ℂ) := by
  let f : (Fin U.card → ℂ) → ℂ := fun g =>
    (∏ i, ∑ n, c i n * g n) * ∏ j, star (∑ n, d j n * g n)
  have hf : Continuous f := by fun_prop
  have hblock : Measurable (fun z : ℤ → ℂ => fun n : Fin U.card => z (e n)) := by
    fun_prop
  have hmap := integral_map (μ := fourierCoordinateLaw S L)
    hblock.aemeasurable hf.aestronglyMeasurable
  rw [fourierCoordinateLaw_map_block] at hmap
  exact hmap.symm.trans (labelled_finite_proper_complex_wick pair _
    (fun n => hS (e n) (e n).property) c d)

end NlsGge.Signed.Periodic
