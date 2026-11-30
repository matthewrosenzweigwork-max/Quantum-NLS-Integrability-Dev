import NlsGge.Signed.GaussianWordsAtomicIntegrals

/-!
# Finite paired-frequency moment transport

Taking absolute frequencies is a measurable pushforward of the whole product
measure. Reindexing preserves distinct labels, including equal numerical values.
These identities prepare the literal finite moment for the explicit FP-16 input.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace NlsGge.Signed.Periodic

/-- Push the entire finite product forward, with no removal of zero atoms. -/
theorem pi_map_absolute {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] :
    (Measure.pi μ).map (fun x : ι → ℝ => fun i => |x i|) =
      Measure.pi (fun i => (μ i).map (fun x : ℝ => |x|)) := by
  exact Measure.pi_map_pi (fun _ => measurable_abs.aemeasurable)

/-- The signed-frequency absolute moment equals the moment of the absolute
covariance measures. Both sides are ordinary real Bochner integrals. -/
theorem integral_sum_abs_pow_pi {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (d : ℕ) :
    (∫ x : ι → ℝ, (∑ i, |x i|) ^ d ∂Measure.pi μ) =
      ∫ x : ι → ℝ, (∑ i, x i) ^ d
        ∂Measure.pi (fun i => (μ i).map (fun x : ℝ => |x|)) := by
  have hm : Measurable (fun x : ι → ℝ => fun i => |x i|) := by fun_prop
  have hc : Continuous (fun x : ι → ℝ => (∑ i, x i) ^ d) := by fun_prop
  have h := integral_map (μ := Measure.pi μ) hm.aemeasurable hc.aestronglyMeasurable
  rw [pi_map_absolute] at h
  exact h.symm

/-- Integrability is transported along the same full-product absolute map. -/
theorem integrable_sum_abs_pow_pi_iff {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (d : ℕ) :
    Integrable (fun x : ι → ℝ => (∑ i, |x i|) ^ d) (Measure.pi μ) ↔
      Integrable (fun x : ι → ℝ => (∑ i, x i) ^ d)
        (Measure.pi (fun i => (μ i).map (fun x : ℝ => |x|))) := by
  have hm : Measurable (fun x : ι → ℝ => fun i => |x i|) := by fun_prop
  have hc : Continuous (fun x : ι → ℝ => (∑ i, x i) ^ d) := by fun_prop
  have h := integrable_map_measure (μ := Measure.pi μ) hc.aestronglyMeasurable hm.aemeasurable
  rw [pi_map_absolute] at h
  exact h.symm

/-- Uniform covariance moments depend on the number of pairing labels, not
the chosen finite type. This retains labels whose assigned frequencies agree. -/
theorem integral_sum_pow_pi_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (μ : Measure ℝ) [SigmaFinite μ] (d : ℕ) :
    (∫ x : ι → ℝ, (∑ i, x i) ^ d ∂Measure.pi (fun _ => μ)) =
      ∫ x : κ → ℝ, (∑ i, x i) ^ d ∂Measure.pi (fun _ => μ) := by
  have hp := measurePreserving_arrowCongr' (fun _ : ι => μ) (fun _ : κ => μ)
    e (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id μ)
  rw [← hp.integral_comp (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ)).measurableEmbedding]
  congr 1
  funext x
  congr 1
  exact (Equiv.sum_comp e.symm x).symm

end NlsGge.Signed.Periodic
