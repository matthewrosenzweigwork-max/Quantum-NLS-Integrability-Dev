import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# NS-07 helper: vague convergence along a filter, squeezing and rescaling

`VagueTo l ν μ` : every compactly supported continuous test integral converges along `l`.
Squeeze lemma between two vaguely convergent measures and the scalar rescaling lemma used in the
real-radius and spatial-shift arguments of proof:NS-07.
-/

noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter

namespace NlsGge.InfiniteVolume.Nls

/-- Vague convergence along a filter. -/
def VagueTo {ι : Type*} (l : Filter ι) (ν : ι → Measure ℝ) (μ : Measure ℝ) : Prop :=
  ∀ φ : C_c(ℝ, ℝ), Tendsto (fun i => ∫ t, φ t ∂(ν i)) l (𝓝 (∫ t, φ t ∂μ))

/-- The positive part of a compactly supported continuous function. -/
def ccPos (φ : C_c(ℝ, ℝ)) : C_c(ℝ, ℝ) :=
  ⟨⟨fun x => max (φ x) 0, φ.continuous.max continuous_const⟩,
    φ.hasCompactSupport.mono (by
      intro x hx
      simp only [Function.mem_support, ne_eq] at hx ⊢
      intro h; apply hx; simp [h])⟩

/-- The negative part of a compactly supported continuous function. -/
def ccNeg (φ : C_c(ℝ, ℝ)) : C_c(ℝ, ℝ) :=
  ⟨⟨fun x => max (-φ x) 0, φ.continuous.neg.max continuous_const⟩,
    φ.hasCompactSupport.mono (by
      intro x hx
      simp only [Function.mem_support, ne_eq] at hx ⊢
      intro h; apply hx; simp [h])⟩

theorem ccPos_apply (φ : C_c(ℝ, ℝ)) (x : ℝ) : ccPos φ x = max (φ x) 0 := rfl
theorem ccNeg_apply (φ : C_c(ℝ, ℝ)) (x : ℝ) : ccNeg φ x = max (-φ x) 0 := rfl

theorem ccPos_nonneg (φ : C_c(ℝ, ℝ)) (x : ℝ) : 0 ≤ ccPos φ x := le_max_right _ _
theorem ccNeg_nonneg (φ : C_c(ℝ, ℝ)) (x : ℝ) : 0 ≤ ccNeg φ x := le_max_right _ _

theorem integrable_cc (φ : C_c(ℝ, ℝ)) (m : Measure ℝ) [IsFiniteMeasureOnCompacts m] :
    Integrable (fun x => φ x) m :=
  φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

theorem integral_cc_eq_pos_sub_neg (φ : C_c(ℝ, ℝ)) (m : Measure ℝ)
    [IsFiniteMeasureOnCompacts m] :
    ∫ t, φ t ∂m = ∫ t, ccPos φ t ∂m - ∫ t, ccNeg φ t ∂m := by
  rw [← integral_sub (integrable_cc _ m) (integrable_cc _ m)]
  congr 1
  funext x
  rw [ccPos_apply, ccNeg_apply]
  exact (max_zero_sub_max_neg_zero_eq_self (φ x)).symm

/-- A family of tests is controlled by nonnegative tests. -/
theorem VagueTo.of_nonneg {ι : Type*} {l : Filter ι} {ν : ι → Measure ℝ} {μ : Measure ℝ}
    (hν : ∀ i, IsFiniteMeasureOnCompacts (ν i)) [IsFiniteMeasureOnCompacts μ]
    (h : ∀ φ : C_c(ℝ, ℝ), (∀ x, 0 ≤ φ x) →
      Tendsto (fun i => ∫ t, φ t ∂(ν i)) l (𝓝 (∫ t, φ t ∂μ))) : VagueTo l ν μ := by
  intro φ
  have e : ∀ (m : Measure ℝ) [IsFiniteMeasureOnCompacts m], ∫ t, φ t ∂m =
      ∫ t, ccPos φ t ∂m - ∫ t, ccNeg φ t ∂m := fun m _ => integral_cc_eq_pos_sub_neg φ m
  have := (h (ccPos φ) (ccPos_nonneg φ)).sub (h (ccNeg φ) (ccNeg_nonneg φ))
  rw [e μ]
  refine this.congr fun i => ?_
  have := hν i
  exact (e (ν i)).symm

/-- Squeezing between two vaguely convergent measures. -/
theorem VagueTo.squeeze {ι : Type*} {l : Filter ι} {lo mid hi : ι → Measure ℝ} {μ : Measure ℝ}
    (hlo : ∀ i, IsFiniteMeasureOnCompacts (lo i))
    (hmid : ∀ i, IsFiniteMeasureOnCompacts (mid i))
    (hhi : ∀ i, IsFiniteMeasureOnCompacts (hi i)) [IsFiniteMeasureOnCompacts μ]
    (h1 : ∀ᶠ i in l, lo i ≤ mid i) (h2 : ∀ᶠ i in l, mid i ≤ hi i)
    (hl : VagueTo l lo μ) (hh : VagueTo l hi μ) : VagueTo l mid μ := by
  refine VagueTo.of_nonneg hmid fun φ hφ => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl φ) (hh φ) ?_ ?_
  · filter_upwards [h1] with i hi1
    have := hlo i; have := hmid i
    exact integral_mono_measure hi1 (Filter.Eventually.of_forall hφ) (integrable_cc φ _)
  · filter_upwards [h2] with i hi2
    have := hhi i; have := hmid i
    exact integral_mono_measure hi2 (Filter.Eventually.of_forall hφ) (integrable_cc φ _)

/-- Rescaling by factors tending to one. -/
theorem VagueTo.smul {ι : Type*} {l : Filter ι} {ν : ι → Measure ℝ} {μ : Measure ℝ}
    (c : ι → ℝ≥0) (hc : Tendsto c l (𝓝 1)) (h : VagueTo l ν μ) :
    VagueTo l (fun i => c i • ν i) μ := by
  intro φ
  have := (NNReal.continuous_coe.tendsto 1 |>.comp hc).mul (h φ)
  simp only [Function.comp_def, NNReal.coe_one, one_mul] at this
  refine this.congr fun i => ?_
  rw [integral_smul_nnreal_measure]
  rfl

/-- Composition with a map tending to the filter. -/
theorem VagueTo.comp {ι κ : Type*} {l : Filter ι} {l' : Filter κ} {ν : ι → Measure ℝ}
    {μ : Measure ℝ} (h : VagueTo l ν μ) (f : κ → ι) (hf : Tendsto f l' l) :
    VagueTo l' (fun k => ν (f k)) μ := fun φ => (h φ).comp hf

end NlsGge.InfiniteVolume.Nls
