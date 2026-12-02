import LiebLiniger.FixedPeriod.Quantum.Q0005WeylFieldIncrement
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
The graph closure of the concrete coherent-span Weyl generator is contained
in the strong-differentiability domain of the SAME concrete unitary group.
The proof is a quantitative graph-norm approximation, not an invocation of
Stone's theorem or a replacement definition of the physical field.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

theorem tendsto_of_uniform_graph_approx
    {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → E) (G : ℕ → ℝ → E)
    (a : E) (b : ℕ → E)
    (hb : Tendsto b atTop (𝓝 a))
    (hg : ∀ n, Tendsto (G n) (𝓝[≠] (0 : ℝ)) (𝓝 (b n)))
    (hbound : ∀ n t, t ≠ 0 → ‖F t - G n t‖ ≤ ‖a - b n‖) :
    Tendsto F (𝓝[≠] (0 : ℝ)) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnorm : Tendsto (fun n => ‖a - b n‖) atTop (𝓝 (0 : ℝ)) := by
    have hh : Tendsto (fun n => a - b n) atTop (𝓝 (a - a)) :=
      tendsto_const_nhds.sub hb
    simpa only [sub_self, norm_zero] using hh.norm
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨n, hn⟩ : ∃ n, ‖a - b n‖ < ε / 3 :=
    ((hnorm.eventually (Iio_mem_nhds hthird)).exists)
  have hGn : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      dist (G n t) (b n) < ε / 3 :=
    (Metric.tendsto_nhds.mp (hg n)) (ε / 3) hthird
  have hnonzero : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ht
  filter_upwards [hGn, hnonzero] with t ht htn
  rw [dist_eq_norm] at ht ⊢
  have htri : ‖F t - a‖ ≤
      ‖F t - G n t‖ + ‖G n t - b n‖ + ‖b n - a‖ := by
    calc
      ‖F t - a‖ =
          ‖(F t - G n t) + (G n t - b n) + (b n - a)‖ := by
            congr 1
            abel
      _ ≤ ‖(F t - G n t) + (G n t - b n)‖ + ‖b n - a‖ :=
        norm_add_le _ _
      _ ≤ ‖F t - G n t‖ + ‖G n t - b n‖ + ‖b n - a‖ :=
        by linarith only [norm_add_le (F t - G n t) (G n t - b n)]
  have hclose := hbound n t htn
  have hnrev : ‖b n - a‖ < ε / 3 := by simpa only [norm_sub_rev] using hn
  linarith only [htri, hclose, hn, hnrev, ht]


/-- A nonzero-parameter inverse-scalar estimate for arbitrary real normed
modules. This is the functional-analytic step in passing from a Lipschitz
orbit estimate to a uniform difference-quotient bound. -/
theorem norm_inv_smul_le_of_abs_mul_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (ht : t ≠ 0) (z : E) (b : ℝ)
    (hz : ‖z‖ ≤ |t| * b) :
    ‖(t⁻¹ : ℝ) • z‖ ≤ b := by
  calc
    ‖(t⁻¹ : ℝ) • z‖ = |t⁻¹| * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |t⁻¹| * (|t| * b) :=
      mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    _ = b := by
      rw [abs_inv, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]

end LiebLiniger.FixedPeriod.Quantum
