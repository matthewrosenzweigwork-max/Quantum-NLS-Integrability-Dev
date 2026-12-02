import LiebLiniger.FixedPeriod.Quantum.Q0005StrongGenerator
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.MetricSpace.Basic

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

/-- A Hilbert-space Cauchy criterion from the limiting squared norm and
successive (not joint) scalar-product limits. In particular, the scalar
pairing only needs to converge in the second parameter for each fixed
nonzero first parameter, followed by convergence of those limits. -/
theorem exists_tendsto_of_norm_sq_and_iterated_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    (q : ℝ → E) (a : ℝ) (b : ℝ → ℝ)
    (h_norm : Tendsto (fun t : ℝ => ‖q t‖ ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 a))
    (h_b : Tendsto b (𝓝[≠] (0 : ℝ)) (𝓝 a))
    (h_inner : ∀ s : ℝ, s ≠ 0 →
      Tendsto (fun t : ℝ => (inner ℂ (q s) (q t)).re)
        (𝓝[≠] (0 : ℝ)) (𝓝 (b s))) :
    ∃ v : E, Tendsto q (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
  let F : Filter ℝ := 𝓝[≠] (0 : ℝ)
  have hF : F.NeBot := by dsimp [F]; infer_instance
  haveI : F.NeBot := hF
  have h_cauchy : Cauchy (F.map q) := by
    apply (Metric.uniformity_basis_dist.cauchy_iff).2
    constructor
    · infer_instance
    · intro ε hε
      let δ : ℝ := ε ^ 2 / 32
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hn : ∀ᶠ t in F, |‖q t‖ ^ 2 - a| < δ := by
        simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp h_norm) δ hδ
      have hb : ∀ᶠ s in F, |b s - a| < δ := by
        simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp h_b) δ hδ
      obtain ⟨s, hns, hbs, hs0⟩ :=
        (hn.and (hb.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in F, t ∈ ({0} : Set ℝ)ᶜ))).exists
      have hs : s ≠ 0 := by simpa using hs0
      have hp : ∀ᶠ t in F,
          |(inner ℂ (q s) (q t)).re - b s| < δ := by
        simpa only [Real.dist_eq] using
          (Metric.tendsto_nhds.mp (h_inner s hs)) δ hδ
      have h_close : ∀ᶠ t in F, ‖q s - q t‖ < ε / 2 := by
        filter_upwards [hn, hp] with t hnt hpt
        have hns' : ‖q s‖ ^ 2 < a + δ := by
          have hh := (abs_lt.mp hns).2
          linarith
        have hbs' : a - δ < b s := by
          have hh := (abs_lt.mp hbs).1
          linarith
        have hnt' : ‖q t‖ ^ 2 < a + δ := by
          have hh := (abs_lt.mp hnt).2
          linarith
        have hpt' : b s - δ < (inner ℂ (q s) (q t)).re := by
          have hh := (abs_lt.mp hpt).1
          linarith
        have hnorm := norm_sub_sq (𝕜 := ℂ) (q s) (q t)
        have h_sq : ‖q s - q t‖ ^ 2 < (ε / 2) ^ 2 := by
          rw [hnorm]
          dsimp [δ] at *
          nlinarith [sq_nonneg ε]
        nlinarith [norm_nonneg (q s - q t)]
      let S : Set E := {x | ‖q s - x‖ < ε / 2}
      have hS : S ∈ F.map q := by
        apply Filter.mem_map.mpr
        exact h_close
      refine ⟨S, hS, ?_⟩
      intro x hx y hy
      change ‖q s - x‖ < ε / 2 at hx
      change ‖q s - y‖ < ε / 2 at hy
      change dist x y < ε
      rw [dist_eq_norm]
      calc
        ‖x - y‖ = ‖(x - q s) + (q s - y)‖ := by congr 1; abel
        _ ≤ ‖x - q s‖ + ‖q s - y‖ := norm_add_le _ _
        _ = ‖q s - x‖ + ‖q s - y‖ := by rw [norm_sub_rev]
        _ < ε := by linarith
  exact cauchy_map_iff_exists_tendsto.mp h_cauchy


/-- The iterated first-derivative limit needed for the physical Weyl
difference quotients; no two-variable differentiation is assumed. -/
theorem derivative_neg_slope_re_tendsto
    (F : ℝ → ℂ) (d : ℂ) (hd : HasDerivAt (deriv F) d 0) :
    Tendsto
      (fun s : ℝ => ((s⁻¹ : ℝ) • (deriv F (-s) - deriv F 0)).re)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-d.re)) := by
  have hd' : HasDerivAt (deriv F) d ((0 : ℝ) - 0) := by
    simpa using hd
  have hc : HasDerivAt (fun s : ℝ => deriv F (-s)) (-d) 0 := by
    simpa only [zero_sub, neg_zero] using
      hd'.comp_const_sub (0 : ℝ) (0 : ℝ)
  have h := hc.tendsto_slope_zero
  have hr := (Complex.continuous_re.tendsto (-d)).comp h
  simpa only [Function.comp_def, zero_add, neg_zero, Complex.neg_re] using hr

end LiebLiniger.FixedPeriod.Quantum
