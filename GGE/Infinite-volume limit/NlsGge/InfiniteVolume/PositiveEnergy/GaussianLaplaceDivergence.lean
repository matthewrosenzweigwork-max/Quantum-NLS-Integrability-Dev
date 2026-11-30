import Mathlib

/-! The increasing-form implication in MO-17, independent of Gaussian realization. -/
open MeasureTheory Filter Set
open scoped Topology

noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- Increasing nonnegative forms with vanishing Laplace integrals diverge almost
surely. A bounded-limit event has probability zero, by the same positive Laplace
test as bounded convergence in the source proof. -/
theorem ae_tendsto_atTop_of_laplace_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n)) (h0 : ∀ n x, 0 ≤ Y n x)
    (hmono : ∀ᵐ x ∂μ, Monotone (fun n => Y n x))
    (hLaplace : Tendsto (fun n => ∫ x, Real.exp (-Y n x) ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => Y n x) atTop atTop := by
  have hi (n : ℕ) : Integrable (fun x => Real.exp (-Y n x)) μ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h0 n x))
  have hbounded (K : ℕ) : μ {x | ∀ n, Y n x ≤ (K : ℝ)} = 0 := by
    let A : Set Ω := {x | ∀ n, Y n x ≤ (K : ℝ)}
    have hA : MeasurableSet A := by
      simp only [A, ofPred_forall]
      exact MeasurableSet.iInter fun n => measurableSet_le (hY n) measurable_const
    have hb (n : ℕ) : μ.real A * Real.exp (-(K : ℝ)) ≤ ∫ x, Real.exp (-Y n x) ∂μ := by
      have h1 : (∫ x in A, Real.exp (-(K : ℝ)) ∂μ) ≤ ∫ x in A, Real.exp (-Y n x) ∂μ :=
        setIntegral_mono_on (integrable_const _) (hi n).integrableOn hA fun x hx =>
          Real.exp_le_exp.mpr (neg_le_neg (hx n))
      have h2 := setIntegral_le_integral (s := A) (hi n)
        (Eventually.of_forall fun x => (Real.exp_pos (-Y n x)).le)
      simpa only [setIntegral_const, smul_eq_mul] using h1.trans h2
    have hz : μ.real A * Real.exp (-(K : ℝ)) ≤ 0 :=
      ge_of_tendsto hLaplace (Eventually.of_forall hb)
    have hreal : μ.real A = 0 := by
      nlinarith only [hz, measureReal_nonneg (μ := μ) (s := A), Real.exp_pos (-(K : ℝ))]
    exact (measureReal_eq_zero_iff).1 hreal
  have hae (K : ℕ) : ∀ᵐ x ∂μ, ∃ n, (K : ℝ) < Y n x := by
    apply ae_iff.mpr
    simpa only [not_exists, not_lt] using hbounded K
  filter_upwards [hmono, ae_all_iff.2 hae] with x hx hlarge
  apply tendsto_atTop_atTop_of_monotone hx
  intro b
  obtain ⟨K, hK⟩ := exists_nat_gt b
  obtain ⟨n, hn⟩ := hlarge K
  exact ⟨n, (hK.trans hn).le⟩

/-- The trace bound from the Gaussian step supplies the required vanishing Laplace integrals. -/
theorem ae_tendsto_atTop_of_laplace_trace_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n)) (h0 : ∀ n x, 0 ≤ Y n x)
    (hmono : ∀ᵐ x ∂μ, Monotone (fun n => Y n x))
    (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (hbound : ∀ n, (∫ x, Real.exp (-Y n x) ∂μ) ≤ (1 + T n)⁻¹) :
    ∀ᵐ x ∂μ, Tendsto (fun n => Y n x) atTop atTop := by
  apply ae_tendsto_atTop_of_laplace_tendsto_zero μ Y hY h0 hmono
  apply squeeze_zero (fun n => integral_nonneg fun x => (Real.exp_pos _).le) hbound
  exact tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop hT)

end NlsGge.InfiniteVolume.PositiveEnergy
