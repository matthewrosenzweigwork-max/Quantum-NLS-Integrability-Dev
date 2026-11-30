import NlsGge.Hierarchy.FullEnergyExistenceW01_38

/-!
# FP-02 generic lemma (L4, Gaussian-integral part): coercive Boltzmann weights on a Fourier plane

If `E z ≥ c ∑ᵢ ‖zᵢ‖² − C₀` with `c > 0` and `E` is a.e.-strongly measurable, then `exp(-E)` is integrable
for the planar product Lebesgue measure `planeVolume N`, `0 < ∫ exp(-E) ≤ e^{C₀} (π/c)^{2N+1}`, and the
extended integral is positive and finite.  (Unit period; no charge series is used.)
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.EnsembleAux

open MeasureTheory NlsGge.Pilot NlsGge.Measure
open scoped ENNReal

theorem exp_neg_le_of_coercive (N : ℕ) (E : FourierPlane N → ℝ) (c C₀ : ℝ)
    (hcoer : ∀ z, c * ∑ i : Fin (2 * N + 1), ‖z i‖ ^ 2 - C₀ ≤ E z) (z : FourierPlane N) :
    Real.exp (-E z) ≤ Real.exp C₀ * ∏ i, Real.exp (-c * ‖z i‖ ^ 2) := by
  rw [← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := hcoer z
  rw [Finset.mul_sum] at this
  simp only [neg_mul, Finset.sum_neg_distrib]
  linarith

theorem integrable_exp_neg_of_coercive (N : ℕ) (E : FourierPlane N → ℝ) (c C₀ : ℝ) (hc : 0 < c)
    (hE : AEStronglyMeasurable E (planeVolume N))
    (hcoer : ∀ z, c * ∑ i : Fin (2 * N + 1), ‖z i‖ ^ 2 - C₀ ≤ E z) :
    Integrable (fun z => Real.exp (-E z)) (planeVolume N) := by
  have hdom : Integrable (fun z : FourierPlane N => Real.exp C₀ * ∏ i, Real.exp (-c * ‖z i‖ ^ 2))
      (planeVolume N) :=
    (Integrable.fintype_prod (fun _ => integrable_complexGaussianKernel c hc)).const_mul _
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (Real.continuous_exp.comp_aestronglyMeasurable hE.neg)
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_neg_le_of_coercive N E c C₀ hcoer z

theorem integral_exp_neg_pos_le_of_coercive (N : ℕ) (E : FourierPlane N → ℝ) (c C₀ : ℝ) (hc : 0 < c)
    (hE : AEStronglyMeasurable E (planeVolume N))
    (hcoer : ∀ z, c * ∑ i : Fin (2 * N + 1), ‖z i‖ ^ 2 - C₀ ≤ E z) :
    0 < ∫ z, Real.exp (-E z) ∂(planeVolume N) ∧
      ∫ z, Real.exp (-E z) ∂(planeVolume N) ≤ Real.exp C₀ * (Real.pi / c) ^ (2 * N + 1) := by
  have hint := integrable_exp_neg_of_coercive N E c C₀ hc hE hcoer
  have hG : Integrable (fun z : FourierPlane N => ∏ i, Real.exp (-c * ‖z i‖ ^ 2)) (planeVolume N) :=
    Integrable.fintype_prod (fun _ => integrable_complexGaussianKernel c hc)
  constructor
  · have : NeZero (planeVolume N) := by unfold planeVolume; infer_instance
    exact integral_exp_pos hint
  · calc ∫ z, Real.exp (-E z) ∂(planeVolume N)
        ≤ ∫ z, Real.exp C₀ * ∏ i, Real.exp (-c * ‖z i‖ ^ 2) ∂(planeVolume N) :=
          integral_mono hint (hG.const_mul _) (exp_neg_le_of_coercive N E c C₀ hcoer)
      _ = Real.exp C₀ * ∏ _i : Fin (2 * N + 1), (Real.pi / c) := by
          rw [integral_const_mul]
          congr 1
          unfold planeVolume
          rw [integral_fintype_prod_eq_prod (fun _ (w : ℂ) => Real.exp (-c * ‖w‖ ^ 2)),
            integral_complexGaussianKernel c hc]
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Extended-integral form (the form of the raw Fourier partition `∫⁻ ofReal (exp (-E))`):
positive and finite. -/
theorem lintegral_exp_neg_pos_lt_top_of_coercive (N : ℕ) (E : FourierPlane N → ℝ) (c C₀ : ℝ)
    (hc : 0 < c) (hE : AEStronglyMeasurable E (planeVolume N))
    (hcoer : ∀ z, c * ∑ i : Fin (2 * N + 1), ‖z i‖ ^ 2 - C₀ ≤ E z) :
    0 < ∫⁻ z, ENNReal.ofReal (Real.exp (-E z)) ∂(planeVolume N) ∧
      ∫⁻ z, ENNReal.ofReal (Real.exp (-E z)) ∂(planeVolume N) < ⊤ := by
  have hint := integrable_exp_neg_of_coercive N E c C₀ hc hE hcoer
  obtain ⟨hpos, -⟩ := integral_exp_neg_pos_le_of_coercive N E c C₀ hc hE hcoer
  have hl := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)
  rw [← hl]
  exact ⟨ENNReal.ofReal_pos.mpr hpos, ENNReal.ofReal_lt_top⟩

end NlsGge.Signed.EnsembleAux
