import NlsGge.InfiniteVolume.Fields.GaussianLocalizationMean
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
Hilbert conditional-mean estimates used by ST-07. Every map and integral uses
the Borel ambient sigma-algebra of the physical smooth samples. The conditioning
sigma-algebra is explicitly the actual smooth restriction sigma-algebra.
-/

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.Signed.Periodic

/-- Localization and conditional expectation commute, and averaging the squared
norm of the conditional mean costs no increase of the unconditional constant.
This applies to every bounded localization operator and every Fourier tail
projection of such an operator. -/
theorem hilbert_conditional_mean_clm_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (S : ℝ → ℝ) [Fact (∀ r, 0 < S r)] (L s : ℝ) (O : TopologicalSpace.Opens ℝ)
    (μ : Measure (SmoothPeriodic L)) [IsFiniteMeasure μ]
    (K : SmoothPeriodic L → GaussianHilbert S L s) (hK : MemLp K 2 μ)
    (B : GaussianHilbert S L s →L[ℝ] V) :
    (fun u => B (μ[K | smoothRestrictionSigma L O] u)) =ᵐ[μ]
      μ[B ∘ K | smoothRestrictionSigma L O] ∧
    Integrable (fun u => ‖B (μ[K | smoothRestrictionSigma L O] u)‖ ^ 2) μ ∧
    (∫ u, ‖B (μ[K | smoothRestrictionSigma L O] u)‖ ^ 2 ∂μ) ≤
      ∫ u, ‖B (K u)‖ ^ 2 ∂μ ∧
    (∫⁻ u, ENNReal.ofReal (‖B (μ[K | smoothRestrictionSigma L O] u)‖ ^ 2) ∂μ) ≤
      ∫⁻ u, ENNReal.ofReal (‖B (K u)‖ ^ 2) ∂μ := by
  have hcomm := B.comp_condExp_comm (m := smoothRestrictionSigma L O)
    (hK.integrable (by norm_num))
  have hBK : MemLp (B ∘ K) 2 μ := B.comp_memLp' hK
  have hBI : Integrable (fun u => ‖B (K u)‖ ^ 2) μ := hBK.norm.integrable_sq
  have hCI : Integrable (fun u => ‖μ[B ∘ K | smoothRestrictionSigma L O] u‖ ^ 2) μ :=
    (hBK.condExp (by norm_num)).norm.integrable_sq
  have heq : (fun u => ‖B (μ[K | smoothRestrictionSigma L O] u)‖ ^ 2) =ᵐ[μ]
      (fun u => ‖μ[B ∘ K | smoothRestrictionSigma L O] u‖ ^ 2) :=
    hcomm.fun_comp (fun v => ‖v‖ ^ 2)
  have hI : Integrable (fun u => ‖B (μ[K | smoothRestrictionSigma L O] u)‖ ^ 2) μ :=
    hCI.congr heq.symm
  have hb : (∫ u, ‖B (μ[K | smoothRestrictionSigma L O] u)‖ ^ 2 ∂μ) ≤
      ∫ u, ‖B (K u)‖ ^ 2 ∂μ := by
    rw [integral_congr_ae heq]
    have h := integral_norm_condExp_rpow_le (m := smoothRestrictionSigma L O)
      (p := 2) (f := B ∘ K) (by norm_num)
      (by simpa only [Real.rpow_two, Function.comp_apply] using hBI)
    simpa only [Real.rpow_two, Function.comp_apply] using h
  refine ⟨hcomm, hI, hb, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun u => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hBI (Filter.Eventually.of_forall fun u => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hb

/-- The centered Hilbert residual has finite second moment before any conversion
of a nonnegative Fourier energy into a real number. -/
theorem hilbert_conditional_residual_memLp
    (S : ℝ → ℝ) [Fact (∀ r, 0 < S r)] (L s : ℝ) (O : TopologicalSpace.Opens ℝ)
    (μ : Measure (SmoothPeriodic L))
    (K : SmoothPeriodic L → GaussianHilbert S L s) (hK : MemLp K 2 μ) :
    MemLp (fun u => K u - μ[K | smoothRestrictionSigma L O] u) 2 μ :=
  hK.sub (hK.condExp (by norm_num))

end NlsGge.Thermodynamic.GaussianLocalization
