import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The dimension-independent Fourier step of HI-10

Source: proof:HI-10, Fourier inversion and weighted Cauchy--Schwarz in
eq:D06-hilbert-sobolev. The codomain is an arbitrary complex Banach space;
the constants contain no codomain dimension or spatial volume. Applying this
to the cutoff Hilbert-valued functions and proving the derivative/Plancherel
bound remain separate obligations.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport

/-- Squared integral Cauchy--Schwarz, after establishing both L² premises. -/
theorem integral_mul_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤
      (∫ x, a x ^ 2 ∂μ) * (∫ x, b x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ))
    (by norm_num [Real.holderConjugate_iff])
    (Filter.Eventually.of_forall ha0) (Filter.Eventually.of_forall hb0)
    (by simpa using ha) (by simpa using hb)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have h0 : 0 ≤ ∫ x, a x * b x ∂μ :=
    integral_nonneg (fun x => mul_nonneg (ha0 x) (hb0 x))
  calc
    _ ≤ (Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ)) ^ 2 :=
      pow_le_pow_left₀ h0 h 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg _)),
        Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg _))]

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Weighted Fourier inversion bound, uniformly in every target Banach space.
Integrability of the Fourier transform is derived from the two weighted L²
conditions before using inversion. -/
theorem norm_sq_le_weighted_fourier (f : V → E) (hf : Integrable f)
    (w : V → ℝ) (hw : ∀ ξ, 0 < w ξ)
    (ha : MemLp (fun ξ => (w ξ)⁻¹) 2)
    (hb : MemLp (fun ξ => w ξ * ‖𝓕 f ξ‖) 2)
    (t : V) (ht : ContinuousAt f t) :
    ‖f t‖ ^ 2 ≤ (∫ ξ, ((w ξ)⁻¹) ^ 2) *
      ∫ ξ, (w ξ * ‖𝓕 f ξ‖) ^ 2 := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have he (ξ : V) : (w ξ)⁻¹ * (w ξ * ‖𝓕 f ξ‖) = ‖𝓕 f ξ‖ := by
    rw [← mul_assoc, inv_mul_cancel₀ (hw ξ).ne', one_mul]
  have hprod := ha.integrable_mul hb
  have hFnorm : Integrable (fun ξ => ‖𝓕 f ξ‖) := by
    change Integrable (fun ξ => (w ξ)⁻¹ * (w ξ * ‖𝓕 f ξ‖)) at hprod
    simpa only [he] using hprod
  have hF : Integrable (𝓕 f) := (integrable_norm_iff hc.aestronglyMeasurable).mp hFnorm
  have hinv : ‖f t‖ ≤ ∫ ξ, ‖𝓕 f ξ‖ := by
    rw [← hf.fourierInv_fourier_eq hF ht, Real.fourierInv_eq]
    exact (norm_integral_le_integral_norm _).trans_eq (by simp only [Circle.norm_smul])
  calc
    _ ≤ (∫ ξ, ‖𝓕 f ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hinv 2
    _ = (∫ ξ, (w ξ)⁻¹ * (w ξ * ‖𝓕 f ξ‖)) ^ 2 := by simp only [he]
    _ ≤ _ := integral_mul_sq_le ha hb (fun ξ => (inv_pos.mpr (hw ξ)).le)
      (fun ξ => mul_nonneg (hw ξ).le (norm_nonneg _))

/-- The reciprocal Sobolev weight is genuinely L² exactly in the source range
2s > dim(V). This constant depends only on the time-variable space and s. -/
theorem inverse_sobolev_weight_memLp (s : ℕ)
    (hs : (Module.finrank ℝ V : ℝ) < 2 * (s : ℝ)) :
    MemLp (fun ξ : V => (((1 : ℝ) + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2))⁻¹) 2 := by
  have hc : Continuous (fun ξ : V => (((1 : ℝ) + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2))⁻¹) := by
    apply Continuous.inv₀
    · apply Continuous.rpow_const (by fun_prop)
      intro ξ
      exact Or.inl (by positivity)
    · intro ξ
      exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure V)) hs
  convert hi using 1
  ext ξ
  rw [← Real.rpow_neg (by positivity : 0 ≤ (1 : ℝ) + ‖ξ‖ ^ 2),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- The precise weighted Fourier estimate used by the source. Its right hand
side is a genuine finite integral under the given weighted-L² premise. -/
theorem norm_sq_le_sobolev_fourier (f : V → E) (hf : Integrable f)
    (s : ℕ) (hs : (Module.finrank ℝ V : ℝ) < 2 * (s : ℝ))
    (hfreq : MemLp (fun ξ => ((1 : ℝ) + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2) * ‖𝓕 f ξ‖) 2)
    (t : V) (ht : ContinuousAt f t) :
    ‖f t‖ ^ 2 ≤
      (∫ ξ : V, ((1 : ℝ) + ‖ξ‖ ^ 2) ^ (-(s : ℝ))) *
      ∫ ξ : V, ((1 : ℝ) + ‖ξ‖ ^ 2) ^ s * ‖𝓕 f ξ‖ ^ 2 := by
  have h := norm_sq_le_weighted_fourier f hf
    (fun ξ => ((1 : ℝ) + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2))
    (fun ξ => Real.rpow_pos_of_pos (by positivity) _)
    (inverse_sobolev_weight_memLp s hs) hfreq t ht
  have ha (ξ : V) : (((1 : ℝ) + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2))⁻¹ ^ 2 =
      ((1 : ℝ) + ‖ξ‖ ^ 2) ^ (-(s : ℝ)) := by
    rw [← Real.rpow_neg (by positivity : 0 ≤ (1 : ℝ) + ‖ξ‖ ^ 2),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hb (ξ : V) : (((1 : ℝ) + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2) * ‖𝓕 f ξ‖) ^ 2 =
      ((1 : ℝ) + ‖ξ‖ ^ 2) ^ s * ‖𝓕 f ξ‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    simp only [Nat.cast_ofNat]
    rw [show (s : ℝ) / 2 * 2 = s by ring, Real.rpow_natCast]
  simpa only [ha, hb] using h

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
