import NlsGge.InfiniteVolume.PositiveEnergy.RemainderBound
import NlsGge.InfiniteVolume.PositiveEnergy.MultiplierDecay
import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# MO-15 (A3): periodization of a compactly supported multiplier and its Fourier coefficients
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff FourierTransform SchwartzMap

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive.DerivativePlacement

noncomputable section

/-- Fourier coefficient of the scaled function: `𝓕 (ψ(L ·)) n = L⁻¹ multiplierFT ψ (2π n / L)`. -/
theorem fourierIntegral_scaled (ψ : ℝ → ℝ) {L : ℝ} (hL : 0 < L) (n : ℤ) :
    𝓕 (fun y : ℝ => (ψ (L * y) : ℂ)) (n : ℝ) =
      (L : ℂ)⁻¹ * multiplierFT ψ (2 * Real.pi * n / L) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  set g : ℝ → ℂ := fun s => Complex.exp (((-2 * Real.pi * (s / L) * n : ℝ) : ℂ) * Complex.I) * (ψ s : ℂ)
    with hg
  have h1 : ∀ v : ℝ, Complex.exp (((-2 * Real.pi * v * n : ℝ) : ℂ) * Complex.I) * (ψ (L * v) : ℂ) =
      g (L * v) := by
    intro v
    simp only [hg]
    congr 3
    field_simp
  simp_rw [h1]
  rw [MeasureTheory.Measure.integral_comp_mul_left g L]
  have h2 : multiplierFT ψ (2 * Real.pi * n / L) = ∫ s : ℝ, g s := by
    unfold multiplierFT
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [hg]
    rw [mul_comm]
    congr 3
    push_cast
    ring
  rw [h2, abs_of_pos (inv_pos.mpr hL)]
  simp [Complex.real_smul]

/-- Poisson summation for the periodization `∑_k ψ(t + kL)` of a smooth compactly supported `ψ`. -/
theorem periodization_poisson {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {L : ℝ} (hL : 0 < L) (t : ℝ) :
    ∑' k : ℤ, (ψ (t + k * L) : ℂ) =
      ∑' n : ℤ, ((L : ℂ)⁻¹ * multiplierFT ψ (2 * Real.pi * n / L)) *
        planeWave (2 * Real.pi * n / L) t := by
  have hsm : ContDiff ℝ ∞ (fun y : ℝ => (ψ (L * y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hψ.comp (contDiff_const.mul contDiff_id))
  have hcs : HasCompactSupport (fun y : ℝ => (ψ (L * y) : ℂ)) := by
    have : HasCompactSupport (fun y : ℝ => ψ (L * y)) :=
      hc.comp_isClosedEmbedding (Homeomorph.mulLeft₀ L hL.ne').isClosedEmbedding
    exact this.comp_left Complex.ofReal_zero
  have h := SchwartzMap.tsum_eq_tsum_fourier (hcs.toSchwartzMap hsm) (t / L)
  have e1 : ∀ n : ℤ, (hcs.toSchwartzMap hsm) (t / L + n) = (ψ (t + n * L) : ℂ) := by
    intro n
    show (ψ (L * (t / L + n)) : ℂ) = _
    congr 2
    field_simp
  have e2 : ∀ n : ℤ, 𝓕 (⇑(hcs.toSchwartzMap hsm)) (n : ℝ) =
      (L : ℂ)⁻¹ * multiplierFT ψ (2 * Real.pi * n / L) := by
    intro n
    exact fourierIntegral_scaled ψ hL n
  have e2' : ∀ n : ℤ, (𝓕 (hcs.toSchwartzMap hsm)) (n : ℝ) =
      (L : ℂ)⁻¹ * multiplierFT ψ (2 * Real.pi * n / L) := fun n => e2 n
  simp_rw [e1, e2'] at h
  rw [h]
  refine tsum_congr fun n => ?_
  congr 1
  rw [fourier_coe_apply]
  simp only [planeWave]
  congr 2
  push_cast
  field_simp

theorem eq_zero_of_nmem_Icc {ψ : ℝ → ℝ} {L : ℝ} (hs : tsupport ψ ⊆ Set.Icc 0 L) {x : ℝ}
    (hx : x ∉ Set.Icc 0 L) : ψ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hs h)

theorem endpoints_zero {ψ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hψ : Continuous ψ)
    (hs : tsupport ψ ⊆ Set.Icc 0 L) : ψ 0 = 0 ∧ ψ L = 0 := by
  constructor
  · by_contra h
    have h1 : ∀ᶠ x in nhds (0 : ℝ), ψ x ≠ 0 := hψ.continuousAt.eventually_ne h
    obtain ⟨x, hx, hxl⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))).exists
    exact hx (eq_zero_of_nmem_Icc hs (fun h => by linarith [h.1]))
  · by_contra h
    have h1 : ∀ᶠ x in nhds L, ψ x ≠ 0 := hψ.continuousAt.eventually_ne h
    obtain ⟨x, hx, hxl⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi L))).exists
    exact hx (eq_zero_of_nmem_Icc hs (fun h => by linarith [h.2]))

/-- on the cell `[0, L]` the periodization of `ψ` is `ψ` itself. -/
theorem periodization_eq_on_cell {ψ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hψ : Continuous ψ)
    (hs : tsupport ψ ⊆ Set.Icc 0 L) {t : ℝ} (ht : t ∈ Set.Icc 0 L) :
    ∑' k : ℤ, (ψ (t + k * L) : ℂ) = (ψ t : ℂ) := by
  obtain ⟨h0, hL0⟩ := endpoints_zero hL hψ hs
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    have : ψ (t + k * L) = 0 := by
      by_cases hin : t + k * L ∈ Set.Icc 0 L
      · rcases lt_or_gt_of_ne hk with hk | hk
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          have h3 : t + k * L ≤ 0 := by nlinarith [ht.2]
          have : t + k * L = 0 := le_antisymm h3 hin.1
          rw [this]; exact h0
        · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
          have h3 : L ≤ t + k * L := by nlinarith [ht.1]
          have : t + k * L = L := le_antisymm hin.2 h3
          rw [this]; exact hL0
      · exact eq_zero_of_nmem_Icc hs hin
    simp [this]

end

end NlsGge.InfiniteVolume.PositiveEnergy
