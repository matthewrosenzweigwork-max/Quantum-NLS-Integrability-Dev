import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms
import NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse.Majorant
import NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse.Sequence
import NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse.Interval

/-!
# IN-POSITIVE-INVERSE: the positive Riccati inverse, with no change of radius


Crosswalk: `NlsGge.InfiniteVolume.PositiveEnergy.riccati_inverse_bound`.

The proof follows the source in order: the coefficientwise inverse majorant
(`RiccatiInverse/Majorant.lean`), the factorial sequence estimate (`RiccatiInverse/Sequence.lean`)
and the grade cancellation on an interval (`RiccatiInverse/Interval.lean`); this file assembles the
pointwise estimate, its finiteness consequence and the integrated estimate (Tonelli).
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

open RiccatiInverse

/-- The pointwise estimate for one admissible damping `θ`. -/
theorem riccati_inverse_pointwise {p a b : ℝ} (hp : 2 < p) (ha : 0 ≤ a) (hb : 0 < b) (θ : ℝ)
    (hθ : (2 : ℝ) ^ (-(p / 2 - 1)) < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (v : SmoothLocal) (x : ℝ), riccatiNorm p a b 1 v x < ⊤ →
      (∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2))
          ^ (1 / 2 : ℝ) ≤
        riccatiNorm p a b 1 v x *
          inverseMajorant (p / 2 - 1) (C * (riccatiNorm p a b θ v x).toNNReal) := by
  obtain ⟨C, hC, hseq⟩ := sequence_inverse_bound hp ha hb hθ hθ1
  refine ⟨C, hC, fun v x hR => ?_⟩
  have hR' : rsq p a b 1 (fun k => ‖NlsGge.Hierarchy.Positive.riccatiCoefficient v.toFun (k + 1) x‖)
      < ⊤ := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hR
  exact hseq (fun k => ‖NlsGge.Hierarchy.Positive.riccatiCoefficient v.toFun (k + 1) x‖)
    (fun j => ‖iteratedDeriv j v.toFun x‖) (fun k => norm_nonneg _) (fun j => norm_nonneg _)
    (fun j => norm_iteratedDeriv_le_majorant (contDiff_smoothLocal v) j x) hR'

theorem two_rpow_neg_lt_one {p : ℝ} (hp : 2 < p) : (2 : ℝ) ^ (-(p / 2 - 1)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem riccati_inverse_bound {p a b : ℝ} (hp : 2 < p) (ha : 0 ≤ a) (hb : 0 < b) :
    -- G_{p/2-1} is finite at every finite nonnegative argument
    (∀ t : ℝ≥0, inverseMajorant (p / 2 - 1) t ≠ ⊤) ∧
    -- pointwise inverse estimate, for every damping 2^{-(p/2-1)} < θ < 1
    (∀ θ : ℝ, (2 : ℝ) ^ (-(p / 2 - 1)) < θ → θ < 1 →
      ∃ C : ℝ≥0, 0 < C ∧ ∀ (v : SmoothLocal) (x : ℝ), riccatiNorm p a b 1 v x < ⊤ →
        (∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2))
            ^ (1 / 2 : ℝ) ≤
          riccatiNorm p a b 1 v x *
            inverseMajorant (p / 2 - 1) (C * (riccatiNorm p a b θ v x).toNNReal)) ∧
    -- in particular: finite Riccati square sum ⇒ finite derivative square sum at the same point
    (∀ (v : SmoothLocal) (x : ℝ), riccatiNorm p a b 1 v x < ⊤ →
      (∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) < ⊤) ∧
    -- integrated estimate on every bounded interval of positive length
    (∀ α β : ℝ, α < β → ∃ C : ℝ≥0, 0 < C ∧ ∀ v : SmoothLocal,
      (∫⁻ x in Set.Icc α β, energy p a b v x) ≠ ⊤ →
        factorialDerivativeNormSq p a b (Set.Icc α β) v ≤
          (C : ℝ≥0∞) * (∫⁻ x in Set.Icc α β, energy p a b v x) *
            inverseMajorant (p / 2 - 1)
              (C * NNReal.sqrt (∫⁻ x in Set.Icc α β, energy p a b v x).toNNReal) ^ 2) := by
  have hd : 0 < p / 2 - 1 := by linarith
  have hG : ∀ t : ℝ≥0, inverseMajorant (p / 2 - 1) t ≠ ⊤ := fun t => inverseMajorant_ne_top hd t
  -- a fixed admissible damping
  set θ₀ : ℝ := ((2 : ℝ) ^ (-(p / 2 - 1)) + 1) / 2 with hθ₀
  have h2lt := two_rpow_neg_lt_one hp
  have hθ₀a : (2 : ℝ) ^ (-(p / 2 - 1)) < θ₀ := by rw [hθ₀]; linarith
  have hθ₀b : θ₀ < 1 := by rw [hθ₀]; linarith
  have hθ₀0 : 0 < θ₀ := lt_trans (by positivity) hθ₀a
  refine ⟨hG, fun θ hθ hθ1 => riccati_inverse_pointwise hp ha hb θ hθ hθ1, ?_, ?_⟩
  · -- finiteness at the same point
    intro v x hR
    obtain ⟨C, _, hpt⟩ := riccati_inverse_pointwise hp ha hb θ₀ hθ₀a hθ₀b
    have h := hpt v x hR
    have hfin : riccatiNorm p a b 1 v x *
        inverseMajorant (p / 2 - 1) (C * (riccatiNorm p a b θ₀ v x).toNNReal) < ⊤ :=
      ENNReal.mul_lt_top hR (lt_top_iff_ne_top.mpr (hG _))
    rw [← rpow_half_sq (∑' j : ℕ, weight p a b j *
      ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2))]
    exact ENNReal.pow_lt_top (lt_of_le_of_lt h hfin)
  · -- the integrated estimate
    intro α β hαβ
    obtain ⟨C₁, _, hpt⟩ := riccati_inverse_pointwise hp ha hb θ₀ hθ₀a hθ₀b
    obtain ⟨C₂, hC₂⟩ := riccatiNormSq_le_interval_energy (p := p) ha hb hθ₀0 hθ₀b hαβ
    set Cf : ℝ≥0 := 1 + C₁ * NNReal.sqrt C₂ with hCf
    refine ⟨Cf, by positivity, fun v hE => ?_⟩
    set E := ∫⁻ x in Set.Icc α β, energy p a b v x with hE_def
    set Gv := inverseMajorant (p / 2 - 1) (Cf * NNReal.sqrt E.toNNReal) with hGv
    have hGv1 : 1 ≤ Gv := one_le_inverseMajorant _ _
    -- the pointwise squared estimate on the interval
    have hptI : ∀ x ∈ Set.Icc α β,
        (∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) ≤
          energy p a b v x * Gv ^ 2 := by
      intro x hx
      have hRe := riccatiNormSq_one_le_energy (p := p) (a := a) (b := b) v x
      by_cases hR : riccatiNorm p a b 1 v x < ⊤
      · have h := hpt v x hR
        -- the damped norm is controlled by the interval energy
        have hθsq := hC₂ v x hx
        have hmono : C₁ * (riccatiNorm p a b θ₀ v x).toNNReal ≤ Cf * NNReal.sqrt E.toNNReal := by
          have hsqE : (riccatiNormSq p a b θ₀ v x).toNNReal ≤ C₂ * E.toNNReal := by
            have := ENNReal.toNNReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hE) hθsq
            rwa [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe] at this
          have hRθ : (riccatiNorm p a b θ₀ v x).toNNReal ≤ NNReal.sqrt C₂ * NNReal.sqrt E.toNNReal := by
            rw [riccatiNorm, ENNReal.toNNReal_rpow, ← NNReal.sqrt_mul, NNReal.sqrt_eq_rpow]
            exact NNReal.rpow_le_rpow hsqE (by norm_num)
          calc C₁ * (riccatiNorm p a b θ₀ v x).toNNReal
              ≤ C₁ * (NNReal.sqrt C₂ * NNReal.sqrt E.toNNReal) := by gcongr
            _ = (C₁ * NNReal.sqrt C₂) * NNReal.sqrt E.toNNReal := by ring
            _ ≤ Cf * NNReal.sqrt E.toNNReal := by gcongr; exact le_add_self
        have hGle := inverseMajorant_mono (p / 2 - 1) hmono
        calc (∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2))
            = ((∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2))
                ^ (1 / 2 : ℝ)) ^ 2 := (rpow_half_sq _).symm
          _ ≤ (riccatiNorm p a b 1 v x *
                inverseMajorant (p / 2 - 1) (C₁ * (riccatiNorm p a b θ₀ v x).toNNReal)) ^ 2 := by
              gcongr
          _ = riccatiNormSq p a b 1 v x *
                inverseMajorant (p / 2 - 1) (C₁ * (riccatiNorm p a b θ₀ v x).toNNReal) ^ 2 := by
              rw [mul_pow, riccatiNorm, rpow_half_sq]
          _ ≤ energy p a b v x * Gv ^ 2 := by gcongr
      · have hRtop : riccatiNormSq p a b 1 v x = ⊤ := by
          by_contra hne
          exact hR (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hne)
        have heTop : energy p a b v x = ⊤ := top_le_iff.mp (hRtop ▸ hRe)
        rw [heTop, ENNReal.top_mul (pow_ne_zero 2 (zero_lt_one.trans_le hGv1).ne')]
        exact le_top
    -- Tonelli and integration
    have hmeas : ∀ j : ℕ, AEMeasurable (fun x => weight p a b j *
        ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) (volume.restrict (Set.Icc α β)) :=
      fun j => (((continuous_iteratedDeriv_smoothLocal v j).norm.pow 2).measurable.ennreal_ofReal
        |>.const_mul _).aemeasurable
    have hGv2 : Gv ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (hG _)
    calc factorialDerivativeNormSq p a b (Set.Icc α β) v
        = ∫⁻ x in Set.Icc α β, ∑' j : ℕ, weight p a b j *
            ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2) := by
          rw [lintegral_tsum hmeas, factorialDerivativeNormSq]
          congr 1; funext j
          exact (lintegral_const_mul' (weight p a b j) _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x in Set.Icc α β, energy p a b v x * Gv ^ 2 :=
          setLIntegral_mono' measurableSet_Icc hptI
      _ = E * Gv ^ 2 := lintegral_mul_const' _ _ hGv2
      _ ≤ (Cf : ℝ≥0∞) * E * Gv ^ 2 := by
          gcongr
          calc E = 1 * E := (one_mul E).symm
            _ ≤ (Cf : ℝ≥0∞) * E := by
                gcongr
                exact_mod_cast le_self_add

end NlsGge.InfiniteVolume.PositiveEnergy
