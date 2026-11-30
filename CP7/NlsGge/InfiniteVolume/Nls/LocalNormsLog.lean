import NlsGge.InfiniteVolume.Nls.PathSpaces
import NlsGge.InfiniteVolume.Nls.LocalNorms
import NlsGge.InfiniteVolume.Nls.MajorantHelpers
import NlsGge.InfiniteVolume.Nls.UniformSobolev
import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms

/-!
# NS-10: length-independent local logarithmic norm


estimate IN-POSITIVE-INVERSE (pointwise form, `b = 1`) is combined with the length-uniform bound
`sup_I R_θ² ≤ C E_I` (`UniformSobolev.lean`), `R_1² ≤ e` and Tonelli, giving
`𝒩_I(v)² ≤ E_I G_{p/2-1}(C √E_I)²` with a constant independent of `I`; the growth bound
`G_d(t) ≤ exp(C_d(1 + t^{1/d}))` (`MajorantHelpers.lean`) and `½ log E ≤ ((p-2)/2) E^{1/(p-2)}` give
the logarithmic estimate.  Order-connected sets of measure at least one (bounded or unbounded, any
endpoint convention) are treated directly: the uniform sup bound is local, so no exhaustion is needed.
-/

noncomputable section
open scoped ContDiff ENNReal NNReal Topology
open MeasureTheory Filter NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

open NlsGge.InfiniteVolume.PositiveEnergy NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse

/-- The length-uniform integrated inverse estimate (source `eq:D01-uniform-inverse`, squared). -/
theorem factorialDerivativeNormSq_le_uniform {p a b : ℝ} (hp : 2 < p) (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ Cf : ℝ≥0, ∀ I : Set ℝ, MeasurableSet I → I.OrdConnected → (1 : ℝ≥0∞) ≤ volume I →
      ∀ v : SmoothLocal, (∫⁻ x in I, energy p a b v x) ≠ ⊤ →
        factorialDerivativeNormSq p a b I v ≤
          (∫⁻ x in I, energy p a b v x) *
            inverseMajorant (p / 2 - 1)
              (Cf * NNReal.sqrt (∫⁻ x in I, energy p a b v x).toNNReal) ^ 2 := by
  have hd : 0 < p / 2 - 1 := by linarith
  have hG : ∀ t : ℝ≥0, inverseMajorant (p / 2 - 1) t ≠ ⊤ := fun t => inverseMajorant_ne_top hd t
  set θ₀ : ℝ := ((2 : ℝ) ^ (-(p / 2 - 1)) + 1) / 2 with hθ₀
  have h2lt := two_rpow_neg_lt_one hp
  have hθ₀a : (2 : ℝ) ^ (-(p / 2 - 1)) < θ₀ := by rw [hθ₀]; linarith
  have hθ₀b : θ₀ < 1 := by rw [hθ₀]; linarith
  have hθ₀0 : 0 < θ₀ := lt_trans (by positivity) hθ₀a
  obtain ⟨C₁, _, hpt⟩ := riccati_inverse_pointwise hp ha hb θ₀ hθ₀a hθ₀b
  obtain ⟨C₂, hC₂⟩ := riccatiNormSq_le_uniform (p := p) ha hb hθ₀0 hθ₀b
  refine ⟨1 + C₁ * NNReal.sqrt C₂, fun I hIm hIo hvol v hE => ?_⟩
  set Cf : ℝ≥0 := 1 + C₁ * NNReal.sqrt C₂ with hCf
  set E := ∫⁻ x in I, energy p a b v x with hE_def
  set Gv := inverseMajorant (p / 2 - 1) (Cf * NNReal.sqrt E.toNNReal) with hGv
  have hGv1 : 1 ≤ Gv := one_le_inverseMajorant _ _
  have hptI : ∀ x ∈ I,
      (∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) ≤
        energy p a b v x * Gv ^ 2 := by
    intro x hx
    have hRe := riccatiNormSq_one_le_energy (p := p) (a := a) (b := b) v x
    by_cases hR : riccatiNorm p a b 1 v x < ⊤
    · have h := hpt v x hR
      have hθsq := hC₂ I hIo hvol v x hx
      have hmono : C₁ * (riccatiNorm p a b θ₀ v x).toNNReal ≤ Cf * NNReal.sqrt E.toNNReal := by
        have hsqE : (riccatiNormSq p a b θ₀ v x).toNNReal ≤ C₂ * E.toNNReal := by
          have := ENNReal.toNNReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hE) hθsq
          rwa [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe] at this
        have hRθ : (riccatiNorm p a b θ₀ v x).toNNReal ≤
            NNReal.sqrt C₂ * NNReal.sqrt E.toNNReal := by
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
  have hmeas : ∀ j : ℕ, AEMeasurable (fun x => weight p a b j *
      ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) (volume.restrict I) :=
    fun j => (((continuous_iteratedDeriv_smoothLocal v j).norm.pow 2).measurable.ennreal_ofReal
      |>.const_mul _).aemeasurable
  have hGv2 : Gv ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (hG _)
  calc factorialDerivativeNormSq p a b I v
      = ∫⁻ x in I, ∑' j : ℕ, weight p a b j *
          ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2) := by
        rw [lintegral_tsum hmeas, factorialDerivativeNormSq]
        congr 1; funext j
        exact (lintegral_const_mul' (weight p a b j) _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x in I, energy p a b v x * Gv ^ 2 := setLIntegral_mono' hIm hptI
    _ = E * Gv ^ 2 := lintegral_mul_const' _ _ hGv2

theorem local_factorial_norm_log_bound
    (p a : ℝ) (hp : 4 ≤ p) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ I : Set ℝ, MeasurableSet I → Set.OrdConnected I → (1 : ℝ≥0∞) ≤ volume I →
      ∀ v : SmoothLocal,
        let E := ∫⁻ x in I, PositiveEnergy.energy p a 1 v x
        E < ⊤ →
        ∃ hfin : PositiveEnergy.factorialDerivativeNormSq p a 1 I v < ⊤,
          max 0 (Real.log (PositiveEnergy.factorialDerivativeNorm p a 1 I ⟨v, hfin⟩)) ≤
            C * (1 + E.toReal ^ (1 / (p - 2))) := by
  have hp2 : 2 < p := by linarith
  have hd : 0 < p / 2 - 1 := by linarith
  obtain ⟨Cf, hkey⟩ := factorialDerivativeNormSq_le_uniform hp2 ha one_pos
  obtain ⟨CG, hCG, hGrow⟩ := inverseMajorant_exponential_growth (p / 2 - 1) hd
  set K : ℝ := (Cf : ℝ) ^ (1 / (p / 2 - 1)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨CG + (p - 2) / 2 + CG * K, by nlinarith, ?_⟩
  intro I hIm hIo hvol v E hE
  set G := inverseMajorant (p / 2 - 1) (Cf * NNReal.sqrt E.toNNReal) with hG_def
  have hGtop : G ≠ ⊤ := inverseMajorant_ne_top hd _
  have hb := hkey I hIm hIo hvol v hE.ne
  have hfin : factorialDerivativeNormSq p a 1 I v < ⊤ :=
    lt_of_le_of_lt hb (ENNReal.mul_lt_top hE (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hGtop)))
  refine ⟨hfin, ?_⟩
  -- real-valued bounds
  set E' := E.toReal with hE'
  have hE'0 : 0 ≤ E' := ENNReal.toReal_nonneg
  set GR := G.toReal with hGR
  have hGR1 : 1 ≤ GR := by
    have := ENNReal.toReal_mono hGtop (one_le_inverseMajorant (p / 2 - 1)
      (Cf * NNReal.sqrt E.toNNReal))
    simpa using this
  have ht : ((Cf * NNReal.sqrt E.toNNReal : ℝ≥0) : ℝ) = Cf * Real.sqrt E' := by
    push_cast
    rfl
  have hGexp : GR ≤ Real.exp (CG * (1 + K * E' ^ (1 / (p - 2)))) := by
    have h1 := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
      (hGrow (Cf * NNReal.sqrt E.toNNReal))
    have h2 : (((Cf * NNReal.sqrt E.toNNReal : ℝ≥0) : ℝ)) ^ (1 / (p / 2 - 1)) =
        K * E' ^ (1 / (p - 2)) := by
      rw [ht, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hE'0]
      congr 2
      have : p / 2 - 1 ≠ 0 := by linarith
      field_simp
    rw [h2] at h1
    exact h1
  have hNsq : (factorialDerivativeNormSq p a 1 I v).toReal ≤ E' * GR ^ 2 := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hE.ne (ENNReal.pow_ne_top hGtop)) hb
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow] at this
  set N := factorialDerivativeNorm p a 1 I ⟨v, hfin⟩ with hN_def
  have hN : N ≤ Real.sqrt E' * GR := by
    rw [hN_def]
    unfold factorialDerivativeNorm
    calc Real.sqrt ((factorialDerivativeNormSq p a 1 I v).toReal) ≤ Real.sqrt (E' * GR ^ 2) :=
          Real.sqrt_le_sqrt hNsq
      _ = Real.sqrt E' * GR := by
          rw [Real.sqrt_mul hE'0, Real.sqrt_sq (by linarith)]
  set s := E' ^ (1 / (p - 2)) with hs
  have hs0 : 0 ≤ s := by positivity
  have hRHS : 0 ≤ (CG + (p - 2) / 2 + CG * K) * (1 + s) := by
    have : 0 ≤ CG + (p - 2) / 2 + CG * K := by nlinarith
    positivity
  refine max_le hRHS ?_
  by_cases hN1 : N ≤ 1
  · exact (Real.log_nonpos (Real.sqrt_nonneg _) hN1).trans hRHS
  push Not at hN1
  have hsq0 : 0 < Real.sqrt E' := by
    by_contra h0
    push Not at h0
    have : Real.sqrt E' * GR ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (by linarith)
    linarith
  have hE'pos : 0 < E' := Real.sqrt_pos.mp hsq0
  have hspos : 0 < s := Real.rpow_pos_of_pos hE'pos _
  -- `log √E ≤ ((p-2)/2) s`
  have hlogsq : Real.log (Real.sqrt E') ≤ (p - 2) / 2 * s := by
    have hsqrt : Real.sqrt E' = s ^ ((p - 2) / 2) := by
      rw [hs, ← Real.rpow_mul hE'0, Real.sqrt_eq_rpow]
      congr 1
      have : p - 2 ≠ 0 := by linarith
      field_simp
    rw [hsqrt, Real.log_rpow hspos]
    have := Real.log_le_sub_one_of_pos hspos
    have hp2' : 0 ≤ (p - 2) / 2 := by linarith
    nlinarith
  have hlogG : Real.log GR ≤ CG * (1 + K * s) := by
    calc Real.log GR ≤ Real.log (Real.exp (CG * (1 + K * s))) :=
          Real.log_le_log (by linarith) hGexp
      _ = CG * (1 + K * s) := Real.log_exp _
  calc Real.log N ≤ Real.log (Real.sqrt E' * GR) := Real.log_le_log (by linarith) hN
    _ = Real.log (Real.sqrt E') + Real.log GR :=
        Real.log_mul hsq0.ne' (by linarith)
    _ ≤ (p - 2) / 2 * s + CG * (1 + K * s) := add_le_add hlogsq hlogG
    _ ≤ (CG + (p - 2) / 2 + CG * K) * (1 + s) := by nlinarith

end NlsGge.InfiniteVolume.Nls
