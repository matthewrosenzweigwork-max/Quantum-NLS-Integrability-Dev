import NlsGge.Signed.CovarianceConvolutionBridge
import NlsGge.Signed.CovarianceConvolutionWeights
import NlsGge.Signed.CovarianceConvolutionPower
import NlsGge.Signed.CovarianceConvolutionCoeff
import NlsGge.Signed.GaussianWordMomentFiniteness

/-!
# FP-16 final helpers: steps (W), (G5), (G6)

Helper file (untracked, reuse worker). Not the production file `NlsGge/Signed/CovarianceConvolution.lean`,
which is not created until rev3 is approved and DGWS is admitted.

* `latticeWeight_bounds` (W): the lattice weights are comparable to `stretchQ p b (k h) / L`,
  with `a = (B C)⁻¹`, `A = 2 (η c)⁻¹`, from `evenSeries_inv_bounds` at `x = k h`.
* `halfLine_compl_Ici_null`, `covarianceMoment_eq_lintegral` (G5 support): the half-line measure lives on `[0, ∞)`.
* `pi_integral_pow_le` (G6): integrability and the real integral bound of `(∑ xᵢ)^d` under the product
  measure, in `ENNReal` then converted to real only after finiteness of the moment.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace NlsGge.Signed.Periodic

open NlsGge.Signed.CovarianceAux

theorem div_eq_mul_inv_aux (κ L s : ℝ) (hL : 0 < L) (hs : 0 < s) :
    κ / (L * s) = κ * s⁻¹ / L := by
  field_simp

/-- (W) Lattice weight bounds: `a q(kh)/L ≤ w_k ≤ A q(kh)/L` with `a = (BC)⁻¹`, `A = 2(ηc)⁻¹`. -/
theorem latticeWeight_bounds {p b B η c C : ℝ} {sc : ℕ → ℝ} (hp : 2 < p) (hb : 0 < b)
    (hB : 0 < B) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hF : ∀ r : ℝ, c * (stretchQ p b |r|)⁻¹ ≤ factorialSymbol p b r ∧
        factorialSymbol p b r ≤ C * (stretchQ p b |r|)⁻¹)
    (hsc : ∀ j : ℕ, |sc j| ≤ B * factorialWeight p b j)
    (hlow : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r)
    {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (B * C)⁻¹ * stretchQ p b ((k : ℝ) * (2 * Real.pi / L)) / L ≤
        latticeWeight (evenSeries sc) L k ∧
      latticeWeight (evenSeries sc) L k ≤
        2 * (η * c)⁻¹ * stretchQ p b ((k : ℝ) * (2 * Real.pi / L)) / L := by
  have hx : 0 ≤ (k : ℝ) * (2 * Real.pi / L) :=
    mul_nonneg (Nat.cast_nonneg k) (div_nonneg (by positivity) hL.le)
  have hSpos := sourceSymbol_pos hp hb hη hlow ((k : ℝ) * (2 * Real.pi / L))
  obtain ⟨h1, h2⟩ :=
    evenSeries_inv_bounds hp hb hB hη hc hC hF hsc hlow ((k : ℝ) * (2 * Real.pi / L))
  rw [abs_of_nonneg hx] at h1 h2
  have hLW : latticeWeight (evenSeries sc) L k =
      (if k = 0 then (1 : ℝ) else 2) * (evenSeries sc ((k : ℝ) * (2 * Real.pi / L)))⁻¹ / L := by
    unfold latticeWeight
    exact div_eq_mul_inv_aux _ _ _ hL hSpos
  rw [hLW]
  generalize evenSeries sc ((k : ℝ) * (2 * Real.pi / L)) = s at h1 h2 hSpos ⊢
  have hinv : 0 ≤ s⁻¹ := inv_nonneg.2 hSpos.le
  have hκ1 : (1 : ℝ) ≤ (if k = 0 then 1 else 2) := by split_ifs <;> norm_num
  have hκ2 : (if k = 0 then (1 : ℝ) else 2) ≤ 2 := by split_ifs <;> norm_num
  refine ⟨?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ hL.le
    exact h1.trans (le_mul_of_one_le_left hinv hκ1)
  · apply div_le_div_of_nonneg_right _ hL.le
    have h3 : 2 * s⁻¹ ≤ 2 * ((η * c)⁻¹ * stretchQ p b ((k : ℝ) * (2 * Real.pi / L))) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h4 : (if k = 0 then (1 : ℝ) else 2) * s⁻¹ ≤ 2 * s⁻¹ :=
      mul_le_mul_of_nonneg_right hκ2 hinv
    linarith

/-- The half-line covariance measure is concentrated on `[0, ∞)`. -/
theorem halfLine_compl_Ici_null {S : ℝ → ℝ} {L : ℝ} (hL : 0 < L) :
    ∀ᵐ x ∂(halfLineCovarianceMeasure S L), x ∈ Set.Ici (0 : ℝ) := by
  rw [MeasureTheory.ae_iff]
  have hset : {a : ℝ | ¬ a ∈ Set.Ici (0 : ℝ)} = Set.Iio 0 := by
    ext a; simp
  rw [hset, halfLineCovarianceMeasure_eq_lattice, latticeMeasure_apply _ _ measurableSet_Iio]
  refine ENNReal.tsum_eq_zero.2 fun k => ?_
  have hk : ((k : ℝ) * (2 * Real.pi / L)) ∉ Set.Iio (0 : ℝ) := by
    simp only [Set.mem_Iio, not_lt]
    exact mul_nonneg (Nat.cast_nonneg k) (div_nonneg (by positivity) hL.le)
  simp [hk]

/-- The restricted moment equals the full lattice integral (`b_L` lives on `[0, ∞)`). -/
theorem covarianceMoment_eq_lintegral {S : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (d : ℕ) :
    covarianceMoment S L d = ∫⁻ x, ENNReal.ofReal (x ^ d) ∂(halfLineCovarianceMeasure S L) := by
  unfold covarianceMoment
  rw [Measure.restrict_eq_self_of_ae_mem (halfLine_compl_Ici_null hL)]

/-- (G6) Integrability and real integral bound of `(∑ xᵢ)^d` under the `r+1`-fold product of `μN`,
given `μN ≤ β`, `β ∗ β ≤ K β`, `K` finite and `β` concentrated on `[0, ∞)`.  The ENNReal bound is
converted to a real value only after the finiteness of `∫⁻ x^d dβ`. -/
theorem pi_integral_pow_le {β μN : Measure ℝ} [IsFiniteMeasure μN] [SFinite β] {K : ℝ≥0∞}
    (hμ : μN ≤ β) (hK : β ∗ β ≤ K • β) (hKt : K < ⊤) (hβ0 : ∀ᵐ x ∂β, 0 ≤ x) (r d : ℕ)
    (hm : ∫⁻ x, ENNReal.ofReal (x ^ d) ∂β < ⊤) :
    Integrable (fun x : Fin (r + 1) → ℝ => (∑ i, x i) ^ d)
        (Measure.pi fun _ : Fin (r + 1) => μN) ∧
      ∫ x, (∑ i, x i) ^ d ∂(Measure.pi fun _ : Fin (r + 1) => μN) ≤
        (K ^ r * ∫⁻ x, ENNReal.ofReal (x ^ d) ∂β).toReal := by
  have hT : (Measure.pi fun _ : Fin (r + 1) => μN).map (fun x : Fin (r + 1) → ℝ => ∑ i, x i) ≤
      K ^ r • β := pi_map_sum_bound hμ hK r
  have hsum : Measurable (fun x : Fin (r + 1) → ℝ => ∑ i, x i) := by fun_prop
  have hpow : Measurable (fun y : ℝ => y ^ d) := measurable_id.pow_const d
  set T := (Measure.pi fun _ : Fin (r + 1) => μN).map (fun x : Fin (r + 1) → ℝ => ∑ i, x i)
    with hTdef
  have hβI : β (Set.Iio 0) = 0 := by
    have h := MeasureTheory.ae_iff.1 hβ0
    have hset : {x : ℝ | ¬ (0 ≤ x)} = Set.Iio 0 := by ext x; simp
    rwa [hset] at h
  have hT0 : ∀ᵐ y ∂T, 0 ≤ y := by
    refine MeasureTheory.ae_iff.2 ?_
    have hset : {y : ℝ | ¬ (0 ≤ y)} = Set.Iio 0 := by ext y; simp
    rw [hset]
    have h := Measure.le_iff.1 hT (Set.Iio 0) measurableSet_Iio
    rw [Measure.smul_apply, hβI, smul_zero] at h
    exact le_antisymm h zero_le
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[T] fun y => y ^ d := by
    filter_upwards [hT0] with y hy using pow_nonneg hy d
  have hle : ∫⁻ y, ENNReal.ofReal (y ^ d) ∂T ≤
      K ^ r * ∫⁻ x, ENNReal.ofReal (x ^ d) ∂β :=
    calc ∫⁻ y, ENNReal.ofReal (y ^ d) ∂T
        ≤ ∫⁻ y, ENNReal.ofReal (y ^ d) ∂(K ^ r • β) := lintegral_mono' hT le_rfl
      _ = K ^ r * ∫⁻ x, ENNReal.ofReal (x ^ d) ∂β := lintegral_smul_measure _ _
  have hlt : ∫⁻ y, ENNReal.ofReal (y ^ d) ∂T < ⊤ :=
    lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.pow_lt_top hKt) hm)
  have hIntT : Integrable (fun y : ℝ => y ^ d) T :=
    ⟨hpow.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 hlt⟩
  have hcomp : Integrable (fun x : Fin (r + 1) → ℝ => (∑ i, x i) ^ d)
      (Measure.pi fun _ : Fin (r + 1) => μN) :=
    (integrable_map_measure hpow.aestronglyMeasurable hsum.aemeasurable).1 hIntT
  refine ⟨hcomp, ?_⟩
  have hint : ∫ x, (∑ i, x i) ^ d ∂(Measure.pi fun _ : Fin (r + 1) => μN) =
      ∫ y, y ^ d ∂T := by
    rw [hTdef, integral_map hsum.aemeasurable hpow.aestronglyMeasurable]
  rw [hint, integral_eq_lintegral_of_nonneg_ae hnn hpow.aestronglyMeasurable]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top hKt.ne) hm.ne) hle

end NlsGge.Signed.Periodic

end
