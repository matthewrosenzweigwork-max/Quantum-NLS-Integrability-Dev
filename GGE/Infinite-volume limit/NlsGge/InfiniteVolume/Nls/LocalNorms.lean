import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import NlsGge.InfiniteVolume.Nls.PathSpaces

/-! # Positive-energy comparison tools for NS-11

The coefficient ratios are bounded using their successive-ratio limit.
Comparison is in the genuine extended energy series, including infinite values;
local space-time integrability and averaged upper bounds transfer as well.
-/

open MeasureTheory
open scoped ContDiff ComplexConjugate
open scoped ENNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

theorem weight_pos (p a b : ℝ) (hb : 0 < b) (j : ℕ) : 0 < weight p a b j := by
  apply ENNReal.ofReal_pos.mpr
  exact div_pos (pow_pos hb _) (mul_pos
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos j) _)
    (Real.rpow_pos_of_pos (by positivity) _))

theorem weight_ne_top (p a b : ℝ) (j : ℕ) : weight p a b j ≠ ⊤ := ENNReal.ofReal_ne_top

/-- A coefficient bound controls the same nonnegative density series, with
no convergence or finite-energy assumption. This is a generic comparison
lemma, not the factorial-four coefficient estimate. -/
theorem energy_le_mul_of_weight_le (p a b p' a' b' : ℝ) (C : ℝ≥0∞)
    (hweight : ∀ j : ℕ, weight p a b j ≤ C * weight p' a' b' j)
    (u : SmoothLocal) (x : ℝ) : energy p a b u x ≤ C * energy p' a' b' u x := by
  unfold energy
  calc
    _ ≤ ∑' j : ℕ, C * (weight p' a' b' j *
        ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) := by
      apply ENNReal.tsum_le_tsum
      intro j
      exact (mul_le_mul_left (hweight j) _).trans_eq (mul_assoc _ _ _)
    _ = _ := ENNReal.tsum_mul_left

end NlsGge.InfiniteVolume.PositiveEnergy

open Filter
open scoped Topology

namespace NlsGge.InfiniteVolume.Nls

/-- The exact successive-ratio expression in the NS-11 source tends to zero.
The identity relating it to the factorial coefficient sequence, and the
resulting global coefficient bound, remain separate steps. -/
theorem factorialFour_coefficient_ratio_tendsto_zero (p a b : ℝ) (hp4 : p < 4) :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) ^ (p - 4) * b ^ (-2 : ℤ) *
      (((j : ℝ) + 2) / ((j : ℝ) + 1)) ^ (a - 5 / 2)) atTop (𝓝 0) := by
  have hn : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun j : ℕ => ((j : ℝ) + 1) ^ (p - 4)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub] using
      (tendsto_rpow_neg_atTop (by linarith only [hp4] : 0 < 4 - p)).comp hn
  have hfrac : Tendsto (fun j : ℕ => ((j : ℝ) + 2) / ((j : ℝ) + 1)) atTop (𝓝 1) := by
    have hi := hn.inv_tendsto_atTop
    have hs := (tendsto_const_nhds (x := (1 : ℝ))).add hi
    convert hs using 1
    · funext j
      change ((j : ℝ) + 2) / ((j : ℝ) + 1) = 1 + ((j : ℝ) + 1)⁻¹
      have hne : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · norm_num
  have hfinal := (hpow.mul_const (b ^ (-2 : ℤ))).mul
    (hfrac.rpow_const (p := a - 5 / 2) (Or.inl (by norm_num)))
  simpa only [zero_mul, mul_zero] using hfinal

end NlsGge.InfiniteVolume.Nls

namespace NlsGge.InfiniteVolume.Nls
noncomputable def coefficientRatio (p a b : ℝ) (j : ℕ) : ℝ :=
  (j.factorial : ℝ) ^ (p - 4) * (b ^ (2 * j))⁻¹ * ((j : ℝ) + 1) ^ (a - 5 / 2)

lemma coefficientRatio_pos (p a b : ℝ) (hb : 0 < b) (j : ℕ) :
    0 < coefficientRatio p a b j := by
  unfold coefficientRatio
  exact mul_pos (mul_pos
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos j) _)
    (inv_pos.mpr (pow_pos hb _))) (Real.rpow_pos_of_pos (by positivity) _)

lemma coefficientRatio_succ (p a b : ℝ) (hb : 0 < b) (j : ℕ) :
    coefficientRatio p a b (j+1) =
      (((j : ℝ) + 1) ^ (p - 4) * b ^ (-2 : ℤ) *
        (((j : ℝ) + 2) / ((j : ℝ) + 1)) ^ (a - 5 / 2)) * coefficientRatio p a b j := by
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have hf : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  unfold coefficientRatio
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.mul_rpow hj.le hf.le]
  have hidx : 2 * (j + 1) = 2 * j + 2 := by omega
  rw [hidx, pow_add]
  rw [Real.div_rpow (by positivity : 0 ≤ (j : ℝ) + 2) hj.le]
  simp only [zpow_neg, zpow_ofNat]
  have hn := (Real.rpow_pos_of_pos hj (a - 5 / 2)).ne'
  field_simp [hb.ne', hn]
  ring

lemma coefficientRatio_bounded (p a b : ℝ) (hp4 : p < 4) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, coefficientRatio p a b j ≤ C := by
  have hsum : Summable (coefficientRatio p a b) := by
    apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
    filter_upwards [(factorialFour_coefficient_ratio_tendsto_zero p a b hp4).eventually_le_const
      (by norm_num : (0 : ℝ) < 1/2)] with j hj
    rw [Real.norm_of_nonneg (coefficientRatio_pos p a b hb (j+1)).le,
      Real.norm_of_nonneg (coefficientRatio_pos p a b hb j).le,
      coefficientRatio_succ p a b hb j]
    exact mul_le_mul_of_nonneg_right hj (coefficientRatio_pos p a b hb j).le
  obtain ⟨B, hB⟩ := hsum.tendsto_atTop_zero.bddAbove_range
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun j => ?_⟩
  exact (hB (Set.mem_range_self j)).trans (le_max_right _ _)

lemma coefficientRatio_mul_weight (p a b : ℝ) (hb : 0 < b) (j : ℕ) :
    ENNReal.ofReal (coefficientRatio p a b j) * PositiveEnergy.weight p a b j =
      PositiveEnergy.weight 4 (5/2) 1 j := by
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have hf : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  unfold PositiveEnergy.weight
  rw [← ENNReal.ofReal_mul (coefficientRatio_pos p a b hb j).le]
  congr 1
  unfold coefficientRatio
  rw [Real.rpow_sub hf, Real.rpow_sub hj]
  norm_num only [one_pow, Real.rpow_natCast]
  field_simp
end NlsGge.InfiniteVolume.Nls

namespace NlsGge.InfiniteVolume.Nls
lemma contDiff_spatial_deriv {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => deriv (fun x => F (z.1,x)) z.2) := by
  have heq (z : ℝ × ℝ) : deriv (fun x => F (z.1,x)) z.2 =
      fderiv ℝ F z (0,1) := by
    exact ((hF.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
  simp_rw [heq]
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

lemma contDiff_gradedComponent_path (u : SmoothNlsPath) (j m : ℕ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ =>
      NlsGge.Hierarchy.Positive.gradedComponent j m (evaluate z.1 u).toFun z.2) := by
  induction j generalizing m with
  | zero =>
    by_cases hm : m = 1
    · subst m
      have hc : ContDiff ℝ ∞ (fun z : ℝ × ℝ => conj (u.toFun z)) :=
        ((starL ℝ : ℂ ≃L⋆[ℝ] ℂ).toContinuousLinearMap).contDiff.comp u.contDiff
      convert hc using 1
      funext z
      rw [NlsGge.Hierarchy.Positive.gradedComponent_zero_one]
      rfl
    · simpa only [NlsGge.Hierarchy.Positive.gradedComponent_zero_of_ne _ _ hm] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ)))
  | succ j ih =>
    by_cases hm : m = 0
    · subst m
      simpa only [NlsGge.Hierarchy.Positive.gradedComponent_grade_zero] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ)))
    · simp_rw [NlsGge.Hierarchy.Positive.gradedComponent_succ j m (by omega)]
      exact ((contDiff_const.mul (contDiff_spatial_deriv (ih m))).add
        ((contDiff_const.mul (((starL ℝ : ℂ ≃L⋆[ℝ] ℂ).toContinuousLinearMap).contDiff.comp u.contDiff)).mul (ih (m-1)))).sub
        ((contDiff_const.mul u.contDiff).mul (ih (m+1)))

lemma measurable_energy_path (p a b : ℝ) (u : SmoothNlsPath) :
    Measurable (fun z : ℝ × ℝ => PositiveEnergy.energy p a b (evaluate z.1 u) z.2) := by
  unfold PositiveEnergy.energy
  apply Measurable.tsum
  intro j
  apply Measurable.const_mul
  apply Measurable.ennreal_ofReal
  unfold NlsGge.Hierarchy.Positive.density
  apply Finset.measurable_sum
  intro m hm
  exact ((contDiff_gradedComponent_path u j m).continuous.norm.pow 2).measurable
end NlsGge.InfiniteVolume.Nls

namespace CP7.NS11
-- Packet-local expansions, NOT production substitutes for DEF-NS-AVERAGED-CLASS.
def LocalEnergyIntegrable (D : ℝ × ℝ → ℝ≥0∞) : Prop :=
  AEMeasurable D volume ∧ ∀ R : ℝ, 0 < R →
    (∫⁻ z in Set.Icc (-R, -R) (R, R), D z) < ⊤
noncomputable def AveragedUpperBound (D : ℝ × ℝ → ℝ≥0∞) (g : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ g t) ∧ LocallyIntegrable g volume ∧
    ∀ τ₀ τ₁ : ℝ, τ₀ < τ₁ →
      Filter.limsup (fun R : ℝ => (ENNReal.ofReal (2 * R))⁻¹ *
        ∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc (-R) R, D (t, x)) atTop ≤
        ENNReal.ofReal (∫ t in Set.Icc τ₀ τ₁, g t)
end CP7.NS11
namespace NlsGge.InfiniteVolume.Nls
lemma localEnergyIntegrable_of_le {D E : ℝ × ℝ → ℝ≥0∞} {C : ℝ}
    (hE : AEMeasurable E volume) (h : ∀ z, E z ≤ ENNReal.ofReal C * D z)
    (hD : CP7.NS11.LocalEnergyIntegrable D) : CP7.NS11.LocalEnergyIntegrable E := by
  refine ⟨hE, fun R hR => ?_⟩
  calc
    _ ≤ ∫⁻ z in Set.Icc (-R,-R) (R,R), ENNReal.ofReal C * D z :=
      lintegral_mono h
    _ = ENNReal.ofReal C * ∫⁻ z in Set.Icc (-R,-R) (R,R), D z :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hD.2 R hR)

lemma averagedUpperBound_of_le {D E : ℝ × ℝ → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, E z ≤ ENNReal.ofReal C * D z)
    {g : ℝ → ℝ} (hD : CP7.NS11.AveragedUpperBound D g) :
    CP7.NS11.AveragedUpperBound E (fun t => C * g t) := by
  refine ⟨fun t => mul_nonneg hC (hD.1 t), hD.2.1.smul C, fun t₀ t₁ ht => ?_⟩
  have hbound (R : ℝ) :
      (ENNReal.ofReal (2*R))⁻¹ * ∫⁻ t in Set.Icc t₀ t₁, ∫⁻ x in Set.Icc (-R) R, E (t,x) ≤
      ENNReal.ofReal C * ((ENNReal.ofReal (2*R))⁻¹ *
        ∫⁻ t in Set.Icc t₀ t₁, ∫⁻ x in Set.Icc (-R) R, D (t,x)) := by
    calc
      _ ≤ (ENNReal.ofReal (2*R))⁻¹ * ∫⁻ t in Set.Icc t₀ t₁, ∫⁻ x in Set.Icc (-R) R,
          ENNReal.ofReal C * D (t,x) := by
        gcongr
        exact h (t,x)
      _ = _ := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_left_comm _ _ _
  calc
    _ ≤ limsup (fun R : ℝ => ENNReal.ofReal C * ((ENNReal.ofReal (2*R))⁻¹ *
        ∫⁻ t in Set.Icc t₀ t₁, ∫⁻ x in Set.Icc (-R) R, D (t,x))) atTop :=
      limsup_le_limsup (Filter.Eventually.of_forall hbound)
    _ = ENNReal.ofReal C * limsup (fun R : ℝ => (ENNReal.ofReal (2*R))⁻¹ *
        ∫⁻ t in Set.Icc t₀ t₁, ∫⁻ x in Set.Icc (-R) R, D (t,x)) atTop :=
      ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (∫ t in Set.Icc t₀ t₁, g t) :=
      mul_le_mul_right (hD.2.2 t₀ t₁ ht) _
    _ = _ := by rw [← ENNReal.ofReal_mul hC, integral_const_mul]
end NlsGge.InfiniteVolume.Nls

namespace NlsGge.InfiniteVolume.Nls

/-- NS-11: one factorial-four comparison constant works pointwise and for
both the local space-time and averaged-energy bounds. The packet-local
predicates retain the independently approved expansions verbatim. -/
theorem factorialFour_energy_le_lower_exponent_energy
    (p a b : ℝ) (hp : 2 < p) (hp4 : p < 4) (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (v : SmoothLocal) (x : ℝ),
        PositiveEnergy.energy 4 (5 / 2) 1 v x ≤
          ENNReal.ofReal C * PositiveEnergy.energy p a b v x) ∧
      (∀ u : SmoothNlsPath,
        let D := fun z : ℝ × ℝ => PositiveEnergy.energy p a b (evaluate z.1 u) z.2
        let D₄ := fun z : ℝ × ℝ => PositiveEnergy.energy 4 (5 / 2) 1 (evaluate z.1 u) z.2
        (CP7.NS11.LocalEnergyIntegrable D → CP7.NS11.LocalEnergyIntegrable D₄) ∧
        (∀ g : ℝ → ℝ, CP7.NS11.AveragedUpperBound D g →
          CP7.NS11.AveragedUpperBound D₄ (fun t => C * g t))) := by
  obtain ⟨C, hC, hbound⟩ := coefficientRatio_bounded p a b hp4 hb
  have hw (j : ℕ) : PositiveEnergy.weight 4 (5/2) 1 j ≤
      ENNReal.ofReal C * PositiveEnergy.weight p a b j := by
    rw [← coefficientRatio_mul_weight p a b hb j]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbound j)) _
  have he (v : SmoothLocal) (x : ℝ) :=
    PositiveEnergy.energy_le_mul_of_weight_le 4 (5/2) 1 p a b (ENNReal.ofReal C) hw v x
  refine ⟨C, hC, he, fun u => ⟨?_, ?_⟩⟩
  · exact localEnergyIntegrable_of_le (measurable_energy_path 4 (5/2) 1 u).aemeasurable
      (fun z => he (evaluate z.1 u) z.2)
  · intro g hg
    exact averagedUpperBound_of_le hC.le (fun z => he (evaluate z.1 u) z.2) hg

end NlsGge.InfiniteVolume.Nls
