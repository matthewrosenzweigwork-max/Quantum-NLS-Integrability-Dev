import Mathlib

/-! CP7 HI-14 (static): the tail estimate.  The cutoff derivatives `∂^k[χ(x/L)]`, `k ≥ 1`, are supported in `L ≤ |x| ≤ 2L`
and of size `O(L^{-k})`, while `a_S(x)² = e^{-⟨x/S⟩} ≤ e^{-L/S}` there; hence
`∫ |a_S ∂^k[χ(·/L)] h|² ≤ C M² L⁻¹ e^{-L/S}` for `h` bounded by `M` on `[-2L,2L]` (source: `‖F_out‖²_{H^j} ≲ W_L² L⁻¹ e^{-H}`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI14Probe

/-- `a_S(x) = e^{−⟨x/S⟩/2}`, `⟨y⟩ = (1+y²)^{1/2}` (verbatim probe definition) -/
def weightA (S x : ℝ) : ℝ := Real.exp (-(Real.sqrt (1 + (x / S) ^ 2)) / 2)

end NlsGge.InfiniteVolume.Hierarchy.CP7HI14Probe

namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

theorem weightA_sq_le (S L x : ℝ) (hS : 0 < S) (hx : L ≤ |x|) :
    weightA S x ^ 2 ≤ Real.exp (-(L / S)) := by
  unfold weightA
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have h1 : |x / S| ≤ Real.sqrt (1 + (x / S) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 : L / S ≤ |x / S| := by
    rw [abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right hx hS.le
  push_cast
  linarith

theorem cutoff_deriv_zero_of_inner (χ : ℝ → ℝ) (h1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, χ x = 1) (k : ℕ) (hk : 1 ≤ k)
    (L : ℝ) (hL : 0 < L) (x : ℝ) (hx : |x| < L) :
    iteratedDeriv k (fun y => χ (y / L)) x = 0 := by
  have hev : (fun y => χ (y / L)) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    have : {y : ℝ | |y| < L} ∈ nhds x := (isOpen_lt continuous_abs continuous_const).mem_nhds hx
    filter_upwards [this] with y hy
    apply h1
    simp only [Set.mem_Icc]
    have : |y / L| ≤ 1 := by rw [abs_div, abs_of_pos hL, div_le_one hL]; exact le_of_lt hy
    exact abs_le.mp this
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
  simp; omega

theorem cutoff_deriv_zero_of_outer (χ : ℝ → ℝ) (hs : tsupport χ ⊆ Set.Icc (-2 : ℝ) 2) (k : ℕ)
    (L : ℝ) (hL : 0 < L) (x : ℝ) (hx : 2 * L < |x|) :
    iteratedDeriv k (fun y => χ (y / L)) x = 0 := by
  have hev : (fun y => χ (y / L)) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    have : {y : ℝ | 2 * L < |y|} ∈ nhds x := (isOpen_lt continuous_const continuous_abs).mem_nhds hx
    filter_upwards [this] with y hy
    have : y / L ∉ tsupport χ := by
      intro h
      have := abs_le.mpr (Set.mem_Icc.mp (hs h))
      have h2 : |y / L| ≤ 2 := this
      rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at h2
      linarith
    exact image_eq_zero_of_notMem_tsupport this
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
  split_ifs <;> simp

theorem cutoff_deriv_bound (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Set.Icc (-2 : ℝ) 2) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ x, ‖iteratedDeriv k (fun y => χ (y / L)) x‖ ≤ C * (L⁻¹) ^ k := by
  have hcs : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    ((subset_tsupport χ).trans hs)
  have hcsk : HasCompactSupport (iteratedDeriv k χ) := by
    induction k with
    | zero => simpa using hcs
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hsm : ContDiff ℝ ∞ (iteratedDeriv k χ) := by
    have : ∀ n : ℕ, ContDiff ℝ ∞ (iteratedDeriv n χ) := fun n => by
      induction n with
      | zero => simpa using hχ
      | succ n ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
    exact this k
  obtain ⟨C, hC⟩ := hsm.continuous.bounded_above_of_compact_support hcsk
  refine ⟨max C 0, le_max_right _ _, fun L hL x => ?_⟩
  have hcomp : (fun y => χ (y / L)) = fun y => χ (L⁻¹ * y) := by funext y; rw [div_eq_inv_mul]
  rw [hcomp, iteratedDeriv_comp_const_mul (hχ.of_le (by exact_mod_cast le_top))]
  rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (by positivity)

/-- **Tail estimate.**  For `k ≥ 1` there is `C` (depending only on `χ`, `k`) with
`∫ ‖a_S ∂^k[χ(·/L)] h‖² ≤ C M² L⁻¹ e^{-L/S}` whenever `‖h‖ ≤ M` on `[-2L, 2L]`, `L, S ≥ 1`. -/
theorem tail_integral_bound (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (h1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, χ x = 1)
    (hs : tsupport χ ⊆ Set.Icc (-2 : ℝ) 2) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L S M : ℝ, 1 ≤ L → 1 ≤ S → 0 ≤ M → ∀ h : ℝ → ℂ,
      (∀ x ∈ Set.Icc (-(2 * L)) (2 * L), ‖h x‖ ≤ M) →
      ∫ x, ‖(weightA S x : ℂ) * ((iteratedDeriv k (fun y => χ (y / L)) x : ℝ) : ℂ) * h x‖ ^ 2 ≤
        C * M ^ 2 * L⁻¹ * Real.exp (-(L / S)) := by
  obtain ⟨Ck, hCk0, hCk⟩ := cutoff_deriv_bound χ hχ hs k
  refine ⟨2 * Ck ^ 2, by positivity, fun L S M hL hS hM h hh => ?_⟩
  have hL0 : 0 < L := by linarith
  have hS0 : 0 < S := by linarith
  set U : Set ℝ := Set.Icc (-(2 * L)) (-L) ∪ Set.Icc L (2 * L) with hU
  have hUm : MeasurableSet U := measurableSet_Icc.union measurableSet_Icc
  have hUvol : volume U ≤ ENNReal.ofReal (2 * L) := by
    refine (measure_union_le _ _).trans ?_
    simp only [Real.volume_Icc]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  set B : ℝ := Real.exp (-(L / S)) * (Ck * (L⁻¹) ^ k) ^ 2 * M ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hpt : ∀ x, ‖(weightA S x : ℂ) * ((iteratedDeriv k (fun y => χ (y / L)) x : ℝ) : ℂ) * h x‖ ^ 2 ≤
      U.indicator (fun _ => B) x := by
    intro x
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU]
      have hxabs : L ≤ |x| ∧ |x| ≤ 2 * L := by
        rcases hxU with hx | hx
        · rw [abs_of_nonpos (by linarith [hx.2])]
          exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
        · rw [abs_of_nonneg (by linarith [hx.1])]
          exact ⟨hx.1, hx.2⟩
      have hxI : x ∈ Set.Icc (-(2 * L)) (2 * L) := ⟨by linarith [(abs_le.mp hxabs.2).1], (abs_le.mp hxabs.2).2⟩
      have ha := weightA_sq_le S L x hS0 hxabs.1
      have hc := hCk L hL0 x
      have hh' := hh x hxI
      have hnorm : ‖(weightA S x : ℂ) * ((iteratedDeriv k (fun y => χ (y / L)) x : ℝ) : ℂ) * h x‖ =
          |weightA S x| * ‖iteratedDeriv k (fun y => χ (y / L)) x‖ * ‖h x‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [hnorm, mul_pow, mul_pow]
      have hwa : |weightA S x| ^ 2 = weightA S x ^ 2 := sq_abs _
      rw [hwa]
      have e1 : ‖iteratedDeriv k (fun y => χ (y / L)) x‖ ^ 2 ≤ (Ck * (L⁻¹) ^ k) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hc 2
      have e2 : ‖h x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh' 2
      rw [hB]
      exact mul_le_mul (mul_le_mul ha e1 (by positivity) (Real.exp_pos _).le) e2
        (by positivity) (by positivity)
    · rw [Set.indicator_of_notMem hxU]
      have hc0 : iteratedDeriv k (fun y => χ (y / L)) x = 0 := by
        by_contra hne
        have hin : ¬ |x| < L := fun hlt => hne (cutoff_deriv_zero_of_inner χ h1 k hk L hL0 x hlt)
        have hout : ¬ 2 * L < |x| := fun hlt => hne (cutoff_deriv_zero_of_outer χ hs k L hL0 x hlt)
        push_neg at hin hout
        apply hxU
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx] at hin hout; exact Or.inr ⟨hin, hout⟩
        · rw [abs_of_nonpos hx] at hin hout; exact Or.inl ⟨by linarith, by linarith⟩
      simp [hc0]
  have hint : Integrable (U.indicator (fun _ => B)) := by
    refine (integrable_indicator_iff hUm).mpr ?_
    refine integrableOn_const ?_ 
    exact (hUvol.trans_lt ENNReal.ofReal_lt_top).ne
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity) hint
    (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_indicator hUm, setIntegral_const, smul_eq_mul]
  have hvol : (volume U).toReal ≤ 2 * L := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUvol
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hLk : (L⁻¹) ^ k ≤ L⁻¹ := by
    have : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
    calc (L⁻¹) ^ k ≤ (L⁻¹) ^ 1 := pow_le_pow_of_le_one (inv_pos.mpr hL0).le this hk
      _ = L⁻¹ := pow_one _
  calc (volume U).toReal * B ≤ (2 * L) * B := mul_le_mul_of_nonneg_right hvol hB0
    _ ≤ (2 * L) * (Real.exp (-(L / S)) * (Ck * L⁻¹) ^ 2 * M ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hB]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hLk hCk0) 2
    _ = 2 * Ck ^ 2 * M ^ 2 * L⁻¹ * Real.exp (-(L / S)) := by
        field_simp

#print axioms tail_integral_bound

end NlsGge.InfiniteVolume.Hierarchy
