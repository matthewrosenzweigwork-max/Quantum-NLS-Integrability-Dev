import NlsGge.InfiniteVolume.Hierarchy.LocalizationBridge
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTail

/-! CP7 HI-14 (static): derivatives of the truncated background `ϑ(x/L) g(x)`.  `tsupport ϑ ⊆ [−4,4]`, so the cutoff derivatives
`∂^i[ϑ(·/L)]` are `O(L^{-i})` and vanish for `|x| > 4L`; by Leibniz, `‖∂^m(ϑ_L g)‖ ≤ C_m B` when `‖∂^i g‖ ≤ B` on `|x| ≤ 4L`,
`i ≤ m`.  Hence the jets of the truncated background are bounded by `C B` uniformly in `x ∈ ℝ`. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

theorem iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun y => ((f y : ℝ) : ℂ)) = fun y => ((iteratedDeriv n f y : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext y
    have hd := ((hf.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top _)) y).hasDerivAt
    exact hd.ofReal_comp.deriv

theorem cut4_real_bound (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (hs : tsupport ϑ ⊆ Set.Icc (-4 : ℝ) 4) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ x : ℝ,
      ‖iteratedDeriv k (fun y => ϑ (y / L)) x‖ ≤ C * (L⁻¹) ^ k ∧
      (4 * L < |x| → iteratedDeriv k (fun y => ϑ (y / L)) x = 0) := by
  have hcs : HasCompactSupport ϑ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-4 : ℝ)) (b := 4)) ((subset_tsupport ϑ).trans hs)
  have hcsk : HasCompactSupport (iteratedDeriv k ϑ) := by
    induction k with
    | zero => simpa using hcs
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hsm : ContDiff ℝ ∞ (iteratedDeriv k ϑ) := by
    have : ∀ n : ℕ, ContDiff ℝ ∞ (iteratedDeriv n ϑ) := fun n => by
      induction n with
      | zero => simpa using hϑ
      | succ n ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
    exact this k
  obtain ⟨C, hC⟩ := hsm.continuous.bounded_above_of_compact_support hcsk
  refine ⟨max C 0, le_max_right _ _, fun L hL x => ⟨?_, fun hx => ?_⟩⟩
  · have hcomp : (fun y => ϑ (y / L)) = fun y => ϑ (L⁻¹ * y) := by funext y; rw [div_eq_inv_mul]
    rw [hcomp, iteratedDeriv_comp_const_mul (hϑ.of_le (by exact_mod_cast le_top))]
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (by positivity)
  · have hev : (fun y => ϑ (y / L)) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      have : {y : ℝ | 4 * L < |y|} ∈ nhds x := (isOpen_lt continuous_const continuous_abs).mem_nhds hx
      filter_upwards [this] with y hy
      have : y / L ∉ tsupport ϑ := by
        intro h
        have h2 : |y / L| ≤ 4 := abs_le.mpr (Set.mem_Icc.mp (hs h))
        rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at h2
        linarith
      exact image_eq_zero_of_notMem_tsupport this
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs <;> simp

/-- **Truncation estimate**: `‖∂^m (ϑ(·/L) g)(x)‖ ≤ C_m B` if `‖∂^i g‖ ≤ B` on `|x| ≤ 4L`, `i ≤ m`. -/
theorem trunc_deriv_bound (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (hs : tsupport ϑ ⊆ Set.Icc (-4 : ℝ) 4) (m : ℕ) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ L : ℝ, 1 ≤ L → ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → ∀ B : ℝ, 0 ≤ B →
      (∀ i, i ≤ m → ∀ x, |x| ≤ 4 * L → ‖iteratedDeriv i g x‖ ≤ B) →
      ∀ x, ‖iteratedDeriv m (fun y => ((ϑ (y / L) : ℝ) : ℂ) * g y) x‖ ≤ Ct * B := by
  classical
  have hex : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ x : ℝ,
      ‖iteratedDeriv i (fun y => ϑ (y / L)) x‖ ≤ C * (L⁻¹) ^ i ∧
      (4 * L < |x| → iteratedDeriv i (fun y => ϑ (y / L)) x = 0) := fun i => cut4_real_bound ϑ hϑ hs i
  choose C hC hCb using hex
  have hCt : 0 ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hC i)
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C i, hCt, fun L hL g hg B hB hbd x => ?_⟩
  have hL0 : 0 < L := by linarith
  have hθ : ContDiff ℝ ∞ (fun y => ϑ (y / L)) := hϑ.comp (contDiff_id.div_const L)
  have hθc : ContDiff ℝ ∞ (fun y => ((ϑ (y / L) : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hθ
  have hmul := iteratedDeriv_mul (n := m) (x := x) (f := fun y => ((ϑ (y / L) : ℝ) : ℂ)) (g := g)
    (hθc.contDiffAt.of_le (by exact_mod_cast le_top)) (hg.contDiffAt.of_le (by exact_mod_cast le_top))
  have hmul' : iteratedDeriv m (fun y => ((ϑ (y / L) : ℝ) : ℂ) * g y) x =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * iteratedDeriv i (fun y => ((ϑ (y / L) : ℝ) : ℂ)) x *
        iteratedDeriv (m - i) g x := hmul
  rw [hmul']
  by_cases hx : |x| ≤ 4 * L
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul, norm_mul]
    have h1 : ‖(m.choose i : ℂ)‖ = (m.choose i : ℝ) := by simp
    have h2 : ‖iteratedDeriv i (fun y => ((ϑ (y / L) : ℝ) : ℂ)) x‖ ≤ C i := by
      rw [iteratedDeriv_ofReal hθ i]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have := (hCb i L hL0 x).1
      rw [Real.norm_eq_abs] at this
      refine this.trans ?_
      have hLi : (L⁻¹) ^ i ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hL0.le) (inv_le_one_of_one_le₀ hL)
      nlinarith [hC i]
    have h3 := hbd (m - i) (Nat.sub_le _ _) x hx
    rw [h1]
    calc (m.choose i : ℝ) * ‖iteratedDeriv i (fun y => ((ϑ (y / L) : ℝ) : ℂ)) x‖ * ‖iteratedDeriv (m - i) g x‖
        ≤ (m.choose i : ℝ) * C i * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 (norm_nonneg _) (by
            have := hC i; positivity)
      _ = _ := by ring
  · push_neg at hx
    have : ∀ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * iteratedDeriv i (fun y => ((ϑ (y / L) : ℝ) : ℂ)) x *
        iteratedDeriv (m - i) g x = 0 := by
      intro i _
      have h0 := (hCb i L hL0 x).2 hx
      rw [iteratedDeriv_ofReal hθ i]
      simp only [h0]
      simp
    rw [Finset.sum_eq_zero this, norm_zero]
    exact mul_nonneg hCt hB

#print axioms trunc_deriv_bound

end NlsGge.InfiniteVolume.Hierarchy
