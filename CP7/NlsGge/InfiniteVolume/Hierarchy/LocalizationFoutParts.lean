import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutAbs

/-! CP7 HI-14 (static, r70): constants for the `F_out` estimate: derivative bounds for `χ_L^{(s)}` and for `ϑ_L w`. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

theorem iteratedDeriv_iter_add_cplx (u : ℝ → ℂ) (m n : ℕ) :
    iteratedDeriv m (iteratedDeriv n u) = iteratedDeriv (n + m) u := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', ← iteratedDeriv_succ, ih (n + 1)]
    congr 1; ring

theorem hX_of_cutoff (j : ℕ) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Set.Icc (-2 : ℝ) 2) :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ L : ℝ, 1 ≤ L → ∀ s, 1 ≤ s → s ≤ 2 * j →
      DBu j (Cχ * L⁻¹) (fun x => ((iteratedDeriv s (fun y => χ (y / L)) x : ℝ) : ℂ)) := by
  choose C hC0 hC using fun k => cutoff_deriv_bound χ hχ hs k
  refine ⟨∑ k ∈ Finset.range (3 * j + 1), C k, Finset.sum_nonneg fun k _ => hC0 k, ?_⟩
  intro L hL s hs1 hs2 i hi x
  have hL0 : 0 < L := by linarith
  have hχL : ContDiff ℝ ∞ (fun y => χ (y / L)) := hχ.comp (contDiff_id.div_const L)
  rw [iteratedDeriv_ofReal (iteratedDeriv_smooth_real hχL s) i, iteratedDeriv_iter_add_real, Complex.norm_real,
    Real.norm_eq_abs]
  have h1 := hC (s + i) L hL0 x
  rw [Real.norm_eq_abs] at h1
  have hLi : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have h2 : (L⁻¹) ^ (s + i) ≤ L⁻¹ := pow_le_of_le_one (by positivity) hLi (by omega)
  have h3 : C (s + i) ≤ ∑ k ∈ Finset.range (3 * j + 1), C k :=
    Finset.single_le_sum (f := C) (fun k _ => hC0 k) (Finset.mem_range.mpr (by omega))
  calc _ ≤ C (s + i) * (L⁻¹) ^ (s + i) := h1
    _ ≤ C (s + i) * L⁻¹ := mul_le_mul_of_nonneg_left h2 (hC0 _)
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

theorem hY_of_trunc (j : ℕ) (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (hs : tsupport ϑ ⊆ Set.Icc (-4 : ℝ) 4) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ L : ℝ, 1 ≤ L → ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → ∀ B : ℝ, 0 ≤ B →
      (∀ i, i ≤ 3 * j - 1 → ∀ x, |x| ≤ 4 * L → ‖iteratedDeriv i g x‖ ≤ B) →
      ∀ r, r < 2 * j → DBu j (Ct * B) (iteratedDeriv r (truncL ϑ L g)) := by
  choose C hC0 hC using fun m => trunc_deriv_bound ϑ hϑ hs m
  refine ⟨∑ k ∈ Finset.range (3 * j + 1), C k, Finset.sum_nonneg fun k _ => hC0 k, ?_⟩
  intro L hL g hg B hB hbd r hr i hi x
  rw [iteratedDeriv_iter_add_cplx]
  have h1 := hC (r + i) L hL g hg B hB (fun i' hi' y hy => hbd i' (by omega) y hy) x
  have h3 : C (r + i) ≤ ∑ k ∈ Finset.range (3 * j + 1), C k :=
    Finset.single_le_sum (f := C) (fun k _ => hC0 k) (Finset.mem_range.mpr (by omega))
  exact h1.trans (mul_le_mul_of_nonneg_right h3 hB)

#print axioms hX_of_cutoff
#print axioms hY_of_trunc

end NlsGge.InfiniteVolume.Hierarchy
end
