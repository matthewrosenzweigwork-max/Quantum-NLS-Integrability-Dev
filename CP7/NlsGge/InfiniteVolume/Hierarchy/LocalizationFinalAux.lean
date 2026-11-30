import NlsGge.InfiniteVolume.Hierarchy.LocalizationCoefBounds
import NlsGge.InfiniteVolume.Hierarchy.LocalizationGeneric

/-!
# HI-14: auxiliary facts for the final assembly (hard-chain, round 68)

* `SP`: nonnegative subpolynomial functions `ℕ → ℝ` (`f L ≤ K_ε L^ε` for `L ≥ 1`), closed under constants, sums,
  products, powers; `exists_sup_subpoly`: a family of admissible values with uniform `C_ε L^ε` bounds has a pointwise
  supremum function `K ≥ 1` that is subpolynomial;
* `Fout_smooth_vanish`: `F_out` is smooth and vanishes for `|x| > 2L`; `lineSobolev_add_le`: `‖f+g‖² ≤ 2‖f‖² + 2‖g‖²`;
* `CbarDot_orig_smooth`: the time-derivative coefficients with the original data are smooth in `x`;
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set MvPolynomial
open scoped ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy

open LocalizationAssembly CP7HI14Probe

/-! ## subpolynomial functions -/

/-- nonnegative and subpolynomial -/
def SP (f : ℕ → ℝ) : Prop :=
  (∀ L, 0 ≤ f L) ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → f L ≤ K * (L : ℝ) ^ ε

theorem one_le_rpow_nat {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 ≤ ε) : (1 : ℝ) ≤ (L : ℝ) ^ ε :=
  Real.one_le_rpow (by exact_mod_cast hL) hε

theorem SP.const {c : ℝ} (hc : 0 ≤ c) : SP (fun _ => c) :=
  ⟨fun _ => hc, fun ε hε => ⟨c, fun L hL => le_mul_of_one_le_right hc (one_le_rpow_nat hL hε.le)⟩⟩

theorem SP.add {f g : ℕ → ℝ} (hf : SP f) (hg : SP g) : SP (fun L => f L + g L) := by
  refine ⟨fun L => add_nonneg (hf.1 L) (hg.1 L), fun ε hε => ?_⟩
  obtain ⟨K1, h1⟩ := hf.2 ε hε
  obtain ⟨K2, h2⟩ := hg.2 ε hε
  exact ⟨K1 + K2, fun L hL => by have := h1 L hL; have := h2 L hL; rw [add_mul]; linarith⟩

theorem SP.mul {f g : ℕ → ℝ} (hf : SP f) (hg : SP g) : SP (fun L => f L * g L) := by
  refine ⟨fun L => mul_nonneg (hf.1 L) (hg.1 L), fun ε hε => ?_⟩
  obtain ⟨K1, h1⟩ := hf.2 (ε / 2) (by positivity)
  obtain ⟨K2, h2⟩ := hg.2 (ε / 2) (by positivity)
  refine ⟨K1 * K2, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have a1 := h1 L hL
  have a2 := h2 L hL
  have hp : (L : ℝ) ^ ε = (L : ℝ) ^ (ε / 2) * (L : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add' hL0 (by positivity)]; ring_nf
  have hb1 : 0 ≤ K1 * (L : ℝ) ^ (ε / 2) := le_trans (hf.1 L) a1
  calc f L * g L ≤ (K1 * (L : ℝ) ^ (ε / 2)) * (K2 * (L : ℝ) ^ (ε / 2)) :=
        mul_le_mul a1 a2 (hg.1 L) hb1
    _ = K1 * K2 * (L : ℝ) ^ ε := by rw [hp]; ring

theorem SP.pow {f : ℕ → ℝ} (hf : SP f) : ∀ n : ℕ, SP (fun L => f L ^ n) := by
  intro n
  induction n with
  | zero => simpa using SP.const zero_le_one
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem SP.const_mul {f : ℕ → ℝ} (hf : SP f) {c : ℝ} (hc : 0 ≤ c) : SP (fun L => c * f L) :=
  (SP.const hc).mul hf

theorem SP.of_subpoly {f : ℕ → ℝ} (h1 : ∀ L, 1 ≤ f L)
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → f L ≤ K * (L : ℝ) ^ ε) : SP f :=
  ⟨fun L => le_trans zero_le_one (h1 L), h2⟩

/-- **the supremum function of a uniformly subpolynomial family** -/
theorem exists_sup_subpoly (P : ℕ → ℝ → Prop)
    (hP : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L → ∀ r, P L r → r ≤ C * (L : ℝ) ^ ε) :
    ∃ K : ℕ → ℝ, SP K ∧ (∀ L, 1 ≤ K L) ∧ ∀ L : ℕ, 1 ≤ L → ∀ r, P L r → r ≤ K L := by
  refine ⟨fun L => 1 + max 0 (sSup {r | P L r}), ⟨fun L => by positivity, fun ε hε => ?_⟩,
    fun L => by simp, fun L hL r hr => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := hP ε hε
    refine ⟨1 + C, fun L hL => ?_⟩
    have h1 := one_le_rpow_nat hL hε.le
    have hs : sSup {r | P L r} ≤ C * (L : ℝ) ^ ε :=
      Real.sSup_le (fun r hr => hC L hL r hr) (by positivity)
    have hm : max 0 (sSup {r | P L r}) ≤ C * (L : ℝ) ^ ε := max_le (by positivity) hs
    show 1 + max 0 (sSup {r | P L r}) ≤ (1 + C) * (L : ℝ) ^ ε
    nlinarith
  · obtain ⟨C, hC0, hC⟩ := hP 1 one_pos
    have hbdd : BddAbove {r | P L r} := ⟨C * (L : ℝ) ^ (1 : ℝ), fun r hr => hC L hL r hr⟩
    have := le_csSup hbdd hr
    show r ≤ 1 + max 0 (sSup {r | P L r})
    linarith [le_max_right 0 (sSup {r | P L r})]

/-! ## the forcing pieces -/

theorem Fout_smooth_vanish (j : ℕ) {u v : ℝ → ℝ → ℂ} {t : ℝ} (hu : ContDiff ℝ ∞ (u t)) (hv : ContDiff ℝ ∞ (v t))
    {χ ϑ : ℝ → ℝ} (hc : CutoffProps χ ϑ) {L : ℝ} (hL : 0 < L) (S : ℝ) :
    ContDiff ℝ ∞ (Fout j u v χ L S t) ∧ ∀ x, 2 * L < |x| → Fout j u v χ L S t x = 0 := by
  have hc' := hc
  obtain ⟨hχ, hϑ, -, -, -, -, hχs, hϑ1, -⟩ := hc
  rw [Fout_eq_YT j hu hv hc' hL S]
  have hχL : ContDiff ℝ ∞ (fun y => χ (y / L)) := hχ.comp (contDiff_id.div_const L)
  have hw : ContDiff ℝ ∞ (truncL ϑ L (fun y => u t y - v t y)) := truncL_smooth hϑ L (hu.sub hv)
  refine ⟨contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (weightA_smooth S)).mul
    (YT_smooth j (Cbar_smooth (Ncanon j) (truncL_smooth hϑ L hu) (truncL_smooth hϑ L hv)) hχL hw)),
    fun x hx => ?_⟩
  dsimp only
  rw [YT_eq_zero j _ _ (fun s _ => cutoff_deriv_zero_of_outer χ hχs s L hL x hx)]
  simp

theorem hasCompactSupport_of_vanish {g : ℝ → ℂ} {R : ℝ} (h : ∀ x, R < |x| → g x = 0) : HasCompactSupport g :=
  HasCompactSupport.intro' isCompact_Icc isClosed_Icc fun x hx => by
    by_contra h0
    exact hx (LocalizationModel.tsupport_subset_of_vanish h (subset_tsupport _ (Function.mem_support.mpr h0)))

theorem lineSobolev_add_le (k : ℕ) {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    lineSobolevNormSq k (fun x => f x + g x) ≤ 2 * lineSobolevNormSq k f + 2 * lineSobolevNormSq k g := by
  unfold lineSobolevNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hfg : ContDiff ℝ ∞ (fun x => f x + g x) := hf.add hg
  have hfgc : HasCompactSupport (fun x => f x + g x) := hfc.add hgc
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_sqnorm_iter hf hfc m).const_mul 2) ((integrable_sqnorm_iter hg hgc m).const_mul 2)]
  refine integral_mono (integrable_sqnorm_iter hfg hfgc m)
    (((integrable_sqnorm_iter hf hfc m).const_mul 2).add ((integrable_sqnorm_iter hg hgc m).const_mul 2))
    fun x => ?_
  have e : iteratedDeriv m (fun x => f x + g x) x = iteratedDeriv m f x + iteratedDeriv m g x := by
    have := iteratedDeriv_add (n := m) (x := x) (hf.contDiffAt.of_le (by exact_mod_cast le_top))
      (hg.contDiffAt.of_le (by exact_mod_cast le_top))
    simpa [Pi.add_def] using this
  simp only
  rw [e]
  have h1 := norm_add_le (iteratedDeriv m f x) (iteratedDeriv m g x)
  have h2 := norm_nonneg (iteratedDeriv m f x + iteratedDeriv m g x)
  nlinarith [norm_nonneg (iteratedDeriv m f x), norm_nonneg (iteratedDeriv m g x),
    sq_nonneg (‖iteratedDeriv m f x‖ - ‖iteratedDeriv m g x‖)]

/-! ## identification helpers -/

theorem CbarDot_orig_smooth (j : ℕ) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ) {u v : ℝ → ℝ → ℂ} {t : ℝ}
    (hu : ContDiff ℝ ∞ (u t)) (hv : ContDiff ℝ ∞ (v t)) (ν : ℕ) :
    ContDiff ℝ ∞ (CbarDot (Ncanon j) ϑ L u v (fun s => hiGenerator j (u s)) (fun s => hiGenerator j (v s)) t ν) :=
  contDiff_int_param_infty (fun x θ => dirCoef (Ncanon j) (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ)
    (baseθ (truncL ϑ L (hiGenerator j (u t))) (truncL ϑ L (hiGenerator j (v t))) θ) ν x)
    (contDiff_dirCoef_xθ (Ncanon j) (truncL_smooth hϑ L hu) (truncL_smooth hϑ L hv)
      (truncL_smooth hϑ L (hiGenerator_smooth hu j)) (truncL_smooth hϑ L (hiGenerator_smooth hv j)) ν)

end NlsGge.InfiniteVolume.Hierarchy
