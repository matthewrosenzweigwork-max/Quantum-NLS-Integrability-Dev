import NlsGge.InfiniteVolume.Hierarchy.LocalizationCoefTime
import NlsGge.InfiniteVolume.Hierarchy.LocalizationModelTime
import NlsGge.InfiniteVolume.Hierarchy.LocalizationAssembly
import NlsGge.InfiniteVolume.Hierarchy.UniquenessCutoff

/-!
# HI-14: the localized difference in the model space and its forcing (hard-chain, round 66)

For globally jointly smooth solutions `u, v` (`∂_s u = P_j(u)`), cutoffs `ϑ = 1` on `[−3,3]`, `tsupport χ ⊆ [−2,2]`, and
`L > 0`, the localized difference `f(s) = a_S χ(·/L) (u(s) − v(s))` is a family in `SCSpace` supported in `|x| ≤ 2L`
uniformly in `s` (`locFam`), and
`f'(t) = J₀ A_L(t) f(t) + F(t)` in `SCSpace` with `A_L(t) = hiOperator j (C̄(ϑ_L u(t), ϑ_L v(t)))` (= the averaged
linearization) and `F(t)` the forcing, pointwise `F(t) = F_out + F_in` (`Fout`, `Fin` of LocalizationAssembly.lean)
(`locFam_hasDerivAt`, `forcing_eq`): static's `F_split` plus uniqueness of the pointwise time derivative.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff ComplexConjugate RealInnerProductSpace

namespace NlsGge.InfiniteVolume.Hierarchy

open LocalizationModel LocalizationAssembly CP7HI14Probe

/-- the time derivative of a jointly smooth function is jointly smooth -/
theorem contDiff_time_deriv {u : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2)) {P : ℝ → ℝ → ℂ}
    (hP : ∀ s x, HasDerivAt (fun τ => u τ x) (P s x) s) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => P p.1 p.2) := by
  have hD : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => u q.1 q.2) p ((1 : ℝ), (0 : ℝ))) :=
    (hu.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by exact_mod_cast le_top)).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ => P p.1 p.2) =
      fun p => fderiv ℝ (fun q : ℝ × ℝ => u q.1 q.2) p ((1 : ℝ), (0 : ℝ)) := by
    funext p
    have hc : HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h2 := ((hu.differentiable (by exact_mod_cast WithTop.coe_ne_zero.mpr (by simp))) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt
      p.1 hc
    exact (hP p.1 p.2).unique h2
  rw [heq]; exact hD

/-- the localized difference `U(s,x) = a_S(x) χ(x/L) (u − v)(s,x)` -/
def locU (u v : ℝ → ℝ → ℂ) (χ : ℝ → ℝ) (L S : ℝ) : ℝ → ℝ → ℂ :=
  fun s x => ((weightA S x * χ (x / L) : ℝ) : ℂ) * (u s x - v s x)

/-- its time derivative `a_S χ_L (P_j(u) − P_j(v))` -/
def locV (j : ℕ) (u v : ℝ → ℝ → ℂ) (χ : ℝ → ℝ) (L S : ℝ) : ℝ → ℝ → ℂ :=
  fun s x => ((weightA S x * χ (x / L) : ℝ) : ℂ) * (hiGenerator j (u s) x - hiGenerator j (v s) x)

theorem weightA_smooth' (S : ℝ) : ContDiff ℝ ∞ (weightA S) := by
  have h : weightA S = UniquenessGeneric.weightS S := rfl
  rw [h]
  have : (fun x => ((UniquenessGeneric.weightS S x : ℝ) : ℂ)) = fun x => UniquenessGeneric.Psi (S⁻¹ * x) :=
    funext (UniquenessGeneric.weightS_eq_Psi S)
  have hc : ContDiff ℝ ∞ (fun x => ((UniquenessGeneric.weightS S x : ℝ) : ℂ)) := by
    rw [this]; exact UniquenessGeneric.contDiff_Psi.comp (contDiff_const.mul contDiff_id)
  have := Complex.reCLM.contDiff.comp hc
  simpa [Function.comp_def] using this

theorem locU_smooth {u v : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (L S : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => locU u v χ L S p.1 p.2) :=
  (Complex.ofRealCLM.contDiff.comp (((weightA_smooth' S).comp contDiff_snd).mul
    (hχ.comp (contDiff_snd.div_const L)))).mul (hu.sub hv)

theorem locU_vanish {u v : ℝ → ℝ → ℂ} {χ : ℝ → ℝ} (hχs : tsupport χ ⊆ Icc (-2) 2) {L : ℝ} (hL : 0 < L)
    (S : ℝ) : ∀ s x, 2 * L < |x| → locU u v χ L S s x = 0 := by
  intro s x hx
  have hχ0 : χ (x / L) = 0 := by
    by_contra h
    have hm := hχs (subset_tsupport χ (Function.mem_support.mpr h))
    rw [mem_Icc] at hm
    have h1 : |x / L| ≤ 2 := abs_le.mpr hm
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at h1
    linarith
  simp [locU, hχ0]

theorem locU_deriv {j : ℕ} {u v : ℝ → ℝ → ℂ}
    (hsu : ∀ s x, HasDerivAt (fun τ => u τ x) (hiGenerator j (u s) x) s)
    (hsv : ∀ s x, HasDerivAt (fun τ => v τ x) (hiGenerator j (v s) x) s) (χ : ℝ → ℝ) (L S : ℝ) :
    ∀ s x, HasDerivAt (fun τ => locU u v χ L S τ x) (locV j u v χ L S s x) s :=
  fun s x => ((hsu s x).sub (hsv s x)).const_mul _

/-- the family `f(s)` in the model space -/
def locFam {u v : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Icc (-2) 2) {L : ℝ} (hL : 0 < L) (S : ℝ) (s : ℝ) : SCSpace :=
  fam (locU u v χ L S) (locU_smooth hu hv hχ L S) (2 * L) (locU_vanish hχs hL S) s

/-- **`f' = J₀ A_L f + F`, `F = F_out + F_in`** -/
theorem locFam_hasDerivAt (j : ℕ) {ϑ χ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (hϑ1 : ∀ x ∈ Icc (-3 : ℝ) 3, ϑ x = 1)
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Icc (-2) 2) {L : ℝ} (hL : 0 < L) (S : ℝ)
    {u v : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2))
    (hsu : ∀ s x, HasDerivAt (fun τ => u τ x) (hiGenerator j (u s) x) s)
    (hsv : ∀ s x, HasDerivAt (fun τ => v τ x) (hiGenerator j (v s) x) s) (t : ℝ) :
    ∃ F : SCSpace,
      HasDerivAt (locFam hu hv hχ hχs hL S)
        (J0SC (opSC j (Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t)))
          (Cbar_smooth (Ncanon j) (truncL_smooth hϑ L (slice_smooth hu t)) (truncL_smooth hϑ L (slice_smooth hv t)))
          (locFam hu hv hχ hχs hL S t)) + F) t ∧
      ∀ x, fn F x = LocalizationAssembly.Fout j u v χ L S t x + LocalizationAssembly.Fin j u v χ L S t x := by
  set q := truncL ϑ L (u t)
  set r := truncL ϑ L (v t)
  have hq := truncL_smooth hϑ L (slice_smooth hu t)
  have hr := truncL_smooth hϑ L (slice_smooth hv t)
  set A := opSC j (Cbar (Ncanon j) q r) (Cbar_smooth (Ncanon j) hq hr)
  have hVs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => locV j u v χ L S p.1 p.2) :=
    contDiff_time_deriv (locU_smooth hu hv hχ L S) (locU_deriv hsu hsv χ L S)
  have hfam := hasDerivAt_fam (locU_smooth hu hv hχ L S) hVs (locU_deriv hsu hsv χ L S)
    (locU_vanish hχs hL S) t
  set V := fam (locV j u v χ L S) hVs (2 * L) (vanish_deriv (locU_deriv hsu hsv χ L S) (locU_vanish hχs hL S)) t
  refine ⟨V - J0SC (A (locFam hu hv hχ hχs hL S t)), ?_, fun x => ?_⟩
  · simp only [add_sub_cancel]
    exact hfam
  · -- pointwise: `V = −i L f + i(...)` by `F_split` and uniqueness
    have hsplit := F_split j ϑ χ (weightA S) hϑ hχ (weightA_smooth' S) hϑ1 hχs hL u v t (slice_smooth hu t)
      (slice_smooth hv t) (hsu t) (hsv t) x
    simp only at hsplit
    have hU := locU_deriv hsu hsv χ L S t x
    have huniq := hU.unique hsplit
    have hfnf : fn (locFam hu hv hχ hχs hL S t) = mulR (fun y => weightA S y * χ (y / L)) (fun y => u t y - v t y) := rfl
    have hAx : fn (A (locFam hu hv hχ hχs hL S t)) x =
        avgLinearization j q r (mulR (fun y => weightA S y * χ (y / L)) (fun y => u t y - v t y)) x := by
      rw [fn_opSC, hfnf]
      exact (avgLinearization_eq_hiOperator_Cbar j hq hr ((Complex.ofRealCLM.contDiff.comp ((weightA_smooth' S).mul
        (hχ.comp (contDiff_id.div_const L)))).mul ((slice_smooth hu t).sub (slice_smooth hv t))) x).symm
    simp only [fn_sub, Pi.sub_apply, fn_J0SC, J0fun, hAx]
    show locV j u v χ L S t x - _ = _
    rw [show locV j u v χ L S t x = _ from huniq]
    simp only [LocalizationAssembly.Fout, LocalizationAssembly.Fin]
    ring

end NlsGge.InfiniteVolume.Hierarchy
