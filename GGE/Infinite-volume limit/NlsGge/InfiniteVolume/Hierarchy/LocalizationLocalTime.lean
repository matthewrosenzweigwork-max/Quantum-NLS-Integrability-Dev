import NlsGge.InfiniteVolume.Hierarchy.LocalizationCoefJoint
import NlsGge.InfiniteVolume.Hierarchy.LocalizationYPrime

/-!
# HI-14: local-in-time reduction and the modified-energy derivative (hard-chain, round 67)

Terra r60: HI-14 assumes the evolution only on `Ioo (a−δ) (b+δ) × ℝ`; a time cutoff of a nonlinear solution is NOT a
global solution.  Accordingly:

1. **Generalized family lemmas (no global equation).**  For globally jointly smooth `u, v` with ARBITRARY pointwise
   time-derivative fields `Pu, Pv`, `locFam_forcing_gen` gives a forcing family `F : ℝ → SCSpace` with
   `f'(t) = J₀ A_L(t) f(t) + F(t)` and the product rule `(A_L f)'(t) = Ȧ_L(t) f(t) + A_L(t) f'(t)` for EVERY `t`
   (`Ȧ_L = remSC (CbarDot …)`, regular by `CbarDot_smooth`/`CbarDot_joint_smooth`), and the identification
   `F(t) = F_out + F_in` ONLY at those `t` where `Pu t = P_j(u t)`, `Pv t = P_j(v t)` (the equation at that single time).
   `energy_hasDerivAt_gen` instantiates static's `modified_energy_deriv` with `A = A_L`, `A' = Ȧ_L`, `J = J₀`
   (symmetry `opSC_Cbar_symm`, skewness `J0SC_skew`).
2. **Time cutoff (extension, not a solution).**  `exists_time_cutoff`: a smooth `σ` with values in `Ioo (a−δ) (b+δ)` and
   `σ = id` (derivative `1`) on `Ioo (a−δ/2) (b+δ/2)`.  The extension `ũ(s,x) = u(σ s, x)` is globally jointly smooth with
   time derivative `σ'(s) • P_j(u(σ s))` (only this is used — it is a solution exactly where `σ' = 1`).
3. **Local statement for the ORIGINAL data** (`local_energy_deriv`): under HI-14's approved hypotheses (`HI14Hyp`), for every
   `t ∈ Ioo (a−δ/2) (b+δ/2)` the model family is the original localized difference `locF u v χ L S t`, the forcing is
   the original `Fout + Fin`, `A_L(t)`, `Ȧ_L(t)` act by the original averaged coefficients and their time derivative
   (with `P_j(u t)`, `P_j(v t)`), and the modified energy `⟪A f, f⟫ + M ‖f‖²` has the `modified_energy_deriv` derivative.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ComplexConjugate RealInnerProductSpace

namespace NlsGge.InfiniteVolume.Hierarchy

open LocalizationModel LocalizationAssembly CP7HI14Probe

/-! ## 1. generalized family lemmas -/

/-- `a_S χ_L (Pu − Pv)` -/
def locVg (Pu Pv : ℝ → ℝ → ℂ) (χ : ℝ → ℝ) (L S : ℝ) : ℝ → ℝ → ℂ :=
  fun s x => ((weightA S x * χ (x / L) : ℝ) : ℂ) * (Pu s x - Pv s x)

theorem locU_deriv_gen {u v Pu Pv : ℝ → ℝ → ℂ}
    (hsu : ∀ s x, HasDerivAt (fun τ => u τ x) (Pu s x) s)
    (hsv : ∀ s x, HasDerivAt (fun τ => v τ x) (Pv s x) s) (χ : ℝ → ℝ) (L S : ℝ) :
    ∀ s x, HasDerivAt (fun τ => locU u v χ L S τ x) (locVg Pu Pv χ L S s x) s :=
  fun s x => ((hsu s x).sub (hsv s x)).const_mul _

/-- the averaged operator `A_L(s)` on the model space -/
def Aop (j : ℕ) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ) {u v : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2)) (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2)) (s : ℝ) :
    SCSpace → SCSpace :=
  opSC j (Cbar (Ncanon j) (truncL ϑ L (u s)) (truncL ϑ L (v s)))
    (Cbar_smooth (Ncanon j) (truncL_smooth hϑ L (slice_smooth hu s)) (truncL_smooth hϑ L (slice_smooth hv s)))

/-- its time derivative `Ȧ_L(s) = ∑_ν ∂_s C̄_ν ∂^ν` (no principal part) -/
def Adot (j : ℕ) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ) {u v Pu Pv : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2)) (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2))
    (hsu : ∀ s x, HasDerivAt (fun τ => u τ x) (Pu s x) s)
    (hsv : ∀ s x, HasDerivAt (fun τ => v τ x) (Pv s x) s) (s : ℝ) : SCSpace → SCSpace :=
  remSC j (CbarDot (Ncanon j) ϑ L u v Pu Pv s) (CbarDot_smooth (Ncanon j) hϑ L hu hv hsu hsv s)

theorem Aop_symm (j : ℕ) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ) {u v : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2)) (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2)) (s : ℝ)
    (g h : SCSpace) : ⟪Aop j hϑ L hu hv s g, h⟫ = ⟪g, Aop j hϑ L hu hv s h⟫ :=
  opSC_Cbar_symm j (truncL_smooth hϑ L (slice_smooth hu s)) (truncL_smooth hϑ L (slice_smooth hv s)) g h

/-- **family derivative, forcing, and product rule, with arbitrary time-derivative fields** -/
theorem locFam_forcing_gen (j : ℕ) {ϑ χ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (hϑ1 : ∀ x ∈ Icc (-3 : ℝ) 3, ϑ x = 1)
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Icc (-2) 2) {L : ℝ} (hL : 0 < L) (S : ℝ)
    {u v Pu Pv : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2))
    (hsu : ∀ s x, HasDerivAt (fun τ => u τ x) (Pu s x) s)
    (hsv : ∀ s x, HasDerivAt (fun τ => v τ x) (Pv s x) s) :
    ∃ F : ℝ → SCSpace,
      (∀ t, HasDerivAt (locFam hu hv hχ hχs hL S)
        (J0SC (Aop j hϑ L hu hv t (locFam hu hv hχ hχs hL S t)) + F t) t) ∧
      (∀ t, (∀ x, Pu t x = hiGenerator j (u t) x) → (∀ x, Pv t x = hiGenerator j (v t) x) →
        ∀ x, fn (F t) x = LocalizationAssembly.Fout j u v χ L S t x + LocalizationAssembly.Fin j u v χ L S t x) ∧
      (∀ t, HasDerivAt (fun s => Aop j hϑ L hu hv s (locFam hu hv hχ hχs hL S s))
        (Adot j hϑ L hu hv hsu hsv t (locFam hu hv hχ hχs hL S t) +
          Aop j hϑ L hu hv t (J0SC (Aop j hϑ L hu hv t (locFam hu hv hχ hχs hL S t)) + F t)) t) := by
  have hUs := locU_smooth hu hv hχ L S
  have hUd := locU_deriv_gen hsu hsv χ L S
  have hVs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => locVg Pu Pv χ L S p.1 p.2) := contDiff_time_deriv hUs hUd
  have hR := locU_vanish (u := u) (v := v) hχs hL S
  set V : ℝ → SCSpace := fam (locVg Pu Pv χ L S) hVs (2 * L) (vanish_deriv hUd hR) with hVdef
  set f := locFam hu hv hχ hχs hL S with hfdef
  refine ⟨fun s => V s - J0SC (Aop j hϑ L hu hv s (f s)), fun t => ?_, fun t hPu hPv x => ?_, fun t => ?_⟩
  · simp only [add_sub_cancel]
    exact hasDerivAt_fam hUs hVs hUd hR t
  · have hdu : ∀ x, HasDerivAt (fun s => u s x) (hiGenerator j (u t) x) t := fun x => hPu x ▸ hsu t x
    have hdv : ∀ x, HasDerivAt (fun s => v s x) (hiGenerator j (v t) x) t := fun x => hPv x ▸ hsv t x
    have hsplit := F_split j ϑ χ (weightA S) hϑ hχ (weightA_smooth' S) hϑ1 hχs hL u v t (slice_smooth hu t)
      (slice_smooth hv t) hdu hdv x
    simp only at hsplit
    have huniq := (hUd t x).unique hsplit
    have hq := truncL_smooth hϑ L (slice_smooth hu t)
    have hr := truncL_smooth hϑ L (slice_smooth hv t)
    have hfnf : fn (f t) = mulR (fun y => weightA S y * χ (y / L)) (fun y => u t y - v t y) := rfl
    have hAx : fn (Aop j hϑ L hu hv t (f t)) x =
        avgLinearization j (truncL ϑ L (u t)) (truncL ϑ L (v t))
          (mulR (fun y => weightA S y * χ (y / L)) (fun y => u t y - v t y)) x := by
      rw [Aop, fn_opSC, hfnf]
      exact (avgLinearization_eq_hiOperator_Cbar j hq hr ((Complex.ofRealCLM.contDiff.comp ((weightA_smooth' S).mul
        (hχ.comp (contDiff_id.div_const L)))).mul ((slice_smooth hu t).sub (slice_smooth hv t))) x).symm
    simp only [fn_sub, Pi.sub_apply, fn_J0SC, J0fun, hAx]
    show locVg Pu Pv χ L S t x - _ = _
    rw [show locVg Pu Pv χ L S t x = _ from huniq]
    simp only [LocalizationAssembly.Fout, LocalizationAssembly.Fin]
    ring
  · have h := hasDerivAt_opSC_fam j (fun s => Cbar (Ncanon j) (truncL ϑ L (u s)) (truncL ϑ L (v s)))
      (fun s => CbarDot (Ncanon j) ϑ L u v Pu Pv s)
      (fun s => Cbar_smooth (Ncanon j) (truncL_smooth hϑ L (slice_smooth hu s)) (truncL_smooth hϑ L (slice_smooth hv s)))
      (fun s => CbarDot_smooth (Ncanon j) hϑ L hu hv hsu hsv s)
      (fun s ν x => Cbar_hasDerivAt_gen (Ncanon j) hϑ L hu hv hsu hsv ν x s)
      (fun ν => (Cbar_joint_smooth (Ncanon j) hϑ L hu hv ν).continuous)
      (fun ν => (CbarDot_joint_smooth (Ncanon j) hϑ L hu hv hsu hsv ν).continuous)
      hUs hVs hUd hR t
    simp only [add_sub_cancel]
    exact h

/-- **the modified-energy derivative (`modified_energy_deriv` instantiated), arbitrary time-derivative fields** -/
theorem energy_hasDerivAt_gen (j : ℕ) {ϑ χ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (hϑ1 : ∀ x ∈ Icc (-3 : ℝ) 3, ϑ x = 1)
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Icc (-2) 2) {L : ℝ} (hL : 0 < L) (S M : ℝ)
    {u v Pu Pv : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2))
    (hsu : ∀ s x, HasDerivAt (fun τ => u τ x) (Pu s x) s)
    (hsv : ∀ s x, HasDerivAt (fun τ => v τ x) (Pv s x) s) :
    ∃ F : ℝ → SCSpace,
      (∀ t, (∀ x, Pu t x = hiGenerator j (u t) x) → (∀ x, Pv t x = hiGenerator j (v t) x) →
        ∀ x, fn (F t) x = LocalizationAssembly.Fout j u v χ L S t x + LocalizationAssembly.Fin j u v χ L S t x) ∧
      ∀ t, HasDerivAt (fun s => ⟪Aop j hϑ L hu hv s (locFam hu hv hχ hχs hL S s), locFam hu hv hχ hχs hL S s⟫ +
          M * ⟪locFam hu hv hχ hχs hL S s, locFam hu hv hχ hχs hL S s⟫)
        (⟪Adot j hϑ L hu hv hsu hsv t (locFam hu hv hχ hχs hL S t), locFam hu hv hχ hχs hL S t⟫ +
          M * ⟪locFam hu hv hχ hχs hL S t, J0SC (Aop j hϑ L hu hv t (locFam hu hv hχ hχs hL S t)) -
            Aop j hϑ L hu hv t (J0SC (locFam hu hv hχ hχs hL S t))⟫ +
          2 * ⟪Aop j hϑ L hu hv t (locFam hu hv hχ hχs hL S t) + M • locFam hu hv hχ hχs hL S t, F t⟫) t := by
  obtain ⟨F, hf, hFid, hAf⟩ := locFam_forcing_gen j hϑ hϑ1 hχ hχs hL S hu hv hsu hsv
  exact ⟨F, hFid, fun t => modified_energy_deriv (Aop j hϑ L hu hv) (Adot j hϑ L hu hv hsu hsv) J0SC
    (locFam hu hv hχ hχs hL S) F M t (Aop_symm j hϑ L hu hv t) J0SC_skew (hf t) (hAf t)⟩

/-! ## 2. the time cutoff -/

/-- a smooth time cutoff `σ`, valued in `Ioo (a−δ) (b+δ)`, equal to the identity on `Ioo (a−δ/2) (b+δ/2)` -/
theorem exists_time_cutoff {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ s, σ s ∈ Ioo (a - δ) (b + δ)) ∧
      ∀ s ∈ Ioo (a - δ / 2) (b + δ / 2), σ s = s ∧ HasDerivAt σ 1 s := by
  set c := (a + b) / 2 with hc
  let ρ : ContDiffBump c := ⟨(b - a) / 2 + δ / 2, (b - a) / 2 + δ, by linarith, by linarith⟩
  refine ⟨fun s => c + ρ s * (s - c), contDiff_const.add (ρ.contDiff.mul (contDiff_id.sub contDiff_const)),
    fun s => ?_, fun s hs => ?_⟩
  · have hρ0 := ρ.nonneg' s
    have hρ1 : ρ s ≤ 1 := ρ.le_one
    by_cases hd : (b - a) / 2 + δ ≤ dist s c
    · have h0 : ρ s = 0 := ρ.zero_of_le_dist hd
      simp only [h0, zero_mul, add_zero, mem_Ioo]
      constructor <;> linarith
    · replace hd := not_le.mp hd
      rw [Real.dist_eq, abs_lt] at hd
      simp only [mem_Ioo]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left (show -(s - c) ≤ (b - a) / 2 + δ by linarith) hρ0]
      · nlinarith [mul_le_mul_of_nonneg_left (show s - c ≤ (b - a) / 2 + δ by linarith) hρ0]
  · have hball : s ∈ ball c ((b - a) / 2 + δ / 2) := by
      rw [mem_ball, Real.dist_eq, abs_lt]; rw [mem_Ioo] at hs; constructor <;> linarith
    have hev : (fun s => c + ρ s * (s - c)) =ᶠ[nhds s] id := by
      filter_upwards [ρ.eventuallyEq_one_of_mem_ball hball] with r hr
      simp only [Pi.one_apply] at hr
      simp [hr]
    refine ⟨?_, (hasDerivAt_id s).congr_of_eventuallyEq hev⟩
    simpa using hev.eq_of_nhds

/-! ## 3. the local statement for the original data -/

theorem Fout_congr (j : ℕ) {u v u' v' : ℝ → ℝ → ℂ} (χ : ℝ → ℝ) (L S t : ℝ) (hu : u t = u' t) (hv : v t = v' t) :
    LocalizationAssembly.Fout j u v χ L S t = LocalizationAssembly.Fout j u' v' χ L S t := by
  unfold LocalizationAssembly.Fout; rw [hu, hv]

theorem Fin_congr (j : ℕ) {u v u' v' : ℝ → ℝ → ℂ} (χ : ℝ → ℝ) (L S t : ℝ) (hu : u t = u' t) (hv : v t = v' t) :
    LocalizationAssembly.Fin j u v χ L S t = LocalizationAssembly.Fin j u' v' χ L S t := by
  unfold LocalizationAssembly.Fin; rw [hu, hv]

/-- **HI-14 local reduction**: under the approved hypotheses, the model family, forcing, operators and the
modified-energy derivative near `J`, all expressed through the ORIGINAL `u, v` -/
theorem local_energy_deriv (j : ℕ) {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ → ℂ} (hH : HI14Hyp j a b u v)
    {ϑ χ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (hϑ1 : ∀ x ∈ Icc (-3 : ℝ) 3, ϑ x = 1)
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Icc (-2) 2) {L : ℝ} (hL : 0 < L) (S M : ℝ) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∃ (f F : ℝ → SCSpace) (A A' : ℝ → SCSpace → SCSpace),
      (∀ s g h, ⟪A s g, h⟫ = ⟪g, A s h⟫) ∧
      (∀ s x, 2 * L < |x| → fn (f s) x = 0) ∧
      ∀ t ∈ Ioo (a - δ') (b + δ'),
        fn (f t) = locF u v χ L S t ∧
        (∀ x, fn (F t) x = LocalizationAssembly.Fout j u v χ L S t x + LocalizationAssembly.Fin j u v χ L S t x) ∧
        (∀ g, fn (A t g) = hiOperator j (Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t))) (fn g)) ∧
        (∀ g, fn (A' t g) = remainderOp j (CbarDot (Ncanon j) ϑ L u v (fun s => hiGenerator j (u s))
          (fun s => hiGenerator j (v s)) t) (fn g)) ∧
        HasDerivAt (fun s => ⟪A s (f s), f s⟫ + M * ⟪f s, f s⟫)
          (⟪A' t (f t), f t⟫ + M * ⟪f t, J0SC (A t (f t)) - A t (J0SC (f t))⟫ +
            2 * ⟪A t (f t) + M • f t, F t⟫) t := by
  obtain ⟨⟨δ, hδ, hus, hvs, heq⟩, -⟩ := hH
  obtain ⟨σ, hσ, hσr, hσid⟩ := exists_time_cutoff hab hδ
  set U : ℝ → ℝ → ℂ := fun s x => u (σ s) x with hUdef
  set V : ℝ → ℝ → ℂ := fun s x => v (σ s) x with hVdef
  set PU : ℝ → ℝ → ℂ := fun s x => deriv σ s • hiGenerator j (u (σ s)) x with hPUdef
  set PV : ℝ → ℝ → ℂ := fun s x => deriv σ s • hiGenerator j (v (σ s)) x with hPVdef
  have hlift : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((σ p.1, p.2) : ℝ × ℝ)) :=
    (hσ.comp contDiff_fst).prodMk contDiff_snd
  have hmem : ∀ p : ℝ × ℝ, ((σ p.1, p.2) : ℝ × ℝ) ∈ Ioo (a - δ) (b + δ) ×ˢ (univ : Set ℝ) :=
    fun p => ⟨hσr p.1, mem_univ _⟩
  have hU : ContDiff ℝ ∞ (fun p : ℝ × ℝ => U p.1 p.2) := hus.comp_contDiff hlift hmem
  have hV : ContDiff ℝ ∞ (fun p : ℝ × ℝ => V p.1 p.2) := hvs.comp_contDiff hlift hmem
  have hσd : ∀ s, HasDerivAt σ (deriv σ s) s := fun s =>
    ((hσ.differentiable (by exact_mod_cast WithTop.coe_ne_zero.mpr (by simp))) s).hasDerivAt
  have hsU : ∀ s x, HasDerivAt (fun τ => U τ x) (PU s x) s := fun s x =>
    (heq (σ s) (hσr s) x).1.scomp s (hσd s)
  have hsV : ∀ s x, HasDerivAt (fun τ => V τ x) (PV s x) s := fun s x =>
    (heq (σ s) (hσr s) x).2.scomp s (hσd s)
  obtain ⟨F, hFid, hderiv⟩ := energy_hasDerivAt_gen j hϑ hϑ1 hχ hχs hL S M hU hV hsU hsV
  refine ⟨δ / 2, by linarith, locFam hU hV hχ hχs hL S, F, Aop j hϑ L hU hV, Adot j hϑ L hU hV hsU hsV,
    Aop_symm j hϑ L hU hV, fun s x hx => locU_vanish hχs hL S s x hx, fun t ht => ?_⟩
  obtain ⟨hσt, hσ1⟩ := hσid t ht
  have hd1 : deriv σ t = 1 := hσ1.deriv
  have hUt : U t = u t := by simp only [hUdef]; rw [hσt]
  have hVt : V t = v t := by simp only [hVdef]; rw [hσt]
  have hPUt : PU t = hiGenerator j (u t) := by
    funext x; simp only [hPUdef, hd1, one_smul]; rw [hσt]
  have hPVt : PV t = hiGenerator j (v t) := by
    funext x; simp only [hPVdef, hd1, one_smul]; rw [hσt]
  refine ⟨?_, fun x => ?_, fun g => ?_, fun g => ?_, hderiv t⟩
  · show locU U V χ L S t = _
    funext x
    simp only [locU, locF, mulR]
    rw [show U t x = u t x from congrFun hUt x, show V t x = v t x from congrFun hVt x]
  · have h := hFid t (fun x => by rw [hPUt, hUt]) (fun x => by rw [hPVt, hVt]) x
    rw [h, Fout_congr j χ L S t hUt hVt, Fin_congr j χ L S t hUt hVt]
  · simp only [Aop, fn_opSC]
    rw [hUt, hVt]
  · have hCD : CbarDot (Ncanon j) ϑ L U V PU PV t =
        CbarDot (Ncanon j) ϑ L u v (fun s => hiGenerator j (u s)) (fun s => hiGenerator j (v s)) t := by
      unfold CbarDot
      rw [hUt, hVt, hPUt, hPVt]
    simp only [Adot, fn_remSC]
    rw [hCD]

end NlsGge.InfiniteVolume.Hierarchy
