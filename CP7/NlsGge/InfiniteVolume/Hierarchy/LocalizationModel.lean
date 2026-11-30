import Mathlib

/-!
# HI-14 inner-product model (hard-chain, round 63)

The real inner product space in which `modified_energy_deriv` (LocalizationYPrime.lean, static) is applied:
`SCSpace` = smooth compactly supported functions `ℝ → ℂ` (a real submodule of `ℝ → ℂ`, as a type synonym so that the only
topology is the `L²` one), with `⟪f, g⟫ = Re ∫ f̄ g` (spec: proof of `lemma:HI-14`, "the real pairing `⟨φ,ψ⟩ = Re ∫ φ̄ ψ`").
The `L²` norm is `‖f‖² = ∫ |f|²` (`norm_sq_eq`).

`hasDerivAt_family`: a family `s ↦ F s ∈ SCSpace` whose pointwise time derivatives `G s` are jointly continuous and whose
supports lie in one compact set is differentiable in `SCSpace` with derivative `G t` (uniform continuity on a compact set
+ mean value inequality + `‖·‖² ≤ |K| sup|·|²`).  This is the analytic input of the product rule `hAf` for `t ↦ A_L(t) f(t)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace

namespace NlsGge.InfiniteVolume.Hierarchy.LocalizationModel

/-- smooth compactly supported functions, as a real submodule -/
def scSubmodule : Submodule ℝ (ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' := fun c _ hf => ⟨contDiff_const.smul hf.1, hf.2.smul_left⟩

/-- the model space (type synonym: no inherited topology) -/
def SCSpace : Type := scSubmodule

instance : AddCommGroup SCSpace := inferInstanceAs (AddCommGroup scSubmodule)
instance : Module ℝ SCSpace := inferInstanceAs (Module ℝ scSubmodule)

/-- the underlying function -/
def fn (f : SCSpace) : ℝ → ℂ := (show scSubmodule from f).1

theorem fn_smooth (f : SCSpace) : ContDiff ℝ ∞ (fn f) := (show scSubmodule from f).2.1
theorem fn_cpt (f : SCSpace) : HasCompactSupport (fn f) := (show scSubmodule from f).2.2

/-- constructor -/
def mk (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : SCSpace := (⟨g, hg, hc⟩ : scSubmodule)

@[simp] theorem fn_mk (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : fn (mk g hg hc) = g := rfl
@[simp] theorem fn_add (f g : SCSpace) : fn (f + g) = fn f + fn g := rfl
@[simp] theorem fn_sub (f g : SCSpace) : fn (f - g) = fn f - fn g := rfl
@[simp] theorem fn_smul (c : ℝ) (f : SCSpace) : fn (c • f) = c • fn f := rfl
@[simp] theorem fn_zero : fn (0 : SCSpace) = 0 := rfl

theorem fn_injective : Function.Injective fn := fun f g h => Subtype.ext h

theorem integrable_conj_mul (f g : SCSpace) : Integrable (fun x => conj (fn f x) * fn g x) := by
  refine ((Complex.continuous_conj.comp (fn_smooth f).continuous).mul (fn_smooth g).continuous)
    |>.integrable_of_hasCompactSupport ?_
  exact (fn_cpt g).mul_left

/-- `⟪f, g⟫ = Re ∫ f̄ g` -/
def scInner (f g : SCSpace) : ℝ := (∫ x, conj (fn f x) * fn g x).re

theorem scInner_self (f : SCSpace) : scInner f f = ∫ x, ‖fn f x‖ ^ 2 := by
  unfold scInner
  have : (fun x => conj (fn f x) * fn f x) = fun x => ((‖fn f x‖ ^ 2 : ℝ) : ℂ) := by
    funext x; rw [Complex.conj_mul']; push_cast; ring
  rw [this, show (∫ x, ((‖fn f x‖ ^ 2 : ℝ) : ℂ)) = ((∫ x, ‖fn f x‖ ^ 2 : ℝ) : ℂ) from integral_ofReal,
    Complex.ofReal_re]

/-- the inner-product core -/
def scCore : InnerProductSpace.Core ℝ SCSpace where
  inner := scInner
  conj_inner_symm f g := by
    simp only [conj_trivial]
    unfold scInner
    have : (fun x => conj (fn g x) * fn f x) = fun x => conj (conj (fn f x) * fn g x) := by
      funext x; simp [mul_comm]
    rw [this, integral_conj, Complex.conj_re]
  re_inner_nonneg f := by
    show 0 ≤ RCLike.re (scInner f f)
    simp only [RCLike.re_to_real]
    rw [scInner_self]; exact integral_nonneg fun x => by positivity
  add_left f g h := by
    show scInner (f + g) h = scInner f h + scInner g h
    unfold scInner
    rw [← Complex.add_re, ← integral_add (integrable_conj_mul f h) (integrable_conj_mul g h)]
    congr 2; funext x; simp [add_mul]
  smul_left f g r := by
    show scInner (r • f) g = conj r * scInner f g
    simp only [conj_trivial]
    unfold scInner
    have : (fun x => conj (fn (r • f) x) * fn g x) = fun x => (r : ℂ) * (conj (fn f x) * fn g x) := by
      funext x; simp [fn_smul, Complex.real_smul]; ring
    rw [this, integral_const_mul, Complex.re_ofReal_mul]
  definite f hf := by
    have h0 : ∫ x, ‖fn f x‖ ^ 2 = 0 := by rw [← scInner_self]; exact hf
    have hint : Integrable (fun x => ‖fn f x‖ ^ 2) :=
      ((fn_smooth f).continuous.norm.pow 2).integrable_of_hasCompactSupport
        ((fn_cpt f).mono fun x hx h0 => hx (by simp [h0]))
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).mp h0
    have hc : Continuous (fun x => ‖fn f x‖ ^ 2) := (fn_smooth f).continuous.norm.pow 2
    have heq := (Continuous.ae_eq_iff_eq volume hc continuous_const).mp hae
    apply fn_injective
    funext x
    have h : ‖fn f x‖ ^ 2 = 0 := congrFun heq x
    show fn f x = 0
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)

instance : NormedAddCommGroup SCSpace := @InnerProductSpace.Core.toNormedAddCommGroup ℝ SCSpace _ _ _ scCore
instance : InnerProductSpace ℝ SCSpace := InnerProductSpace.ofCore scCore.toCore

theorem inner_eq (f g : SCSpace) : ⟪f, g⟫ = (∫ x, conj (fn f x) * fn g x).re := rfl

theorem norm_sq_eq (f : SCSpace) : ‖f‖ ^ 2 = ∫ x, ‖fn f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, ← scInner_self]; rfl

/-! ## differentiability of families -/

theorem norm_le_of_pointwise {v : SCSpace} {K : Set ℝ} (hK : IsCompact K) {B : ℝ} (hB : 0 ≤ B)
    (hout : ∀ x ∉ K, fn v x = 0) (hin : ∀ x ∈ K, ‖fn v x‖ ≤ B) :
    ‖v‖ ≤ Real.sqrt ((volume K).toReal) * B := by
  have hsq : ‖v‖ ^ 2 ≤ (volume K).toReal * B ^ 2 := by
    rw [norm_sq_eq]
    have hint : Integrable (fun x => ‖fn v x‖ ^ 2) :=
      ((fn_smooth v).continuous.norm.pow 2).integrable_of_hasCompactSupport
        ((fn_cpt v).mono fun x hx h0 => hx (by simp [h0]))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx => by simp [hout x hx]]
    calc ∫ x in K, ‖fn v x‖ ^ 2 ≤ ∫ x in K, B ^ 2 :=
          setIntegral_mono_on hint.integrableOn (integrableOn_const hK.measure_lt_top.ne)
            hK.measurableSet fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hin x hx) 2
      _ = (volume K).toReal * B ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
  have h0 : 0 ≤ Real.sqrt ((volume K).toReal) * B := by positivity
  calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
    _ ≤ Real.sqrt ((volume K).toReal * B ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((volume K).toReal) * B := by
        rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq hB]

/-- a family with jointly continuous time derivative and uniform compact support is differentiable in `SCSpace` -/
theorem hasDerivAt_family (F G : ℝ → SCSpace) (K : Set ℝ) (hK : IsCompact K)
    (hFK : ∀ s, ∀ x ∉ K, fn (F s) x = 0) (hGK : ∀ s, ∀ x ∉ K, fn (G s) x = 0)
    (hd : ∀ s x, HasDerivAt (fun τ => fn (F τ) x) (fn (G s) x) s)
    (hGc : Continuous (fun p : ℝ × ℝ => fn (G p.1) p.2)) (t : ℝ) :
    HasDerivAt F (G t) t := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  set V := (volume K).toReal with hV
  set ε := c / (Real.sqrt V + 1) with hε
  have hε0 : 0 < ε := by positivity
  -- uniform continuity of `G` on `[t-1,t+1] × K`
  have hcpt : IsCompact (Icc (t - 1) (t + 1) ×ˢ K) := isCompact_Icc.prod hK
  have huc := hcpt.uniformContinuousOn_of_continuous hGc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδc⟩ := huc ε hε0
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  filter_upwards [Metric.ball_mem_nhds t hδ'0] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  -- pointwise bound
  have hpt : ∀ x ∈ K, ‖fn (F s) x - fn (F t) x - (s - t) • fn (G t) x‖ ≤ ε * |s - t| := by
    intro x hx
    set φ : ℝ → ℂ := fun τ => fn (F τ) x - τ • fn (G t) x
    have hφ : ∀ τ ∈ Metric.ball t δ', HasDerivWithinAt φ (fn (G τ) x - fn (G t) x) (Metric.ball t δ') τ := by
      intro τ _
      have := (hd τ x).sub ((hasDerivAt_id τ).smul_const (fn (G t) x))
      rw [one_smul] at this
      exact this.hasDerivWithinAt
    have hbound : ∀ τ ∈ Metric.ball t δ', ‖fn (G τ) x - fn (G t) x‖ ≤ ε := by
      intro τ hτ
      rw [Metric.mem_ball, Real.dist_eq] at hτ
      have hτ1 : τ ∈ Icc (t - 1) (t + 1) := by
        constructor <;> linarith [abs_lt.mp (lt_of_lt_of_le hτ (min_le_right δ 1))]
      have := hδc (τ, x) ⟨hτ1, hx⟩ (t, x) ⟨⟨by linarith, by linarith⟩, hx⟩ (by
        rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
        exact lt_of_lt_of_le hτ (min_le_left δ 1))
      rw [dist_eq_norm] at this
      exact this.le
    have hmv := (convex_ball t δ').norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbound
      (Metric.mem_ball_self hδ'0) (by rw [Metric.mem_ball, Real.dist_eq]; exact hs)
    have e : φ s - φ t = fn (F s) x - fn (F t) x - (s - t) • fn (G t) x := by
      simp only [φ, sub_smul]; abel
    rw [e, Real.norm_eq_abs] at hmv
    exact hmv
  have hv := norm_le_of_pointwise (v := F s - F t - (s - t) • G t) (B := ε * |s - t|) hK (by positivity)
    (fun x hx => by simp [hFK s x hx, hFK t x hx, hGK t x hx])
    (fun x hx => by simpa using hpt x hx)
  calc ‖F s - F t - (s - t) • G t‖ ≤ Real.sqrt V * (ε * |s - t|) := hv
    _ ≤ c * ‖s - t‖ := by
        rw [Real.norm_eq_abs, hε]
        have hsV : 0 ≤ Real.sqrt V := Real.sqrt_nonneg _
        have : Real.sqrt V * (c / (Real.sqrt V + 1)) ≤ c := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        nlinarith [abs_nonneg (s - t)]

end NlsGge.InfiniteVolume.Hierarchy.LocalizationModel
