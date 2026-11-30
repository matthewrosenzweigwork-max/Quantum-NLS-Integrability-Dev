import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison
import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import NlsGge.InfiniteVolume.Fields.SmoothTopology

/-!
# Measurability of the hierarchy energy densities on the smooth-field space (helper for MO-07)

The carrier is `SmoothLocal = C^∞(ℝ; ℂ)` with the Borel σ-algebra of its derivative-uniform-on-compacts
topology (`Fields/Smooth.lean`, `Fields/SmoothTopology.lean`).  Evaluation is jointly continuous there
(`continuous_jet` and the locally compact domain), so `(u, x) ↦ u x` is jointly measurable.  Derivatives are
not given by a Mathlib joint-measurability statement for the nested `deriv`s of the graded recursion, so the
recursion is rerun with the measurable difference-quotient limit `dhat` in place of `deriv`: `ghat j m` is
jointly measurable on `SmoothLocal × ℝ` and equals `gradedComponent j m u.toFun` for EVERY `u : SmoothLocal`
(every element is smooth).  Hence `u ↦ ∫⁻ x, φ x * energyPhi κ u.toFun x ∂ν` is measurable (Tonelli on a
jointly measurable nonnegative integrand), as in the source remark (`06_energy_comparison.tex` 517-520).
No `sorry`; the product-σ-algebra surrogates of an earlier probe were retired (log.md).
-/
set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped ENNReal NNReal ContDiff ComplexConjugate
open NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.PositiveEnergy

section Limit

variable {α : Type*}

/-- Canonical real limit (limsup of the positive and negative parts). -/
noncomputable def mlimR (X : ℕ → α → ℝ) : α → ℝ := fun z =>
  (limsup (fun n => ENNReal.ofReal (X n z)) atTop).toReal -
    (limsup (fun n => ENNReal.ofReal (-(X n z))) atTop).toReal

lemma mlimR_eq_of_tendsto {X : ℕ → α → ℝ} {z : α} {c : ℝ}
    (h : Tendsto (fun n => X n z) atTop (𝓝 c)) : mlimR X z = c := by
  unfold mlimR
  have h1 : limsup (fun n => ENNReal.ofReal (X n z)) atTop = ENNReal.ofReal c :=
    (ENNReal.tendsto_ofReal h).limsup_eq
  have h2 : limsup (fun n => ENNReal.ofReal (-(X n z))) atTop = ENNReal.ofReal (-c) :=
    (ENNReal.tendsto_ofReal h.neg).limsup_eq
  rw [h1, h2, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total 0 c with hc | hc
  · rw [max_eq_left hc, max_eq_right (by linarith)]; ring
  · rw [max_eq_right hc, max_eq_left (by linarith)]; ring

lemma measurable_mlimR [MeasurableSpace α] (X : ℕ → α → ℝ) (hX : ∀ n, Measurable (X n)) :
    Measurable (mlimR X) := by
  have hm1 : Measurable fun z => limsup (fun n => ENNReal.ofReal (X n z)) atTop :=
    Measurable.limsup fun n => (hX n).ennreal_ofReal
  have hm2 : Measurable fun z => limsup (fun n => ENNReal.ofReal (-(X n z))) atTop :=
    Measurable.limsup fun n => (hX n).neg.ennreal_ofReal
  exact hm1.ennreal_toReal.sub hm2.ennreal_toReal

/-- Canonical complex limit. -/
noncomputable def mlimC (X : ℕ → α → ℂ) : α → ℂ := fun z =>
  (mlimR (fun n y => (X n y).re) z : ℂ) + (mlimR (fun n y => (X n y).im) z : ℂ) * Complex.I

lemma mlimC_eq_of_tendsto {X : ℕ → α → ℂ} {z : α} {c : ℂ}
    (h : Tendsto (fun n => X n z) atTop (𝓝 c)) : mlimC X z = c := by
  unfold mlimC
  have e1 : mlimR (fun n y => (X n y).re) z = c.re :=
    mlimR_eq_of_tendsto ((Complex.continuous_re.tendsto c).comp h)
  have e2 : mlimR (fun n y => (X n y).im) z = c.im :=
    mlimR_eq_of_tendsto ((Complex.continuous_im.tendsto c).comp h)
  rw [e1, e2]
  exact (Complex.re_add_im c)

lemma measurable_mlimC [MeasurableSpace α] (X : ℕ → α → ℂ) (hX : ∀ n, Measurable (X n)) :
    Measurable (mlimC X) := by
  unfold mlimC
  have h1 := measurable_mlimR (fun n y => (X n y).re) fun n => Complex.measurable_re.comp (hX n)
  have h2 := measurable_mlimR (fun n y => (X n y).im) fun n => Complex.measurable_im.comp (hX n)
  exact h1.complex_ofReal.add (h2.complex_ofReal.mul_const _)

end Limit


/-! ### Jointly measurable surrogates on `SmoothLocal × ℝ` -/

lemma smoothLocal_contDiff (u : SmoothLocal) : ContDiff ℝ ∞ u.toFun := by
  have := u.contDiffOn
  simpa [contDiffOn_univ] using this

/-- Evaluation on pairs `(u, x)`. -/
def ev0 (p : SmoothLocal × ℝ) : ℂ := p.1.toFun p.2

lemma continuous_ev0 : Continuous ev0 := by
  have h : Continuous (fun p : SmoothLocal × ℝ =>
      ((p.1.jet 0 : C(((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ), ℂ)),
        (⟨p.2, trivial⟩ : ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)))) :=
    ((SmoothField.continuous_jet 0).comp continuous_fst).prodMk
      (Continuous.subtype_mk continuous_snd _)
  have := continuous_eval.comp h
  refine this.congr fun p => ?_
  simp [SmoothField.jet, ev0]

lemma measurable_ev0 : Measurable ev0 := continuous_ev0.measurable

/-- A jointly measurable surrogate of the `x`-derivative. -/
noncomputable def dhat (H : SmoothLocal × ℝ → ℂ) (p : SmoothLocal × ℝ) : ℂ :=
  mlimC (fun n (q : SmoothLocal × ℝ) =>
    (((n : ℂ) + 1) * (H (q.1, q.2 + 1 / ((n : ℝ) + 1)) - H q))) p

lemma measurable_dhat {H : SmoothLocal × ℝ → ℂ} (hH : Measurable H) : Measurable (dhat H) := by
  refine measurable_mlimC _ fun n => ?_
  have h1 : Measurable (fun q : SmoothLocal × ℝ => H (q.1, q.2 + 1 / ((n : ℝ) + 1))) :=
    hH.comp (measurable_fst.prodMk (measurable_snd.add_const _))
  exact (h1.sub hH).const_mul _

lemma dhat_eq {H : SmoothLocal × ℝ → ℂ} {u : SmoothLocal} {x : ℝ}
    (hd : DifferentiableAt ℝ (fun y => H (u, y)) x) :
    dhat H (u, x) = deriv (fun y => H (u, y)) x := by
  refine mlimC_eq_of_tendsto ?_
  have h := (hasDerivAt_iff_tendsto_slope_zero.1 hd.hasDerivAt)
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp; positivity⟩
  have := h.comp ht
  refine this.congr fun n => ?_
  simp only [Function.comp, Complex.real_smul]
  push_cast
  simp

/-- Surrogate graded components: the recursion of `oneBasedOperator` with `dhat` for `deriv`. -/
noncomputable def ghat : ℕ → ℕ → SmoothLocal × ℝ → ℂ
  | 0, m, p => if m = 1 then conj (ev0 p) else 0
  | j + 1, m, p =>
    if m = 0 then 0
    else -(Complex.I / (m : ℂ)) * dhat (ghat j m) p + Complex.I * conj (ev0 p) * ghat j (m - 1) p
      - Complex.I * ev0 p * ghat j (m + 1) p

lemma measurable_ghat (j m : ℕ) : Measurable (ghat j m) := by
  induction j generalizing m with
  | zero =>
    by_cases hm : m = 1
    · simp only [ghat, hm, if_true]
      exact Complex.continuous_conj.measurable.comp measurable_ev0
    · simp only [ghat, hm, if_false]; exact measurable_const
  | succ j ih =>
    by_cases hm : m = 0
    · simp only [ghat, hm, if_true]; exact measurable_const
    · simp only [ghat, hm, if_false]
      have hc : Measurable fun p : SmoothLocal × ℝ => conj (ev0 p) :=
        Complex.continuous_conj.measurable.comp measurable_ev0
      exact (((measurable_const.mul (measurable_dhat (ih m))).add
        ((measurable_const.mul hc).mul (ih (m - 1)))).sub
        ((measurable_const.mul measurable_ev0).mul (ih (m + 1))))

lemma ghat_eq (u : SmoothLocal) (j : ℕ) :
    ∀ (m : ℕ) (x : ℝ), ghat j m (u, x) = gradedComponent j m u.toFun x := by
  have hu := smoothLocal_contDiff u
  induction j with
  | zero =>
    intro m x
    simp only [ghat, gradedComponent, gradedVector, oneBasedSeed, Function.iterate_zero, id, ev0]
  | succ j ih =>
    intro m x
    by_cases hm : m = 0
    · simp [ghat, gradedComponent, gradedVector, oneBasedOperator, Function.iterate_succ_apply', hm]
    · have hfun : (fun y => ghat j m (u, y)) = fun y => gradedComponent j m u.toFun y :=
        funext fun y => ih m y
      have hd : dhat (ghat j m) (u, x) = deriv (fun y => gradedComponent j m u.toFun y) x := by
        rw [dhat_eq, hfun]
        rw [hfun]
        exact ((Comparison.gradedComponent_contDiff hu j m).differentiable (by simp)) x
      have e1 : gradedComponent (j + 1) m u.toFun x =
          -(Complex.I / (m : ℂ)) * deriv (fun y => gradedComponent j m u.toFun y) x +
            Complex.I * conj (u.toFun x) * gradedComponent j (m - 1) u.toFun x
              - Complex.I * u.toFun x * gradedComponent j (m + 1) u.toFun x := by
        simp only [gradedComponent, gradedVector, Function.iterate_succ_apply', oneBasedOperator, hm,
          if_false]
      rw [e1]
      simp only [ghat, hm, if_false, hd, ev0, ih]

/-- Surrogate density. -/
noncomputable def rhohat (j : ℕ) (p : SmoothLocal × ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (j + 1), ‖ghat j m p‖ ^ 2

lemma measurable_rhohat (j : ℕ) : Measurable (rhohat j) :=
  Finset.measurable_sum _ fun m _ => ((measurable_ghat j m).norm).pow_const 2

lemma rhohat_eq (u : SmoothLocal) (j : ℕ) (x : ℝ) : rhohat j (u, x) = density j u.toFun x := by
  unfold rhohat density
  exact Finset.sum_congr rfl fun m _ => by rw [ghat_eq]

/-! ### Tonelli: measurability of the expected-cell integrands -/

/-- The weighted hierarchy density `∑' j, κ_j ρ_{2j}(u;x)` in `ℝ≥0∞`. -/
noncomputable def energyPhi (κ : ℕ → ℝ≥0∞) (u : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, κ j * ENNReal.ofReal (density j u x)

/-- `u ↦ ∫⁻ x, φ x * energyPhi κ u x ∂ν` is measurable on `SmoothLocal`, for every measurable weight `φ`
and every s-finite `ν`. -/
lemma measurable_Phi_integral {ν : Measure ℝ} [SFinite ν] {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (κ : ℕ → ℝ≥0∞) :
    Measurable (fun u : SmoothLocal => ∫⁻ x, φ x * energyPhi κ u.toFun x ∂ν) := by
  have h : (fun u : SmoothLocal => ∫⁻ x, φ x * energyPhi κ u.toFun x ∂ν) =
      fun u : SmoothLocal => ∫⁻ x, (φ x * ∑' j : ℕ, κ j * ENNReal.ofReal (rhohat j (u, x))) ∂ν := by
    funext u
    refine lintegral_congr fun x => ?_
    simp only [energyPhi, rhohat_eq]
  rw [h]
  refine Measurable.lintegral_prod_right' (f := fun q : SmoothLocal × ℝ => φ q.2 * ∑' j : ℕ,
      κ j * ENNReal.ofReal (rhohat j q)) ?_
  exact (hφ.comp measurable_snd).mul (Measurable.ennreal_tsum fun j =>
    measurable_const.mul ((measurable_rhohat j).ennreal_ofReal))

end NlsGge.InfiniteVolume.PositiveEnergy
