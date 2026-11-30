import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariational

/-!
# Periodic variational identity for the hierarchy charges (hard-chain, round 82)

`periodic_variational_identity`: for smooth `L`-periodic `u, φ` (`L > 0`),
`d/dε|₀ Q_{2j,L}(u + εφ) = 2 Re ∫_0^L φ̄ (i P_j(u))`, i.e. `δQ_{2j,L}(u)[φ] = 2 Re ∫_0^L φ̄ (i P_j u)`.

Route: the certified IN-HIERARCHY-GENERATOR clause-(1) route (`GeneratorsVariational*`), with compact support replaced by
periodic boundary cancellation:
* `periodCharge = ∫_0^L riccatiDensity` for smooth periodic fields (`periodCharge_eq_riccati`, IN-JACOBI);
* differentiation under `∫_0^L` (`hasDerivAt_integral_eval`);
* the pointwise first variation (`eval_δv_Fc`) and the total-derivative remainder `G = eval(Vv) (Gv (2j+1))`, which is
  now `L`-periodic in `t` (jets of periodic fields are periodic), so the boundary term `κ(G(L) − G(0))` vanishes.
New file; the integrated IN-HIERARCHY-GENERATOR files are not edited.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial NlsGge.Hierarchy.Positive
open scoped ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy

theorem iteratedDeriv_periodic {f : ℝ → ℂ} {L : ℝ} (hp : Function.Periodic f L) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) L := by
  intro x
  have h := congrFun (iteratedDeriv_comp_add_const k f L) x
  have e : (fun z => f (z + L)) = f := funext hp
  rw [e] at h
  exact h.symm

theorem jets_periodic {f : ℝ → ℂ} {L : ℝ} (hp : Function.Periodic f L) (x : ℝ) :
    jets f (cf f) (x + L) = jets f (cf f) x := by
  have hc : Function.Periodic (cf f) L := fun y => by simp [cf, hp y]
  funext w
  rcases w with ⟨k, b⟩
  cases b
  · simp only [jets, Bool.false_eq_true, ↓reduceIte]; exact iteratedDeriv_periodic hp k x
  · simp only [jets, ↓reduceIte]; exact iteratedDeriv_periodic hc k x

theorem Vv_periodic {u φ : ℝ → ℂ} {L : ℝ} (hpu : Function.Periodic u L) (hpφ : Function.Periodic φ L)
    (ε x : ℝ) : Vv u φ ε (x + L) = Vv u φ ε x := by
  funext v
  simp only [Vv, jets_periodic hpu, jets_periodic hpφ]

/-- the integrated first variation with periodic boundary cancellation -/
theorem integral_deriv_value_periodic {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (j : ℕ)
    {L : ℝ} (hpu : Function.Periodic u L) (hpφ : Function.Periodic φ L) :
    ∫ t in (0 : ℝ)..L, (eval (Vv u φ 0 t) (δv (ιR (Fc j)))).re =
      2 * (∫ t in (0 : ℝ)..L, conj (φ t) * (Complex.I * hiGenerator j u t)).re := by
  set κ : ℂ := (-1 : ℂ) ^ (j + 1) * (2 * Complex.I) ^ (2 * j + 1) with hκ
  set z : ℝ → ℂ := fun t => conj (φ t) * (Complex.I * hiGenerator j u t) with hz
  set g : ℝ → ℂ := fun t => eval (Vv u φ 0 t) (Gv (2 * j + 1)) with hg
  have hpt : ∀ t, (eval (Vv u φ 0 t) (δv (ιR (Fc j)))).re =
      2 * (z t).re - (κ * eval (Vv u φ 0 t) (D2 (Gv (2 * j + 1)))).re := by
    intro t
    rw [eval_δv_Fc hu j t, Complex.sub_re, Complex.add_re, Complex.conj_re]
    ring
  have hzc : Continuous z :=
    (Complex.continuous_conj.comp hφ.continuous).mul (continuous_const.mul (continuous_hiGenerator hu j))
  have hgc : Continuous (fun t => (κ * eval (Vv u φ 0 t) (D2 (Gv (2 * j + 1)))).re) :=
    Complex.continuous_re.comp (continuous_const.mul (continuous_Vv_slice hu hφ _ 0))
  simp_rw [hpt]
  have hi1 : IntervalIntegrable (fun t => 2 * (z t).re) volume 0 L :=
    (continuous_const.mul (Complex.continuous_re.comp hzc)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_sub hi1 (hgc.intervalIntegrable 0 L), intervalIntegral.integral_const_mul]
  have hre : ∫ t in (0 : ℝ)..L, (z t).re = (∫ t in (0 : ℝ)..L, z t).re := by
    have := intervalIntegral.intervalIntegral_re (μ := volume) (a := 0) (b := L) (hzc.intervalIntegrable 0 L)
    simpa using this
  have hftc : ∫ t in (0 : ℝ)..L, (κ * eval (Vv u φ 0 t) (D2 (Gv (2 * j + 1)))).re =
      (κ * g L).re - (κ * g 0).re := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (κ * g t).re) (fun t _ => ?_)
      (hgc.intervalIntegrable _ _)
    exact hasDerivAt_re ((hasDerivAt_x hu hφ 0 t (Gv (2 * j + 1))).const_mul κ)
  have hper : g L = g 0 := by
    simp only [hg]
    rw [show (L : ℝ) = 0 + L by ring, Vv_periodic hpu hpφ]
  rw [hre, hftc, hper]
  simp

/-- the period charge is the period integral of the Riccati density -/
theorem periodCharge_eq_integral_riccatiDensity (j : ℕ) {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f L) :
    NlsGge.Hierarchy.Positive.periodCharge j L f = ∫ x in (0 : ℝ)..L, riccatiDensity j f x := by
  have h := NlsGge.Hierarchy.Positive.periodCharge_eq_riccati (j := j) hL hf hp
  have hc : Continuous (fun x => (-1 : ℂ) ^ (j + 1) * (f x * riccatiCoefficient f (2 * j + 1) x)) := by
    have e : (fun x => (-1 : ℂ) ^ (j + 1) * (f x * riccatiCoefficient f (2 * j + 1) x)) =
        fun x => f x * conj (seedIterate f (2 * j) 0 x) := funext (riccati_integrand_eq_seed hf j)
    rw [e]
    exact continuous_riccati_integrand hf j
  have hre := intervalIntegral.intervalIntegral_re (μ := volume) (a := 0) (b := L) (hc.intervalIntegrable 0 L)
  rw [← intervalIntegral.integral_const_mul] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [h2]
  convert hre.symm using 1
  exact intervalIntegral.integral_congr fun x _ => rfl

/-- **periodic variational identity**: `δQ_{2j,L}(u)[φ] = 2 Re ∫_0^L φ̄ (i P_j u)` -/
theorem periodic_variational_identity (j : ℕ) {L : ℝ} (hL : 0 < L) {u φ : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (hpu : Function.Periodic u L) (hpφ : Function.Periodic φ L) :
    HasDerivAt (fun ε : ℝ => NlsGge.Hierarchy.Positive.periodCharge j L (fun x => u x + (ε : ℂ) * φ x))
      (2 * (∫ x in (0 : ℝ)..L, conj (φ x) * (Complex.I * hiGenerator j u x)).re) 0 := by
  have e1 : (fun ε : ℝ => NlsGge.Hierarchy.Positive.periodCharge j L (fun x => u x + (ε : ℂ) * φ x)) =
      fun ε : ℝ => ∫ t in (0 : ℝ)..L, (eval (Vv u φ ε t) (ιR (Fc j))).re := by
    funext ε
    have hv : ContDiff ℝ ∞ (vary u φ ε) := hu.add (contDiff_const.mul hφ)
    have hpv : Function.Periodic (vary u φ ε) L := fun x => by simp [vary, hpu x, hpφ x]
    rw [show (fun x => u x + (ε : ℂ) * φ x) = vary u φ ε from rfl,
      periodCharge_eq_integral_riccatiDensity j hL hv hpv]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [riccatiDensity_eq_eval, eval_vary hu hφ]
  rw [e1, ← integral_deriv_value_periodic hu hφ j hpu hpφ]
  exact hasDerivAt_integral_eval hu hφ 0 L _

end NlsGge.InfiniteVolume.Hierarchy
