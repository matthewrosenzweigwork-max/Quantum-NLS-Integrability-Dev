/-
LLFP-Q5-008, CONDITIONAL on `LLFP-EXT-BIRKHOFF` through the conditional `LLFP-F0-006` and `LLFP-Q5-002` (support-only, not
rooted, no ledger credit): "Active-coordinate derivatives of an angle-independent transfer symbol" (source l.1180,
proof of `fld:prop:Haar`).  See `Q5008.NOTES.md`.

Base layer: the definitions and the directional-derivative computation.

* `LLFPTransferInBirkhoff L Φ ζ z = τ_ζ(Φ_L⁻¹ z)` (`transferInBirkhoff`): the transfer symbol in Birkhoff coordinates.
* `LLFPPartialZ f n z`, `LLFPPartialConjZ f n z`: the Wirtinger derivatives `∂_{z_n} f`, `∂_{\bar z_n} f` in the `n`-th
  Birkhoff coordinate, via the Fréchet derivative of `f` on `ℓ²(ℤ;ℂ)` (`∂_{z_n} = (∂_x - i ∂_y)/2`,
  `∂_{\bar z_n} = (∂_x + i ∂_y)/2`, `z_n = x + i y`).
* `LLFPPartialAction L Φ ζ n z = ∂_{I_n} τ_ζ` at the actions `I_m = |z_m|²` of `z`: the derivative at `s = 0` of
  `s ↦ τ_ζ(I + s e_n)` where `τ_ζ(I)` is the transfer symbol as a function of the ACTION SEQUENCE
  (`LLFPTransferOfActions`, Q5-002).
* `LLFPQ5008_dirDeriv`: for every direction `x ↦ z + x • single n a` (`a : ℂ`), `x ↦ τ_ζ(Φ_L⁻¹(z + x e_n a))` has derivative
  `2 Re(conj z_n * a) * ∂_{I_n} τ_ζ` at `0`; this is the angle independence (torus invariance, F0-017 / Q5-002)
  combined with the real chain rule for `I_n = |z_n|²`.
-/
import LiebLiniger.FixedPeriod.Conditional.Q5002Headline

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal

section Defs

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The transfer symbol in Birkhoff coordinates: `z ↦ τ_ζ(Φ_L⁻¹ z)`. -/
def LLFPTransferInBirkhoff (ζ : ℂ) (z : LLFPBirkhoffCoordinates) : ℂ :=
  transferSymbolSeries L ζ (LLFPBirkhoffPeriodMapInv L Φ z)

end Defs

/-- The Wirtinger derivative `∂_{z_n} f(z) = (D f(z)[e_n] - i D f(z)[i e_n]) / 2` (`z_n = x + i y`,
`∂_{z_n} = (∂_x - i ∂_y)/2`) of a function on the Birkhoff coordinates, `D = fderiv ℝ`. -/
def LLFPPartialZ (f : LLFPBirkhoffCoordinates → ℂ) (n : ℤ) (z : LLFPBirkhoffCoordinates) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z (lp.single 2 n (1 : ℂ)) - Complex.I * fderiv ℝ f z (lp.single 2 n Complex.I))

/-- The conjugate Wirtinger derivative `∂_{\bar z_n} f(z) = (D f(z)[e_n] + i D f(z)[i e_n]) / 2`. -/
def LLFPPartialConjZ (f : LLFPBirkhoffCoordinates → ℂ) (n : ℤ) (z : LLFPBirkhoffCoordinates) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z (lp.single 2 n (1 : ℂ)) + Complex.I * fderiv ℝ f z (lp.single 2 n Complex.I))

/-- `∂_{I_n} τ_ζ` at the actions `I_m = |z_m|²` of the Birkhoff point `z`: the derivative at `s = 0` of
`s ↦ τ_ζ(I + s e_n)`, `τ_ζ` as a function of the action sequence (`LLFPTransferOfActions`). -/
def LLFPPartialAction (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (ζ : ℂ) (n : ℤ)
    (z : LLFPBirkhoffCoordinates) : ℂ :=
  deriv (fun s : ℝ => LLFPTransferOfActions L Φ ζ
    (fun m : ℤ => ‖(z : ℤ → ℂ) m‖ ^ 2 + s * (((Pi.single n (1 : ℤ) : ℤ → ℤ) m : ℤ) : ℝ))) 0

section Core

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- `E_m = |z_{-m}|²`, so that `I^E_m = E_{-m} = |z_m|²`. -/
def LLFPActionsE (z : LLFPBirkhoffCoordinates) : ℤ → ℝ := fun m => ‖(z : ℤ → ℂ) (-m)‖ ^ 2

theorem LLFPActionShift_actionsE (z : LLFPBirkhoffCoordinates) (n : ℤ) (s : ℝ) :
    LLFPActionShift (LLFPActionsE z) (Pi.single n 1) s =
      fun m : ℤ => ‖(z : ℤ → ℂ) m‖ ^ 2 + s * (((Pi.single n (1 : ℤ) : ℤ → ℤ) m : ℤ) : ℝ) := by
  funext m
  simp [LLFPActionShift, LLFPActionsE]

/-- Bridge to Q5-002: `∂_{I_n} τ_ζ` at the actions of `z` is `LLFPTransferActionDerivative` at `E_m = |z_{-m}|²`. -/
theorem LLFPPartialAction_eq (ζ : ℂ) (n : ℤ) (z : LLFPBirkhoffCoordinates) :
    LLFPPartialAction L Φ ζ n z = LLFPTransferActionDerivative L Φ ζ (LLFPActionsE z) n := by
  unfold LLFPPartialAction LLFPTransferActionDerivative
  simp only [LLFPActionShift_actionsE]

/-- Existence of `∂_{I_n} τ_ζ` at the actions of `z` (Q5-002). -/
theorem LLFPPartialAction_hasDerivAt (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (n : ℤ)
    (z : LLFPBirkhoffCoordinates) (hn : (z : ℤ → ℂ) n ≠ 0) :
    HasDerivAt (fun s : ℝ => LLFPTransferOfActions L Φ ζ
      (fun m : ℤ => ‖(z : ℤ → ℂ) m‖ ^ 2 + s * (((Pi.single n (1 : ℤ) : ℤ → ℤ) m : ℤ) : ℝ)))
      (LLFPPartialAction L Φ ζ n z) 0 := by
  have hpos : 0 < LLFPActionsE z (-n) := by
    simp [LLFPActionsE, hn]
  have h := LLFPQ5002_shift_hasDerivAt L Φ hB ζ (LLFPActionsE z) n hpos
  simp only [LLFPActionShift_actionsE] at h
  rw [LLFPPartialAction_eq]
  exact h

/-- Torus invariance in coordinates: the transfer symbol of `Φ_L⁻¹ w` is its value as a function of the actions
`|w_m|²` of `w` (F0-017 + Q1-009 through Q5-002). -/
theorem LLFPTransferInBirkhoff_eq_ofActions (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ)
    (w : LLFPBirkhoffCoordinates) :
    LLFPTransferInBirkhoff L Φ ζ w = LLFPTransferOfActions L Φ ζ (fun m => ‖(w : ℤ → ℂ) m‖ ^ 2) := by
  unfold LLFPTransferInBirkhoff
  symm
  refine LLFPTransferOfActions_eq L Φ hB ζ _ _ (fun m => ?_)
  unfold LLFPBirkhoffAction
  rw [LLFPBirkhoffPeriodMapInv_right L Φ hB w]

/-- `τ_ζ` in Birkhoff coordinates is real-differentiable (BK1 `analytic_symm` through the conditional F0-006; Q1-008). -/
theorem LLFPTransferInBirkhoff_differentiable (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) :
    Differentiable ℝ (LLFPTransferInBirkhoff L Φ ζ) :=
  (LLFPTransferSymbol_differentiable L ζ).comp (LLFPBirkhoffPeriodMapInv_differentiable L Φ hB)

/-- The coordinates of `z + x e_n a`. -/
theorem LLFPPath_apply (z : LLFPBirkhoffCoordinates) (n : ℤ) (a : ℂ) (x : ℝ) (m : ℤ) :
    ((z + x • (lp.single 2 n a : lp (fun _ : ℤ => ℂ) 2) : LLFPBirkhoffCoordinates) : ℤ → ℂ) m =
      if m = n then (z : ℤ → ℂ) n + (x : ℂ) * a else (z : ℤ → ℂ) m := by
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply]
  by_cases h : m = n
  · subst h
    simp [Complex.real_smul]
  · simp [h]

/-- The change of the `n`-th action along `z + x e_n a`: `|z_n + x a|² - |z_n|² = 2 x Re(conj z_n a) + x² |a|²`. -/
theorem LLFPNormSq_shift (p a : ℂ) (x : ℝ) :
    ‖p + (x : ℂ) * a‖ ^ 2 - ‖p‖ ^ 2 =
      x * (2 * (starRingEnd ℂ p * a).re) + x ^ 2 * (a.re ^ 2 + a.im ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Angle independence + real chain rule**: for every direction `a ∈ ℂ` in the `n`-th coordinate, the derivative of
`x ↦ τ_ζ(Φ_L⁻¹(z + x e_n a))` at `0` is `2 Re(conj z_n a) · ∂_{I_n} τ_ζ`. -/
theorem LLFPQ5008_dirDeriv (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (z : LLFPBirkhoffCoordinates) (n : ℤ)
    (hn : (z : ℤ → ℂ) n ≠ 0) (a : ℂ) :
    HasDerivAt (fun x : ℝ => LLFPTransferInBirkhoff L Φ ζ
        (z + x • (lp.single 2 n a : lp (fun _ : ℤ => ℂ) 2)))
      (((2 * (starRingEnd ℂ ((z : ℤ → ℂ) n) * a).re : ℝ) : ℂ) * LLFPPartialAction L Φ ζ n z) 0 := by
  -- the action shift as a function of `x`
  set s : ℝ → ℝ := fun x => ‖(z : ℤ → ℂ) n + (x : ℂ) * a‖ ^ 2 - ‖(z : ℤ → ℂ) n‖ ^ 2 with hs
  have hs_eq : s = fun x => x * (2 * (starRingEnd ℂ ((z : ℤ → ℂ) n) * a).re) + x ^ 2 * (a.re ^ 2 + a.im ^ 2) := by
    funext x
    exact LLFPNormSq_shift _ a x
  have hs0 : s 0 = 0 := by simp [hs]
  have hs' : HasDerivAt s (2 * (starRingEnd ℂ ((z : ℤ → ℂ) n) * a).re) 0 := by
    rw [hs_eq]
    have h1 := (hasDerivAt_id (0 : ℝ)).mul_const (2 * (starRingEnd ℂ ((z : ℤ → ℂ) n) * a).re)
    have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (a.re ^ 2 + a.im ^ 2)
    have h3 := h1.add h2
    refine h3.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · simp
    · exact Filter.Eventually.of_forall fun x => by simp
  -- the transfer symbol along the path is the action function evaluated at the shifted actions
  have hpath : ∀ x : ℝ, LLFPTransferInBirkhoff L Φ ζ (z + x • (lp.single 2 n a : lp (fun _ : ℤ => ℂ) 2)) =
      LLFPTransferOfActions L Φ ζ
        (fun m : ℤ => ‖(z : ℤ → ℂ) m‖ ^ 2 + s x * (((Pi.single n (1 : ℤ) : ℤ → ℤ) m : ℤ) : ℝ)) := by
    intro x
    rw [LLFPTransferInBirkhoff_eq_ofActions L Φ hB]
    congr 1
    funext m
    rw [LLFPPath_apply]
    by_cases h : m = n
    · subst h
      simp [hs]
    · simp [h]
  have hfun : (fun x : ℝ => LLFPTransferInBirkhoff L Φ ζ
        (z + x • (lp.single 2 n a : lp (fun _ : ℤ => ℂ) 2))) =
      (fun t : ℝ => LLFPTransferOfActions L Φ ζ
        (fun m : ℤ => ‖(z : ℤ → ℂ) m‖ ^ 2 + t * (((Pi.single n (1 : ℤ) : ℤ → ℤ) m : ℤ) : ℝ))) ∘ s := by
    funext x
    exact hpath x
  rw [hfun]
  have hg := LLFPPartialAction_hasDerivAt L Φ hB ζ n z hn
  rw [← hs0] at hg
  have := hg.scomp 0 hs'
  simpa [Algebra.smul_def, Complex.real_smul] using this

end Core

end LiebLiniger.FixedPeriod.Conditional
