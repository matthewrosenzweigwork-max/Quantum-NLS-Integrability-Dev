/-
LLFP-Q5-008, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (support-only, not rooted, no ledger credit): headline.
See `Q5008Base.lean` for the definitions and `Q5008.NOTES.md` for the reading of the statement.

Source l.1180: "for each active coordinate, `∂_{z_n} τ_ζ = \bar z_n ∂_{I_n} τ_ζ` and `∂_{\bar z_n} τ_ζ = z_n ∂_{I_n} τ_ζ`".
Proof (record skeleton): restrict to the `n`-th Birkhoff coordinate with the others fixed; angle independence of `τ_ζ`
(torus invariance, F0-017 + Q1-009, through Q5-002) removes the angular derivative; the real chain rule for
`I_n = z_n \bar z_n` (`D(I_n)[a] = 2 Re(\bar z_n a)`, `LLFPQ5008_dirDeriv`) gives `D τ[e_n a] = 2 Re(\bar z_n a) ∂_{I_n} τ`; the two
Wirtinger combinations `(Dτ[e_n] ∓ i Dτ[i e_n])/2` follow.
-/
import LiebLiniger.FixedPeriod.Conditional.Q5008Base

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The Fréchet derivative of `τ_ζ ∘ Φ_L⁻¹` in the direction `e_n a` is `2 Re(conj z_n a) ∂_{I_n} τ_ζ`. -/
theorem LLFPQ5008_fderiv_single (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (z : LLFPBirkhoffCoordinates) (n : ℤ)
    (hn : (z : ℤ → ℂ) n ≠ 0) (a : ℂ) :
    fderiv ℝ (LLFPTransferInBirkhoff L Φ ζ) z (lp.single 2 n a) =
      ((2 * (starRingEnd ℂ ((z : ℤ → ℂ) n) * a).re : ℝ) : ℂ) * LLFPPartialAction L Φ ζ n z := by
  have hd := (LLFPTransferInBirkhoff_differentiable L Φ hB ζ z).hasFDerivAt
  have hpath : HasDerivAt (fun x : ℝ => z + x • (lp.single 2 n a : lp (fun _ : ℤ => ℂ) 2))
      (lp.single 2 n a : lp (fun _ : ℤ => ℂ) 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (lp.single 2 n a : lp (fun _ : ℤ => ℂ) 2)).const_add z
  have hl : HasFDerivAt (LLFPTransferInBirkhoff L Φ ζ) (fderiv ℝ (LLFPTransferInBirkhoff L Φ ζ) z)
      (z + (0 : ℝ) • (lp.single 2 n a : lp (fun _ : ℤ => ℂ) 2)) := by simpa using hd
  have hc : HasDerivAt (fun x : ℝ => LLFPTransferInBirkhoff L Φ ζ
      (z + x • (lp.single 2 n a : lp (fun _ : ℤ => ℂ) 2)))
      (fderiv ℝ (LLFPTransferInBirkhoff L Φ ζ) z (lp.single 2 n a)) 0 :=
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (l := LLFPTransferInBirkhoff L Φ ζ)
      (l' := fderiv ℝ (LLFPTransferInBirkhoff L Φ ζ) z) (f := fun x : ℝ => z + x • (lp.single 2 n a : lp (fun _ : ℤ => ℂ) 2))
      (0 : ℝ) hl hpath
  exact hc.unique (LLFPQ5008_dirDeriv L Φ hB ζ z n hn a)

/-- **LLFP-Q5-008 (headline, CONDITIONAL on `LLFP-EXT-BIRKHOFF`).**  At a Birkhoff point `z` with `I_n = |z_n|² > 0`, the
transfer symbol `τ_ζ ∘ Φ_L⁻¹` in Birkhoff coordinates satisfies `∂_{z_n} τ_ζ = conj(z_n) ∂_{I_n} τ_ζ` and
`∂_{\bar z_n} τ_ζ = z_n ∂_{I_n} τ_ζ`. -/
theorem LLFPQ5008_conditional (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (z : LLFPBirkhoffCoordinates) (n : ℤ)
    (hn : (z : ℤ → ℂ) n ≠ 0) :
    LLFPPartialZ (LLFPTransferInBirkhoff L Φ ζ) n z = star ((z : ℤ → ℂ) n) * LLFPPartialAction L Φ ζ n z ∧
    LLFPPartialConjZ (LLFPTransferInBirkhoff L Φ ζ) n z = (z : ℤ → ℂ) n * LLFPPartialAction L Φ ζ n z := by
  have h1 := LLFPQ5008_fderiv_single L Φ hB ζ z n hn 1
  have h2 := LLFPQ5008_fderiv_single L Φ hB ζ z n hn Complex.I
  have hre1 : (starRingEnd ℂ ((z : ℤ → ℂ) n) * 1).re = ((z : ℤ → ℂ) n).re := by simp
  have hre2 : (starRingEnd ℂ ((z : ℤ → ℂ) n) * Complex.I).re = ((z : ℤ → ℂ) n).im := by simp
  rw [hre1] at h1
  rw [hre2] at h2
  have hstar : star ((z : ℤ → ℂ) n) = (((z : ℤ → ℂ) n).re : ℂ) - (((z : ℤ → ℂ) n).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hzn : (z : ℤ → ℂ) n = (((z : ℤ → ℂ) n).re : ℂ) + (((z : ℤ → ℂ) n).im : ℂ) * Complex.I :=
    (Complex.re_add_im _).symm
  unfold LLFPPartialZ LLFPPartialConjZ
  rw [h1, h2, hstar]
  push_cast
  constructor
  · ring_nf
    try simp only [Complex.I_sq]
    try ring
  · conv_rhs => rw [hzn]
    ring_nf
    try simp only [Complex.I_sq]
    try ring

/-- The two real coordinate partials: the derivatives of `τ_ζ ∘ Φ_L⁻¹` along `x ↦ z_n + x` and `x ↦ z_n + i x` (others fixed)
are `2 Re z_n ∂_{I_n} τ_ζ` and `2 Im z_n ∂_{I_n} τ_ζ`; the Wirtinger derivatives are their combinations. -/
theorem LLFPQ5008_realPartials (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (z : LLFPBirkhoffCoordinates) (n : ℤ)
    (hn : (z : ℤ → ℂ) n ≠ 0) :
    fderiv ℝ (LLFPTransferInBirkhoff L Φ ζ) z (lp.single 2 n (1 : ℂ)) =
        ((2 * ((z : ℤ → ℂ) n).re : ℝ) : ℂ) * LLFPPartialAction L Φ ζ n z ∧
    fderiv ℝ (LLFPTransferInBirkhoff L Φ ζ) z (lp.single 2 n Complex.I) =
        ((2 * ((z : ℤ → ℂ) n).im : ℝ) : ℂ) * LLFPPartialAction L Φ ζ n z := by
  refine ⟨?_, ?_⟩
  · rw [LLFPQ5008_fderiv_single L Φ hB ζ z n hn 1]; simp
  · rw [LLFPQ5008_fderiv_single L Φ hB ζ z n hn Complex.I]; simp

end Headline

/-! ### The polar (radial) reading of `∂_{I_n}` -/

section Polar

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The radial polar path in the `n`-th coordinate: `z_n ↦ sqrt(|z_n|² + s)/|z_n| · z_n` (modulus changed so that
`I_n ↦ I_n + s`, phase of `z_n` and all other coordinates fixed). -/
def LLFPRadialPath (z : LLFPBirkhoffCoordinates) (n : ℤ) (s : ℝ) : LLFPBirkhoffCoordinates :=
  z + lp.single 2 n
    ((((Real.sqrt (‖(z : ℤ → ℂ) n‖ ^ 2 + s) / ‖(z : ℤ → ℂ) n‖ : ℝ) : ℂ) * (z : ℤ → ℂ) n) - (z : ℤ → ℂ) n)

/-- `∂_{I_n} f (z)` in polar coordinates `(I_n, θ_n)`: the derivative of `f` along the radial path (angle `θ_n` fixed). -/
def LLFPRadialPartial (f : LLFPBirkhoffCoordinates → ℂ) (n : ℤ) (z : LLFPBirkhoffCoordinates) : ℂ :=
  deriv (fun s : ℝ => f (LLFPRadialPath z n s)) 0

theorem LLFPRadialPath_apply (z : LLFPBirkhoffCoordinates) (n : ℤ) (s : ℝ) (m : ℤ) :
    ((LLFPRadialPath z n s : LLFPBirkhoffCoordinates) : ℤ → ℂ) m =
      if m = n then ((Real.sqrt (‖(z : ℤ → ℂ) n‖ ^ 2 + s) / ‖(z : ℤ → ℂ) n‖ : ℝ) : ℂ) * (z : ℤ → ℂ) n
      else (z : ℤ → ℂ) m := by
  unfold LLFPRadialPath
  rw [lp.coeFn_add, Pi.add_apply, lp.single_apply]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

/-- In polar coordinates the derivative in `I_n` at fixed angle is the action-sequence derivative of the (angle
independent) transfer symbol. -/
theorem LLFPQ5008_polar (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (z : LLFPBirkhoffCoordinates) (n : ℤ)
    (hn : (z : ℤ → ℂ) n ≠ 0) :
    HasDerivAt (fun s : ℝ => LLFPTransferInBirkhoff L Φ ζ (LLFPRadialPath z n s))
      (LLFPPartialAction L Φ ζ n z) 0 ∧
    LLFPRadialPartial (LLFPTransferInBirkhoff L Φ ζ) n z = LLFPPartialAction L Φ ζ n z := by
  have hr : 0 < ‖(z : ℤ → ℂ) n‖ := norm_pos_iff.2 hn
  have hd : HasDerivAt (fun s : ℝ => LLFPTransferInBirkhoff L Φ ζ (LLFPRadialPath z n s))
      (LLFPPartialAction L Φ ζ n z) 0 := by
    refine (LLFPPartialAction_hasDerivAt L Φ hB ζ n z hn).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ s in nhds (0 : ℝ), 0 < ‖(z : ℤ → ℂ) n‖ ^ 2 + s := by
      have hc : Continuous fun s : ℝ => ‖(z : ℤ → ℂ) n‖ ^ 2 + s := by fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using pow_pos hr 2))
    filter_upwards [hev] with s hs
    rw [LLFPTransferInBirkhoff_eq_ofActions L Φ hB]
    congr 1
    funext m
    rw [LLFPRadialPath_apply]
    by_cases h : m = n
    · subst h
      simp only [ite_true, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_pow, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hr.le), div_pow, Real.sq_sqrt hs.le]
      simp only [Pi.single_eq_same, Int.cast_one, mul_one]
      field_simp
    · simp [h]
  exact ⟨hd, hd.deriv⟩

end Polar

end LiebLiniger.FixedPeriod.Conditional
