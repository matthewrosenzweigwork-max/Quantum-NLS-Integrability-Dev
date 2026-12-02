/-
LLFP-Q5-009, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (support-only, not rooted, no ledger credit): the coordinate brackets.

Source l.1176-1182 (proof of `fld:prop:Haar`): "Canonicity and the angle-independence of `tau_zeta` give
`{tau_zeta, F_ell}(u) = i h_ell(zeta) F_ell(u)`. Indeed, for each active coordinate, `d_{z_n} tau_zeta = conj z_n d_{I_n} tau_zeta`
and `d_{conj z_n} tau_zeta = z_n d_{I_n} tau_zeta`; insertion in (Poisson) proves the displayed identity."

This module is the "insertion in (Poisson)" for ONE Birkhoff coordinate:

* `LLFPQ5009_fderiv_single`: `D(tau o Phi_L^{-1})(z)[e_n a] = 2 Re(conj z_n a) d_{I_n} tau_zeta` for EVERY `z` (also `z_n = 0`,
  where both sides vanish by evenness in the angle; Q5-008 treats `z_n != 0`).
* `LLFPQ5009_fderiv_map_gradRe/_gradIm`: `D Phi_L(u)[i grad Re z_n] = i e_n`, `D Phi_L(u)[i grad Im z_n] = -e_n`
  (canonicity: BK3 `{z_j, z_n} = 0`, `{z_j, conj z_n} = -i delta_jn`, via the F0-006 period transport).
* `LLFPQ5009_poisson_coord`: `{tau_zeta, z_n}(u) = i d_{I_n} tau_zeta * z_n(u)`.
* `LLFPQ5009_poisson_coord_conj`: `{tau_zeta, conj z_n}(u) = -i d_{I_n} tau_zeta * conj z_n(u)`.
-/
import LiebLiniger.FixedPeriod.Conditional.Q5009Bracket
import LiebLiniger.FixedPeriod.Conditional.F0015Rotation
import LiebLiniger.FixedPeriod.Conditional.Q5008NonVacuity
import LiebLiniger.FixedPeriod.Conditional.Q5006Character

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Conditional.F0015
open LiebLiniger.FixedPeriod.Conditional.Q5009
open scoped ComplexConjugate ENNReal

section Single

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`D(tau o Phi_L^{-1})(z)[e_n a] = 2 Re(conj z_n a) d_{I_n} tau`, with no positivity hypothesis.**  For `z_n != 0`
this is `LLFPQ5008_fderiv_single`.  For `z_n = 0` the right-hand side is `0`; the left-hand side vanishes because the transfer
symbol is a function of the actions (angle independence), so `x ↦ tau(z + x e_n a)` is even at a differentiable point. -/
theorem LLFPQ5009_fderiv_single (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (z : LLFPBirkhoffCoordinates) (n : ℤ)
    (a : ℂ) :
    fderiv ℝ (LLFPTransferInBirkhoff L Φ ζ) z (lp.single 2 n a) =
      ((2 * (starRingEnd ℂ ((z : ℤ → ℂ) n) * a).re : ℝ) : ℂ) * LLFPPartialAction L Φ ζ n z := by
  by_cases hn : (z : ℤ → ℂ) n = 0
  · have hrhs : ((2 * (starRingEnd ℂ ((z : ℤ → ℂ) n) * a).re : ℝ) : ℂ) * LLFPPartialAction L Φ ζ n z = 0 := by
      simp [hn]
    rw [hrhs]
    set s : lp (fun _ : ℤ => ℂ) 2 := lp.single 2 n a with hs
    have hd := (LLFPTransferInBirkhoff_differentiable L Φ hB ζ z).hasFDerivAt
    have hpath : HasDerivAt (fun x : ℝ => z + x • s) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add z
    have hl : HasFDerivAt (LLFPTransferInBirkhoff L Φ ζ) (fderiv ℝ (LLFPTransferInBirkhoff L Φ ζ) z)
        (z + (0 : ℝ) • s) := by simpa using hd
    have hc : HasDerivAt (fun x : ℝ => LLFPTransferInBirkhoff L Φ ζ (z + x • s))
        (fderiv ℝ (LLFPTransferInBirkhoff L Φ ζ) z s) 0 :=
      HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (l := LLFPTransferInBirkhoff L Φ ζ)
        (l' := fderiv ℝ (LLFPTransferInBirkhoff L Φ ζ) z) (f := fun x : ℝ => z + x • s) (0 : ℝ) hl hpath
    have heven : ∀ x : ℝ, LLFPTransferInBirkhoff L Φ ζ (z + (-x) • s) =
        LLFPTransferInBirkhoff L Φ ζ (z + x • s) := by
      intro x
      rw [LLFPTransferInBirkhoff_eq_ofActions L Φ hB ζ, LLFPTransferInBirkhoff_eq_ofActions L Φ hB ζ]
      congr 1
      funext m
      rw [hs, LLFPPath_apply, LLFPPath_apply]
      by_cases hm : m = n
      · subst hm
        simp [hn]
      · simp [hm]
    have hneg : HasDerivAt (fun x : ℝ => LLFPTransferInBirkhoff L Φ ζ (z + (-x) • s))
        ((-1 : ℝ) • fderiv ℝ (LLFPTransferInBirkhoff L Φ ζ) z s) 0 := by
      have hc' : HasDerivAt (fun x : ℝ => LLFPTransferInBirkhoff L Φ ζ (z + x • s))
          (fderiv ℝ (LLFPTransferInBirkhoff L Φ ζ) z s) (-(0 : ℝ)) := by simpa using hc
      exact hc'.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have hfun : (fun x : ℝ => LLFPTransferInBirkhoff L Φ ζ (z + (-x) • s)) =
        fun x : ℝ => LLFPTransferInBirkhoff L Φ ζ (z + x • s) := funext heven
    rw [hfun] at hneg
    have := hc.unique hneg
    simp only [neg_smul, one_smul] at this
    linear_combination (1 / 2 : ℂ) * this
  · exact LLFPQ5008_fderiv_single L Φ hB ζ z n hn a

end Single

section Vec

variable (L : ℝ) [Fact (0 < L)] {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

/-- Canonicity in vector form: `D Phi_L(u)[i grad Re z_n] = i e_n` and `D Phi_L(u)[i grad Im z_n] = -e_n`.  Uses BK3
(`{z_j, z_n} = 0`, `{z_j, conj z_n} = -i delta_jn`) through the F0-006 period transport. -/
theorem LLFPQ5009_fderiv_map_grad (hC : LLFPBirkhoffCanonicalMap Φ) (n : ℤ) (u : LLFPPeriodPhysicalL2 L) :
    fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) u
        (Complex.I • q4001RealGradientRe (volume : Measure (AddCircle L)) (birkhoffCoord L Φ n) u) =
      lp.single 2 n Complex.I ∧
    fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) u
        (Complex.I • q4001RealGradientIm (volume : Measure (AddCircle L)) (birkhoffCoord L Φ n) u) =
      lp.single 2 n (-1 : ℂ) := by
  have hd : ∀ j : ℤ, HasFDerivAt (birkhoffCoord L Φ j)
      (((LLFPCond_aux_F6_coord j).restrictScalars ℝ).comp (fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) u)) u :=
    fun j => ((LLFPCond_aux_F6_coord j).restrictScalars ℝ).hasFDerivAt.comp u
      (differentiableAt_map L hC u).hasFDerivAt
  have key : ∀ j : ℤ,
      fderiv ℝ (birkhoffCoord L Φ j) u
          (Complex.I • q4001RealGradientRe (volume : Measure (AddCircle L)) (birkhoffCoord L Φ n) u) =
        -(if j = n then -Complex.I else 0) ∧
      fderiv ℝ (birkhoffCoord L Φ j) u
          (Complex.I • q4001RealGradientIm (volume : Measure (AddCircle L)) (birkhoffCoord L Φ n) u) =
        -(Complex.I * (if j = n then -Complex.I else 0)) := by
    intro j
    obtain ⟨h1, h2⟩ := brackets_coord L hC j n u
    exact LLFPCond_aux_Q5009_fderiv_split (volume : Measure (AddCircle L)) (birkhoffCoord L Φ n)
      (birkhoffCoord L Φ j) u (differentiableAt_coord L hC n u) _ h1 h2
  constructor
  · apply lp.ext
    funext j
    have h := (key j).1
    rw [(hd j).fderiv] at h
    simp only [ContinuousLinearMap.comp_apply] at h
    change (fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) u _ : ℤ → ℂ) j = _ at h
    rw [h]
    by_cases hj : j = n
    · subst hj; simp
    · simp [hj]
  · apply lp.ext
    funext j
    have h := (key j).2
    rw [(hd j).fderiv] at h
    simp only [ContinuousLinearMap.comp_apply] at h
    change (fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) u _ : ℤ → ℂ) j = _ at h
    rw [h]
    by_cases hj : j = n
    · subst hj; simp
    · simp [hj]

end Vec

section Coord

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- `tau_zeta = (tau_zeta o Phi_L^{-1}) o Phi_L` (the inverse is a two-sided inverse, conditional F0-006). -/
theorem LLFPQ5009_tau_eq (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) :
    transferSymbolSeries L ζ = fun v => LLFPTransferInBirkhoff L Φ ζ (LLFPBirkhoffPeriodMap L Φ v) := by
  funext v
  unfold LLFPTransferInBirkhoff
  rw [LLFPBirkhoffPeriodMapInv_left L Φ hB v]

/-- Chain rule: `D tau (u) = D(tau o Phi_L^{-1})(Phi_L u) o D Phi_L(u)`. -/
theorem LLFPQ5009_fderiv_tau (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (u : LLFPPeriodPhysicalL2 L) :
    fderiv ℝ (transferSymbolSeries L ζ) u =
      (fderiv ℝ (LLFPTransferInBirkhoff L Φ ζ) (LLFPBirkhoffPeriodMap L Φ u)).comp
        (fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) u) := by
  rw [LLFPQ5009_tau_eq L Φ hB ζ]
  exact fderiv_comp u ((LLFPTransferInBirkhoff_differentiable L Φ hB ζ) _)
    (differentiableAt_map L hB.toCanonicalMap u)

/-- `Dtau(u)[i grad Re z_n] = 2 Im z_n d_{I_n} tau` and `Dtau(u)[i grad Im z_n] = -2 Re z_n d_{I_n} tau`. -/
theorem LLFPQ5009_fderiv_tau_grad (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (n : ℤ) (u : LLFPPeriodPhysicalL2 L) :
    fderiv ℝ (transferSymbolSeries L ζ) u
        (Complex.I • q4001RealGradientRe (volume : Measure (AddCircle L)) (birkhoffCoord L Φ n) u) =
      ((2 * (birkhoffCoord L Φ n u).im : ℝ) : ℂ) *
        LLFPPartialAction L Φ ζ n (LLFPBirkhoffPeriodMap L Φ u) ∧
    fderiv ℝ (transferSymbolSeries L ζ) u
        (Complex.I • q4001RealGradientIm (volume : Measure (AddCircle L)) (birkhoffCoord L Φ n) u) =
      ((-(2 * (birkhoffCoord L Φ n u).re) : ℝ) : ℂ) *
        LLFPPartialAction L Φ ζ n (LLFPBirkhoffPeriodMap L Φ u) := by
  obtain ⟨h1, h2⟩ := LLFPQ5009_fderiv_map_grad L hB.toCanonicalMap n u
  rw [LLFPQ5009_fderiv_tau L Φ hB ζ u]
  simp only [ContinuousLinearMap.comp_apply]
  rw [h1, h2, LLFPQ5009_fderiv_single L Φ hB ζ _ n, LLFPQ5009_fderiv_single L Φ hB ζ _ n]
  have e1 : (starRingEnd ℂ ((LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n) * Complex.I).re =
      (birkhoffCoord L Φ n u).im := by simp [birkhoffCoord]
  have e2 : (starRingEnd ℂ ((LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n) * (-1 : ℂ)).re =
      -(birkhoffCoord L Φ n u).re := by simp [birkhoffCoord]
  rw [e1, e2]
  exact ⟨rfl, by congr 2; ring⟩

/-- **`{tau_zeta, z_n}(u) = i d_{I_n} tau_zeta * z_n(u)`.** -/
theorem LLFPQ5009_poisson_coord (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (n : ℤ) (u : LLFPPeriodPhysicalL2 L) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ)
        (birkhoffCoord L Φ n) u =
      (Complex.I * LLFPPartialAction L Φ ζ n (LLFPBirkhoffPeriodMap L Φ u)) * birkhoffCoord L Φ n u := by
  obtain ⟨h1, h2⟩ := LLFPQ5009_fderiv_tau_grad L Φ hB ζ n u
  unfold q4001CanonicalRealPoisson
  rw [h1, h2]
  have hz : birkhoffCoord L Φ n u = ((birkhoffCoord L Φ n u).re : ℂ) + ((birkhoffCoord L Φ n u).im : ℂ) * Complex.I :=
    (Complex.re_add_im _).symm
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  conv_rhs => rw [hz]
  linear_combination (-(birkhoffCoord L Φ n u).im : ℂ) * LLFPPartialAction L Φ ζ n (LLFPBirkhoffPeriodMap L Φ u) * hI

/-- **`{tau_zeta, conj z_n}(u) = -i d_{I_n} tau_zeta * conj z_n(u)`.** -/
theorem LLFPQ5009_poisson_coord_conj (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (n : ℤ)
    (u : LLFPPeriodPhysicalL2 L) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ)
        (fun v => starRingEnd ℂ (birkhoffCoord L Φ n v)) u =
      (-Complex.I * LLFPPartialAction L Φ ζ n (LLFPBirkhoffPeriodMap L Φ u)) *
        starRingEnd ℂ (birkhoffCoord L Φ n u) := by
  obtain ⟨h1, h2⟩ := LLFPQ5009_fderiv_tau_grad L Φ hB ζ n u
  have hz := differentiableAt_coord L hB.toCanonicalMap n u
  unfold q4001CanonicalRealPoisson
  rw [gradRe_conj (volume : Measure (AddCircle L)) (birkhoffCoord L Φ n) u hz,
    gradIm_conj (volume : Measure (AddCircle L)) (birkhoffCoord L Φ n) u hz, smul_neg, map_neg, h1, h2]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hs : starRingEnd ℂ (birkhoffCoord L Φ n u) =
      ((birkhoffCoord L Φ n u).re : ℂ) - ((birkhoffCoord L Φ n u).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  push_cast
  rw [hs]
  linear_combination (-(birkhoffCoord L Φ n u).im : ℂ) * LLFPPartialAction L Φ ζ n (LLFPBirkhoffPeriodMap L Φ u) * hI

end Coord

end LiebLiniger.FixedPeriod.Conditional
