/-
LLFP-Q5-005, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (support-only, not rooted, no ledger credit): the transfer family
separates every finite nonzero character.  Source l.1148-1163, Lemma `fld:lem:separation`:

  "For every such `ell` [nonzero, finitely supported, integer, `ell_n = 0` whenever `I_n^E = 0`] the entire function
   `h_ell(zeta) = sum_n ell_n d_{I_n} tau_zeta(I^E)` is not identically zero.  In particular, it is nonzero for at
   least one nonreal `zeta`."

Proof (source l.1156-1162): path `u(s) = Phi_L^{-1}(z(s))` (Q5-001, base point in `K_E`).  If `h_ell` vanished
identically, Q5-004 gives `D Delta_{u(0)}(lambda)[u'(0)] = 0` for every `lambda`; the F0-010 fixed-contour formula
`D I_n(u)[h] = -(1/pi) oint_{C_n} D Delta_u(lambda)[h] / sqrt^c(Delta_u(lambda)^2 - 4) d lambda` then gives
`D I_n(u(0))[u'(0)] = 0` (the integral of zero), contradicting `d/ds I_n(u(s))|_0 = ell_n != 0` (Q5-001) once the gap
action `I_n^{(L)}` is identified with `|Phi_L(.)_n|^2` (BK6, `F0017.gapAction_eq_normSq`).  Entireness of `h_ell`
(Q5-003) and the identity theorem (here: continuity plus density of the nonreal points) give a nonreal point.
-/
import LiebLiniger.FixedPeriod.Conditional.Q5004
import LiebLiniger.FixedPeriod.Conditional.Q5003Entire
import LiebLiniger.FixedPeriod.Conditional.Q5002NonVacuity

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ENNReal

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The identity-theorem step of the source: an entire function that is not identically zero is nonzero at some
nonreal point (continuity and density of the nonreal points). -/
theorem LLFPQ5005_exists_nonreal (h : ℂ → ℂ) (hentire : Differentiable ℂ h) (hnz : ¬ ∀ ζ, h ζ = 0) :
    ∃ ζ : ℂ, ζ.im ≠ 0 ∧ h ζ ≠ 0 := by
  obtain ⟨ζ0, h0⟩ := not_forall.mp hnz
  by_cases him : ζ0.im = 0
  swap
  · exact ⟨ζ0, him, h0⟩
  have hc : Continuous fun t : ℝ => h (ζ0 + (t : ℂ) * Complex.I) :=
    hentire.continuous.comp (by fun_prop)
  have hev : ∀ᶠ t : ℝ in nhds 0, h (ζ0 + (t : ℂ) * Complex.I) ≠ 0 :=
    hc.continuousAt.eventually_ne (by simpa using h0)
  obtain ⟨t, ht, htne⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)))).exists
  refine ⟨ζ0 + (t : ℂ) * Complex.I, ?_, ht⟩
  simpa [him] using htne

/-- The reductio of the source, at a base point `u0 ∈ K_E`: `h_ell` does not vanish identically. -/
theorem LLFPQ5005_not_identically_zero (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ)
    (u0 : LLFPPeriodPhysicalL2 L) (hK : LLFPInKE L Φ E u0) (ell : ℤ → ℤ)
    (hfin : (Function.support ell).Finite) (hne : ell ≠ 0) (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) :
    ¬ ∀ ζ : ℂ, LLFPHEll L Φ E ell hfin ζ = 0 := by
  intro hh
  obtain ⟨n, hn⟩ : ∃ n, ell n ≠ 0 := by
    by_contra h
    exact hne (funext fun m => not_not.mp (not_exists.mp h m))
  obtain ⟨δ, hδ, -, hC1inv, hact⟩ :=
    LLFPQ5001_conditional L Φ hB E u0 ell hfin hne hactive (fun _ => 0)
  set γ : ℝ → LLFPPeriodPhysicalL2 L := fun s => LLFPBirkhoffPeriodMapInv L Φ
    (LLFPActionVariationPath E ell hfin (fun _ => 0) (LLFPBirkhoffPeriodMap L Φ u0) s) with hγ
  have hγd : DifferentiableAt ℝ γ 0 :=
    (hC1inv.contDiffAt (Ioo_mem_nhds (by linarith) hδ)).differentiableAt (by norm_num)
  -- Q5-004: the discriminant derivative along the path vanishes
  have hΔ : ∀ lam : ℂ, fderiv ℝ (fun u : LLFPPeriodPhysicalL2 L => periodRawDiscriminant L u lam) (γ 0)
      (deriv γ 0) = 0 :=
    LLFPQ5004_conditional L Φ hB E u0 hK ell hfin hne hactive (fun _ => 0) hh
  -- F0-010: the gap-action derivative is the contour integral of the (vanishing) discriminant derivative
  obtain ⟨c, r, hcr⟩ := LLFPF0010_local L (γ 0)
  obtain ⟨-, -, hdiff, hder⟩ := hcr n
  have hzero : fderiv ℝ (fun v : LLFPPeriodPhysicalL2 L => periodGapAction L v n) (γ 0) (deriv γ 0) = 0 := by
    have h1 := hder (deriv γ 0)
    have h2 : (fun z : ℂ => periodDiscrimDeriv L (γ 0) z (deriv γ 0) / periodCanonicalRoot L (γ 0) z) =
        fun _ => 0 := by
      funext z
      have : periodDiscrimDeriv L (γ 0) z (deriv γ 0) = 0 := hΔ z
      rw [this, zero_div]
    rw [h2] at h1
    simp [circleIntegral] at h1
    exact_mod_cast h1
  -- chain rule for `s ↦ I_n^{(L)}(u(s))`
  have hd1 : HasDerivAt (fun s : ℝ => periodGapAction L (γ s) n) 0 0 := by
    have := hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγd.hasDerivAt
    rwa [hzero] at this
  -- the Birkhoff action equals the gap action (BK6), so its derivative is `ell n`
  have hfun : (fun s : ℝ => LLFPBirkhoffAction L Φ n (γ s)) = fun s : ℝ => periodGapAction L (γ s) n := by
    funext s
    exact F0017.gapAction_eq_normSq L hB (γ s) n
  have hd2 := (hact n).1
  rw [hfun] at hd2
  exact hn (by exact_mod_cast hd2.unique hd1)

/-- **`LLFP-Q5-005`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (via the conditional Q5-001, Q5-002, Q5-003, Q5-004 and
the conditional F0-006..F0-010 chain; shared contract `LLFPExtBirkhoffContract Φ`).  For every nonzero finitely supported
integer `ell` with `ell_n = 0` whenever `I_n^E = 0`, the transfer derivative `h_ell` is not identically zero and
nonzero at some nonreal `zeta`.  Beyond the original statement: `hKE : K_E ≠ ∅` (necessary: for `K_E = ∅` the
totalized `h_ell` is `0`; satisfiable for nonnegative summable `E`, `LLFPQ5005_conditional_of_summable`). -/
theorem LLFPQ5005_conditional (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ)
    (hKE : ∃ u0 : LLFPPeriodPhysicalL2 L, LLFPInKE L Φ E u0)
    (ell : ℤ → ℤ) (hfin : (Function.support ell).Finite) (hne : ell ≠ 0)
    (hactive : ∀ n, E (-n) = 0 → ell n = 0) :
    (¬ ∀ ζ : ℂ, LLFPHEll L Φ E ell hfin ζ = 0) ∧
      ∃ ζ : ℂ, ζ.im ≠ 0 ∧ LLFPHEll L Φ E ell hfin ζ ≠ 0 := by
  obtain ⟨u0, hK⟩ := hKE
  have hpos : ∀ n, ell n ≠ 0 → 0 < E (-n) := by
    intro n hn
    have hnn : 0 ≤ E (-n) := by
      rw [← hK n]
      exact sq_nonneg _
    exact lt_of_le_of_ne hnn (fun h => hn (hactive n h.symm))
  have hnz := LLFPQ5005_not_identically_zero L Φ hB E u0 hK ell hfin hne hpos
  exact ⟨hnz, LLFPQ5005_exists_nonreal _ (LLFPQ5003_entire_of_finite L Φ hB E ell hfin hpos) hnz⟩

/-- The same with the admissibility-type hypotheses on `E` (nonnegative, summable) in place of `K_E ≠ ∅`
(`LLFPQ5002_KE_nonempty`). -/
theorem LLFPQ5005_conditional_of_summable (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ)
    (hnn : ∀ m, 0 ≤ E (-m)) (hsum : Summable fun m : ℤ => E (-m))
    (ell : ℤ → ℤ) (hfin : (Function.support ell).Finite) (hne : ell ≠ 0)
    (hactive : ∀ n, E (-n) = 0 → ell n = 0) :
    (¬ ∀ ζ : ℂ, LLFPHEll L Φ E ell hfin ζ = 0) ∧
      ∃ ζ : ℂ, ζ.im ≠ 0 ∧ LLFPHEll L Φ E ell hfin ζ ≠ 0 :=
  LLFPQ5005_conditional L Φ hB E (LLFPQ5002_KE_nonempty L Φ hB E hnn hsum) ell hfin hne hactive

end LiebLiniger.FixedPeriod.Conditional
