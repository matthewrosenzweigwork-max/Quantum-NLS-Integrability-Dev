/-
LLFP-Q5-002, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (support-only, not rooted, no ledger credit): finite chain rule and the
headline.  See `Q5002Conditional.lean` for the reading of the statement and `Q5002.NOTES.md`.

`LLFPQ5002_chainRule`:  for the path of Q5-001 (finite `ell`, base point `u0 ∈ K_E`, any phases `theta`),
`D tau_zeta (u(0)) [u'(0)] = sum_n ell_n partial_{I_n} tau_zeta (I^E)`, with `u(s) = Phi_L^{-1}(z(s))`.
Proof: the chain rule `tau ∘ Phi_L^{-1} ∘ z` gives `B z'(0)` with the real-linear functional
`B = D tau (u 0) ∘ D Phi_L^{-1}(z 0)`; `z'(0) = sum_n ell_n w_n` is a finite combination of the radial directions `w_n`
and `B w_n` is the derivative of the single-coordinate radial path through the same point, i.e. `partial_{I_n} tau` by
phase independence.
-/
import LiebLiniger.FixedPeriod.Conditional.Q5002Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal

section Chain

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

theorem LLFPQ5002_single_sum (E : ℤ → ℝ) (θ : ℤ → ℝ) (n : ℤ)
    (hfin : (Function.support (Pi.single n (1 : ℤ) : ℤ → ℤ)).Finite) :
    ∑ m ∈ hfin.toFinset, (((Pi.single n (1 : ℤ) : ℤ → ℤ) m : ℤ) : ℝ) • LLFPRadialDirection E θ m =
      LLFPRadialDirection E θ n := by
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (by simp) h

/-- The single-coordinate radial path based at `Phi_L(u0')` where `Phi_L(u0') = z`, started at `0`, is `z` provided
the `n`-th coordinate of `z` is `sqrt(E_{-n}) exp(i theta_n)`. -/
theorem LLFPQ5002_single_path_zero (E : ℤ → ℝ) (ell : ℤ → ℤ) (hfinl : (Function.support ell).Finite)
    (θ : ℤ → ℝ) (z0 : LLFPBirkhoffCoordinates) (n : ℤ) (hn : ell n ≠ 0)
    (hfin : (Function.support (Pi.single n (1 : ℤ) : ℤ → ℤ)).Finite)
    (z' : LLFPBirkhoffCoordinates)
    (hz' : ∀ m, m ≠ n → (z' : ℤ → ℂ) m = (LLFPActionVariationPath E ell hfinl θ z0 0 : ℤ → ℂ) m) :
    LLFPActionVariationPath E (Pi.single n 1) hfin θ z' 0 = LLFPActionVariationPath E ell hfinl θ z0 0 := by
  apply lp.ext
  funext m
  by_cases hm : m = n
  · subst hm
    rw [LLFPActionVariationPath_apply_of_ne E _ hfin θ z' 0 (by simp),
      LLFPActionVariationPath_apply_of_ne E ell hfinl θ z0 0 hn]
    simp [LLFPActionVariationCurve]
  · rw [LLFPActionVariationPath_apply_of_eq E _ hfin θ z' 0 (by simp [Pi.single_eq_of_ne hm])]
    exact hz' m hm

/-- **(b)** The finite chain rule: `D tau_zeta (u(0)) [u'(0)] = sum_n ell_n partial_{I_n} tau_zeta (I^E)`. -/
theorem LLFPQ5002_chainRule (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (E : ℤ → ℝ) (u0 : LLFPPeriodPhysicalL2 L)
    (hK : LLFPInKE L Φ E u0) (ell : ℤ → ℤ) (hfin : (Function.support ell).Finite) (_hne : ell ≠ 0)
    (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) (θ : ℤ → ℝ) :
    HasDerivAt (fun s : ℝ => transferSymbolSeries L ζ (LLFPBirkhoffPeriodMapInv L Φ
        (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s)))
      (∑ n ∈ hfin.toFinset, (ell n : ℂ) * LLFPTransferActionDerivative L Φ ζ E n) 0 ∧
    fderiv ℝ (transferSymbolSeries L ζ)
      (LLFPBirkhoffPeriodMapInv L Φ (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) 0))
      (deriv (fun s : ℝ => LLFPBirkhoffPeriodMapInv L Φ
        (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s)) 0) =
      ∑ n ∈ hfin.toFinset, (ell n : ℂ) * LLFPTransferActionDerivative L Φ ζ E n := by
  set z0 := LLFPBirkhoffPeriodMap L Φ u0 with hz0
  set w := LLFPActionVariationPath E ell hfin θ z0 with hw
  set B := (fderiv ℝ (transferSymbolSeries L ζ) (LLFPBirkhoffPeriodMapInv L Φ (w 0))).comp
    (fderiv ℝ (LLFPBirkhoffPeriodMapInv L Φ) (w 0)) with hBdef
  have hwd := LLFPActionVariationPath_hasDerivAt E ell hfin θ z0 hactive
  have hchain : HasDerivAt (fun s => transferSymbolSeries L ζ (LLFPBirkhoffPeriodMapInv L Φ (w s)))
      (B (∑ n ∈ hfin.toFinset, (ell n : ℝ) • LLFPRadialDirection E θ n)) 0 :=
    LLFPQ5002_chain L Φ hB ζ w _ hwd
  -- the starting point of `u` lies on the torus
  set u0' := LLFPBirkhoffPeriodMapInv L Φ (w 0) with hu0'
  have hK' : LLFPInKE L Φ E u0' := fun m =>
    LLFPQ5002_pathAction_zero L Φ E ell hfin θ hB u0 (fun m _ => hK m) hactive m
  have hz' : LLFPBirkhoffPeriodMap L Φ u0' = w 0 := LLFPBirkhoffPeriodMapInv_right L Φ hB (w 0)
  -- `B w_n` is the action derivative
  have key : ∀ n ∈ hfin.toFinset, B (LLFPRadialDirection E θ n) = LLFPTransferActionDerivative L Φ ζ E n := by
    intro n hn
    have hn' : ell n ≠ 0 := by simpa using hn
    have hfn := LLFPQ5002_single_finite n
    have hpi := LLFPQ5002_phaseIndependent L Φ hB ζ E n (hactive n hn') u0' hK' θ hfn
    have hpd := LLFPQ5002_path_hasDerivAt L Φ E (Pi.single n 1) hfn θ hB ζ (LLFPBirkhoffPeriodMap L Φ u0')
      (LLFPQ5002_single_active E n (hactive n hn'))
    have hv0 : LLFPActionVariationPath E (Pi.single n 1) hfn θ (LLFPBirkhoffPeriodMap L Φ u0') 0 = w 0 :=
      LLFPQ5002_single_path_zero E ell hfin θ z0 n hn' hfn _ (fun m _ => by rw [hz'])
    have huniq := hpd.unique hpi
    rw [hv0, LLFPQ5002_single_sum E θ n hfn] at huniq
    exact huniq
  have hsum : B (∑ n ∈ hfin.toFinset, (ell n : ℝ) • LLFPRadialDirection E θ n) =
      ∑ n ∈ hfin.toFinset, (ell n : ℂ) * LLFPTransferActionDerivative L Φ ζ E n := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_smul, key n hn, Complex.real_smul]
    norm_cast
  refine ⟨hsum ▸ hchain, ?_⟩
  have hInv : HasFDerivAt (LLFPBirkhoffPeriodMapInv L Φ) (fderiv ℝ (LLFPBirkhoffPeriodMapInv L Φ) (w 0)) (w 0) :=
    ((LLFPBirkhoffPeriodMapInv_differentiable L Φ hB) (w 0)).hasFDerivAt
  have hu : HasDerivAt (fun s => LLFPBirkhoffPeriodMapInv L Φ (w s))
      (fderiv ℝ (LLFPBirkhoffPeriodMapInv L Φ) (w 0)
        (∑ n ∈ hfin.toFinset, (ell n : ℝ) • LLFPRadialDirection E θ n)) 0 := hInv.comp_hasDerivAt 0 hwd
  rw [hu.deriv, ← hsum]
  rfl

end Chain

/-! ### The headline -/

/-- **`LLFP-Q5-002`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (through the conditional F0-006, F0-017 and Q5-001; shared
contract `LLFPExtBirkhoffContract Φ`).  With `tau_zeta = transferSymbolSeries L zeta` and `I^E_m = E_{-m}`:

(a) for every active index `n` (`E_{-n} > 0`) the derivative `partial_{I_n} tau_zeta(I^E)` of `s ↦ tau_zeta(I^E + s e_n)`
exists, and for EVERY base point `u0 ∈ K_E` and EVERY choice of phases `theta` the one-coordinate radial Birkhoff path
(Q5-001 with `ell = e_n`) has `tau_zeta ∘ Phi_L^{-1} ∘ z` differentiable at `0` with exactly this derivative;

(b) for the Q5-001 path `u(s) = Phi_L^{-1}(z(s))` of every finite nonzero `ell` supported in `{E_{-n} > 0}`, every base
point `u0 ∈ K_E` and all phases: `s ↦ tau_zeta(u(s))` has derivative `sum_n ell_n partial_{I_n} tau_zeta(I^E)` at `0`,
and `D tau_zeta (u(0)) [u'(0)]` equals the same sum. -/
theorem LLFPQ5002_conditional (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (E : ℤ → ℝ) :
    (∀ n : ℤ, 0 < E (-n) →
      HasDerivAt (fun s : ℝ => LLFPTransferOfActions L Φ ζ (LLFPActionShift E (Pi.single n 1) s))
        (LLFPTransferActionDerivative L Φ ζ E n) 0 ∧
      ∀ (u0 : LLFPPeriodPhysicalL2 L), LLFPInKE L Φ E u0 → ∀ (θ : ℤ → ℝ)
        (hfin : (Function.support (Pi.single n (1 : ℤ) : ℤ → ℤ)).Finite),
        HasDerivAt (fun s : ℝ => transferSymbolSeries L ζ (LLFPBirkhoffPeriodMapInv L Φ
            (LLFPActionVariationPath E (Pi.single n 1) hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s)))
          (LLFPTransferActionDerivative L Φ ζ E n) 0) ∧
    (∀ (u0 : LLFPPeriodPhysicalL2 L), LLFPInKE L Φ E u0 →
      ∀ (ell : ℤ → ℤ) (hfin : (Function.support ell).Finite), ell ≠ 0 →
      (∀ n, ell n ≠ 0 → 0 < E (-n)) → ∀ θ : ℤ → ℝ,
        HasDerivAt (fun s : ℝ => transferSymbolSeries L ζ (LLFPBirkhoffPeriodMapInv L Φ
            (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s)))
          (∑ n ∈ hfin.toFinset, (ell n : ℂ) * LLFPTransferActionDerivative L Φ ζ E n) 0 ∧
        fderiv ℝ (transferSymbolSeries L ζ)
          (LLFPBirkhoffPeriodMapInv L Φ (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) 0))
          (deriv (fun s : ℝ => LLFPBirkhoffPeriodMapInv L Φ
            (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s)) 0) =
          ∑ n ∈ hfin.toFinset, (ell n : ℂ) * LLFPTransferActionDerivative L Φ ζ E n) :=
  ⟨fun n hn => ⟨LLFPQ5002_shift_hasDerivAt L Φ hB ζ E n hn,
      fun u0 hK θ hfin => LLFPQ5002_phaseIndependent L Φ hB ζ E n hn u0 hK θ hfin⟩,
    fun u0 hK ell hfin hne hactive θ => LLFPQ5002_chainRule L Φ hB ζ E u0 hK ell hfin hne hactive θ⟩

end LiebLiniger.FixedPeriod.Conditional
