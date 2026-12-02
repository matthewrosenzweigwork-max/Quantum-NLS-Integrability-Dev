/-
LLFP-Q5-002, CONDITIONAL on `LLFP-EXT-BIRKHOFF` through the conditional `LLFP-F0-006`, `LLFP-F0-017` and `LLFP-Q5-001`
(support-only, not rooted, no ledger credit): "Finite action derivatives of the transfer are phase independent"
(source l.1146-1162, `fld:lem:separation`, `fld:eq:h`).  See `Q5002.NOTES.md`.

Statement (record `LLFP-Q5-002`):
(a) for each active index `n` (`I_n^E = E_{-n} > 0`) `partial_{I_n} tau_zeta (I^E)`, defined through the one-coordinate radial
    Birkhoff path, exists and does not depend on the chosen phases;
(b) for the path of Q5-001, `D tau_zeta (u(0)) [u'(0)] = sum_n ell_n partial_{I_n} tau_zeta (I^E)`.

READING (every choice visible in the statements below).
* `tau_zeta = transferSymbolSeries L zeta` (the literal transfer symbol of Q1-008, `C^infty` into `C`); Q1-009 is the exact
  `transferSymbolSeries_eq_rawDiscriminant`, `tau_zeta(u) = Delta_u(-zeta/2)`.
* `partial_{I_n} tau_zeta(I^E)` is `LLFPTransferActionDerivative`: the derivative at `0` of `s ↦ tau_zeta(I^E + s e_n)` where
  `tau_zeta(I)` (`LLFPTransferOfActions`) is `tau_zeta(u)` for any `u` with `|Phi_L(u)_m|^2 = I_m` (well defined by F0-017
  + Q1-009).  "Defined through a one-coordinate radial Birkhoff path": the first part of (a) is the existence of this
  derivative; the second part says the radial path (Q5-001 with `ell = e_n`, any phases `theta`, any base point of `K_E`,
  i.e. any phases of all the other coordinates) has the same derivative.
* The base point of the Q5-001 path is `u0 in K_E` (`LLFPInKE`): the source evaluates at `I^E`, the path starts on the torus.
-/
import LiebLiniger.FixedPeriod.Conditional.Q5002Base

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal

section Aux

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- `Phi_L^{-1}` is differentiable (BK1 `analytic_symm` through the conditional F0-006). -/
theorem LLFPBirkhoffPeriodMapInv_differentiable (hB : LLFPExtBirkhoffContract Φ) :
    Differentiable ℝ (LLFPBirkhoffPeriodMapInv L Φ) := by
  obtain ⟨Ψ, hl, hr, han⟩ := (LLFPF0006Conditional_normalization L Φ hB).exists_analytic_inverse
  have hInv := LLFPBirkhoffPeriodMapInv_eq_of_normalization L Φ
    (LLFPF0006Conditional_normalization L Φ hB) hl hr
  rw [hInv]
  exact differentiableOn_univ.1 han.differentiableOn

/-- `tau_zeta` is differentiable (Q1-008, exact). -/
theorem LLFPTransferSymbol_differentiable (ζ : ℂ) : Differentiable ℝ (transferSymbolSeries L ζ) :=
  (transferSymbolSeries_contDiff_real L ζ).differentiable (by simp)

/-- Chain rule for `s ↦ tau_zeta(Phi_L^{-1}(w s))`. -/
theorem LLFPQ5002_chain (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (w : ℝ → LLFPBirkhoffCoordinates)
    (w' : LLFPBirkhoffCoordinates) (hw : HasDerivAt w w' 0) :
    HasDerivAt (fun s => transferSymbolSeries L ζ (LLFPBirkhoffPeriodMapInv L Φ (w s)))
      ((fderiv ℝ (transferSymbolSeries L ζ) (LLFPBirkhoffPeriodMapInv L Φ (w 0))).comp
        (fderiv ℝ (LLFPBirkhoffPeriodMapInv L Φ) (w 0)) w') 0 := by
  have hInv : HasFDerivAt (LLFPBirkhoffPeriodMapInv L Φ) (fderiv ℝ (LLFPBirkhoffPeriodMapInv L Φ) (w 0)) (w 0) :=
    ((LLFPBirkhoffPeriodMapInv_differentiable L Φ hB) (w 0)).hasFDerivAt
  have hu : HasDerivAt (fun s => LLFPBirkhoffPeriodMapInv L Φ (w s))
      (fderiv ℝ (LLFPBirkhoffPeriodMapInv L Φ) (w 0) w') 0 := hInv.comp_hasDerivAt 0 hw
  have hτ : HasFDerivAt (transferSymbolSeries L ζ)
      (fderiv ℝ (transferSymbolSeries L ζ) (LLFPBirkhoffPeriodMapInv L Φ (w 0)))
      (LLFPBirkhoffPeriodMapInv L Φ (w 0)) :=
    ((LLFPTransferSymbol_differentiable L ζ) _).hasFDerivAt
  exact hτ.comp_hasDerivAt 0 hu

end Aux

section Path

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
  (E : ℤ → ℝ) (ell : ℤ → ℤ) (hfin : (Function.support ell).Finite) (θ : ℤ → ℝ)

theorem LLFPQ5002_eventually_pos (hfin : (Function.support ell).Finite) (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) :
    ∀ᶠ s in nhds (0 : ℝ), ∀ n, ell n ≠ 0 → 0 < E (-n) + s * (ell n : ℝ) := by
  have hev : ∀ᶠ s in nhds (0 : ℝ), ∀ n ∈ hfin.toFinset, 0 < E (-n) + s * (ell n : ℝ) := by
    refine (Filter.eventually_all_finset _).2 fun n hn => ?_
    have hn' : ell n ≠ 0 := by simpa using hn
    have hcont : Continuous fun s : ℝ => E (-n) + s * (ell n : ℝ) := by fun_prop
    have h0 : (0 : ℝ) < E (-n) + 0 * (ell n : ℝ) := by simpa using hactive n hn'
    exact hcont.continuousAt.eventually (lt_mem_nhds h0)
  filter_upwards [hev] with s hs n hn using hs n (by simpa using hn)

/-- The actions of the inverse-Birkhoff path: `I_m(u(s)) = E_{-m} + s ell_m` (Lemma A). -/
theorem LLFPQ5002_pathAction (hB : LLFPExtBirkhoffContract Φ) (u0 : LLFPPeriodPhysicalL2 L)
    (hbase : ∀ m, ell m = 0 → LLFPBirkhoffAction L Φ m u0 = E (-m)) (s : ℝ)
    (hpos : ∀ n, ell n ≠ 0 → 0 < E (-n) + s * (ell n : ℝ)) (m : ℤ) :
    LLFPBirkhoffAction L Φ m (LLFPBirkhoffPeriodMapInv L Φ
      (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s)) = E (-m) + s * (ell m : ℝ) := by
  unfold LLFPBirkhoffAction
  rw [LLFPBirkhoffPeriodMapInv_right L Φ hB]
  by_cases hm : ell m = 0
  · rw [LLFPActionVariationPath_apply_of_eq E ell hfin θ _ s hm, hm]
    have := hbase m hm
    unfold LLFPBirkhoffAction at this
    simpa using this
  · exact LLFPActionVariationPath_norm_sq E ell hfin θ _ s hm (hpos m hm)

/-- `tau_zeta(I^E + s ell)` is `tau_zeta` of the path, for small `s` (torus invariance F0-017 + Q1-009). -/
theorem LLFPQ5002_shift_eventuallyEq (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (u0 : LLFPPeriodPhysicalL2 L)
    (hbase : ∀ m, ell m = 0 → LLFPBirkhoffAction L Φ m u0 = E (-m))
    (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) :
    (fun s : ℝ => LLFPTransferOfActions L Φ ζ (LLFPActionShift E ell s)) =ᶠ[nhds 0]
      fun s => transferSymbolSeries L ζ (LLFPBirkhoffPeriodMapInv L Φ
        (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s)) := by
  filter_upwards [LLFPQ5002_eventually_pos E ell hfin hactive] with s hs
  exact LLFPTransferOfActions_eq L Φ hB ζ _ _ (fun m =>
    LLFPQ5002_pathAction L Φ E ell hfin θ hB u0 hbase s hs m)

/-- The path value at `0` of `Phi_L^{-1}` is on the torus when the base is. -/
theorem LLFPQ5002_pathAction_zero (hB : LLFPExtBirkhoffContract Φ) (u0 : LLFPPeriodPhysicalL2 L)
    (hbase : ∀ m, ell m = 0 → LLFPBirkhoffAction L Φ m u0 = E (-m))
    (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) (m : ℤ) :
    LLFPBirkhoffAction L Φ m (LLFPBirkhoffPeriodMapInv L Φ
      (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) 0)) = E (-m) := by
  have := LLFPQ5002_pathAction L Φ E ell hfin θ hB u0 hbase 0
    (fun n hn => by simpa using hactive n hn) m
  simpa using this

/-- The derivative of `s ↦ tau_zeta(Phi_L^{-1}(path s))` at `0`, as a linear functional on the path velocity. -/
theorem LLFPQ5002_path_hasDerivAt (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (z0 : LLFPBirkhoffCoordinates)
    (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) :
    HasDerivAt (fun s => transferSymbolSeries L ζ (LLFPBirkhoffPeriodMapInv L Φ
        (LLFPActionVariationPath E ell hfin θ z0 s)))
      ((fderiv ℝ (transferSymbolSeries L ζ) (LLFPBirkhoffPeriodMapInv L Φ
          (LLFPActionVariationPath E ell hfin θ z0 0))).comp
        (fderiv ℝ (LLFPBirkhoffPeriodMapInv L Φ) (LLFPActionVariationPath E ell hfin θ z0 0))
        (∑ n ∈ hfin.toFinset, (ell n : ℝ) • LLFPRadialDirection E θ n)) 0 :=
  LLFPQ5002_chain L Φ hB ζ _ _ (LLFPActionVariationPath_hasDerivAt E ell hfin θ z0 hactive)

end Path

/-! ### The single-coordinate (radial) path -/

section Single

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

theorem LLFPQ5002_single_finite (n : ℤ) : (Function.support (Pi.single n (1 : ℤ) : ℤ → ℤ)).Finite :=
  (Set.finite_singleton n).subset (Pi.support_single_subset)

theorem LLFPQ5002_single_active (E : ℤ → ℝ) (n : ℤ) (hn : 0 < E (-n)) :
    ∀ m, (Pi.single n (1 : ℤ) : ℤ → ℤ) m ≠ 0 → 0 < E (-m) := by
  intro m hm
  have : m = n := by
    by_contra h
    exact hm (Pi.single_eq_of_ne h _)
  subst this
  exact hn

theorem LLFPQ5002_single_base (E : ℤ → ℝ) (n : ℤ) (u0 : LLFPPeriodPhysicalL2 L) (hK : LLFPInKE L Φ E u0) :
    ∀ m, (Pi.single n (1 : ℤ) : ℤ → ℤ) m = 0 → LLFPBirkhoffAction L Φ m u0 = E (-m) :=
  fun m _ => hK m

/-- Existence of `partial_{I_n} tau_zeta(I^E)` (as the honest derivative of `s ↦ tau_zeta(I^E + s e_n)`). -/
theorem LLFPQ5002_shift_hasDerivAt (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (E : ℤ → ℝ) (n : ℤ)
    (hn : 0 < E (-n)) :
    HasDerivAt (fun s : ℝ => LLFPTransferOfActions L Φ ζ (LLFPActionShift E (Pi.single n 1) s))
      (LLFPTransferActionDerivative L Φ ζ E n) 0 := by
  have hfin := LLFPQ5002_single_finite n
  have hact := LLFPQ5002_single_active E n hn
  by_cases hK : ∃ u0 : LLFPPeriodPhysicalL2 L, LLFPInKE L Φ E u0
  · obtain ⟨u0, hu0⟩ := hK
    have hd := (LLFPQ5002_path_hasDerivAt L Φ E (Pi.single n 1) hfin (fun _ => 0) hB ζ
      (LLFPBirkhoffPeriodMap L Φ u0) hact).congr_of_eventuallyEq
      (LLFPQ5002_shift_eventuallyEq L Φ E (Pi.single n 1) hfin (fun _ => 0) hB ζ u0
        (LLFPQ5002_single_base L Φ E n u0 hu0) hact)
    unfold LLFPTransferActionDerivative
    rw [hd.deriv]
    exact hd
  · -- `K_E` is empty: `tau_zeta(I^E + s e_n)` has no realizing `u`, so it is the junk value `0`
    have hzero : ∀ s : ℝ, LLFPTransferOfActions L Φ ζ (LLFPActionShift E (Pi.single n 1) s) = 0 := by
      intro s
      have hno : ¬ ∃ u : LLFPPeriodPhysicalL2 L,
          ∀ m, LLFPBirkhoffAction L Φ m u = LLFPActionShift E (Pi.single n 1) s m := by
        rintro ⟨u1, hu1⟩
        refine hK ⟨LLFPBirkhoffPeriodMapInv L Φ
          (LLFPActionVariationPath E (Pi.single n 1) hfin (fun _ => 0) (LLFPBirkhoffPeriodMap L Φ u1) 0), ?_⟩
        refine LLFPQ5002_pathAction_zero L Φ E (Pi.single n 1) hfin (fun _ => 0) hB u1 ?_ hact
        intro m hm
        have := hu1 m
        simpa [LLFPActionShift, hm] using this
      simp only [LLFPTransferOfActions, hno, dite_false]
    have hfun : (fun s : ℝ => LLFPTransferOfActions L Φ ζ (LLFPActionShift E (Pi.single n 1) s)) =
        fun _ => 0 := funext hzero
    unfold LLFPTransferActionDerivative
    rw [hfun]
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)

/-- **(a)** Phase independence: for every base point of `K_E` and all phases, the radial path has derivative
`partial_{I_n} tau_zeta(I^E)`. -/
theorem LLFPQ5002_phaseIndependent (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (E : ℤ → ℝ) (n : ℤ)
    (hn : 0 < E (-n)) (u0 : LLFPPeriodPhysicalL2 L) (hK : LLFPInKE L Φ E u0) (θ : ℤ → ℝ)
    (hfin : (Function.support (Pi.single n (1 : ℤ) : ℤ → ℤ)).Finite) :
    HasDerivAt (fun s : ℝ => transferSymbolSeries L ζ (LLFPBirkhoffPeriodMapInv L Φ
        (LLFPActionVariationPath E (Pi.single n 1) hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s)))
      (LLFPTransferActionDerivative L Φ ζ E n) 0 :=
  (LLFPQ5002_shift_hasDerivAt L Φ hB ζ E n hn).congr_of_eventuallyEq
    (LLFPQ5002_shift_eventuallyEq L Φ E (Pi.single n 1) hfin θ hB ζ u0
      (LLFPQ5002_single_base L Φ E n u0 hK) (LLFPQ5002_single_active E n hn)).symm

end Single

end LiebLiniger.FixedPeriod.Conditional
