/-
LLFP-Q5-001, CONDITIONAL on `LLFP-EXT-BIRKHOFF` through the conditional `LLFP-F0-006` (support-only, not rooted, no
ledger credit): "A finite action perturbation gives a C1 Birkhoff path" (source l.1146-1160, proof of
`fld:lem:separation`, first paragraph).  See `Q5001Conditional.NOTES.md`.

Statement (record `LLFP-Q5-001`): for a finitely supported, nonzero integer sequence `ell` supported in
`{n : I_n^E > 0}` and any phases `theta`, there is `delta > 0` such that
`z_n(s) = sqrt(I_n^E + s ell_n) exp(i theta_n)` on the support and the unchanged `z_n` elsewhere is a `C^1`
`ell^2` path for `|s| < delta`, its inverse-Birkhoff path `u(s)` is `C^1`, and `d/ds I_n(u(s))|_{s=0} = ell_n`
for every `n`.

READING OF THE STATEMENT (all choices are visible in the headline).
* `I_n^E = E_{-n}` (source l.1147; the record's "Classical actions use `I_n = |Phi_L(u)_n|^2` and `I_n^E = E_{-n}`").
* `I_n(u) = |Phi_L(u)_n|^2` is `LLFPBirkhoffAction` (the packet's local context).  It is NOT the spectral gap action
  `LLFPPeriodGapAction` (DD1 / gap `K_L` of `BirkhoffContract.NOTES.md`); no field `action` (BK6) is used.
* "The unchanged `z_n` elsewhere": the coordinates of a base point `z0 = Phi_L(u0)`, `u0 : L^2(T_L)` arbitrary.  Nothing
  about `z0` is assumed (in the application `u0` lies in `K_E`, i.e. `|z0_n|^2 = E_{-n}`; `LLFPQ5001_conditional_KE`).
* `Phi_L` is `LLFPBirkhoffPeriodMap L Phi` (DEFINED from the unit-period `Phi`, F0-006); its inverse is
  `Function.invFun`, which is the inverse because `Phi_L` is bijective (proved from the conditional F0-006).
* The conditional parent: `LLFPF0006Conditional_normalization` (`exists_analytic_inverse`).  Contract consumed:
  `LLFPExtBirkhoffContract Phi` (through BK1 `analytic_symm` only; `LLFPQ5001_of_canonicalMap` takes the type
  `LLFPBirkhoffCanonicalMap Phi`).
-/
import LiebLiniger.FixedPeriod.Conditional.F0006Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot
open scoped ENNReal

section Defs

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The inverse Birkhoff map `Phi_L^{-1}` of the period-`L` map (`Function.invFun`; genuinely the two-sided inverse
by `LLFPBirkhoffPeriodMapInv_left`/`_right`, which use the conditional F0-006). -/
def LLFPBirkhoffPeriodMapInv : LLFPBirkhoffCoordinates → LLFPPeriodPhysicalL2 L :=
  Function.invFun (LLFPBirkhoffPeriodMap L Φ)

/-- The classical action `I_n(u) = |Phi_L(u)_n|^2` (record `LLFP-Q5-001`, local context). -/
def LLFPBirkhoffAction (n : ℤ) (u : LLFPPeriodPhysicalL2 L) : ℝ :=
  ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n‖ ^ 2

end Defs

/-- The scalar curve `s ↦ sqrt(I_n^E + s ell_n) exp(i theta_n)` with `I_n^E = E_{-n}`. -/
def LLFPActionVariationCurve (E : ℤ → ℝ) (ell : ℤ → ℤ) (θ : ℤ → ℝ) (n : ℤ) (s : ℝ) : ℂ :=
  ((Real.sqrt (E (-n) + s * (ell n : ℝ)) : ℝ) : ℂ) * Complex.exp ((θ n : ℂ) * Complex.I)

/-- The path in `ell^2(Z; C)`: coordinate `n` is `sqrt(E_{-n} + s ell_n) exp(i theta_n)` on the (finite) support of
`ell` and the coordinate of the base point `z0` elsewhere (`LLFPActionVariationPath_apply_of_ne`, `_of_eq`). -/
def LLFPActionVariationPath (E : ℤ → ℝ) (ell : ℤ → ℤ) (hfin : (Function.support ell).Finite)
    (θ : ℤ → ℝ) (z0 : LLFPBirkhoffCoordinates) (s : ℝ) : LLFPBirkhoffCoordinates :=
  z0 + ∑ n ∈ hfin.toFinset,
    (LLFPActionVariationCurve E ell θ n s - (z0 : ℤ → ℂ) n) • lp.single 2 n (1 : ℂ)

section Path

variable (E : ℤ → ℝ) (ell : ℤ → ℤ) (hfin : (Function.support ell).Finite) (θ : ℤ → ℝ)
  (z0 : LLFPBirkhoffCoordinates)

theorem LLFPActionVariationPath_apply_of_ne (s : ℝ) {n : ℤ} (hn : ell n ≠ 0) :
    (LLFPActionVariationPath E ell hfin θ z0 s : ℤ → ℂ) n = LLFPActionVariationCurve E ell θ n s := by
  have hmem : n ∈ hfin.toFinset := by simpa using hn
  unfold LLFPActionVariationPath
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne (Ne.symm hb)]
  · intro h; exact absurd hmem h

theorem LLFPActionVariationPath_apply_of_eq (s : ℝ) {n : ℤ} (hn : ell n = 0) :
    (LLFPActionVariationPath E ell hfin θ z0 s : ℤ → ℂ) n = (z0 : ℤ → ℂ) n := by
  unfold LLFPActionVariationPath
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_eq_zero]
  · simp
  · intro b hb
    have hbn : b ≠ n := by
      rintro rfl
      simp [hn] at hb
    simp [Pi.single_eq_of_ne (Ne.symm hbn)]

/-- `I_n` of the path: `E_{-n} + s ell_n` on the support (where `E_{-n} + s ell_n > 0`), constant elsewhere. -/
theorem LLFPActionVariationPath_norm_sq (s : ℝ) {n : ℤ} (hn : ell n ≠ 0)
    (hpos : 0 < E (-n) + s * (ell n : ℝ)) :
    ‖(LLFPActionVariationPath E ell hfin θ z0 s : ℤ → ℂ) n‖ ^ 2 = E (-n) + s * (ell n : ℝ) := by
  rw [LLFPActionVariationPath_apply_of_ne E ell hfin θ z0 s hn]
  unfold LLFPActionVariationCurve
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hpos.le]

theorem LLFPActionVariationPath_contDiffOn (S : Set ℝ)
    (hpos : ∀ s ∈ S, ∀ n, ell n ≠ 0 → 0 < E (-n) + s * (ell n : ℝ)) :
    ContDiffOn ℝ 1 (LLFPActionVariationPath E ell hfin θ z0) S := by
  unfold LLFPActionVariationPath
  refine contDiffOn_const.add (ContDiffOn.sum fun n hn => ?_)
  have hn' : ell n ≠ 0 := by simpa using hn
  have hcurve : ContDiffOn ℝ 1 (fun s => LLFPActionVariationCurve E ell θ n s) S := by
    unfold LLFPActionVariationCurve
    have hsq : ContDiffOn ℝ 1 (fun s : ℝ => Real.sqrt (E (-n) + s * (ell n : ℝ))) S := by
      intro s hs
      have hlin : ContDiffAt ℝ 1 (fun s : ℝ => E (-n) + s * (ell n : ℝ)) s :=
        contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
      have := (Real.contDiffAt_sqrt (n := 1) (hpos s hs n hn').ne').comp s hlin
      exact this.contDiffWithinAt
    exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn hsq).mul contDiffOn_const)
  exact (hcurve.sub contDiffOn_const).smul contDiffOn_const

end Path

/-! ### The inverse path and the action derivative -/

section Inverse

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The two-sided inverse of `Phi_L` supplied by the conditional F0-006 equals `LLFPBirkhoffPeriodMapInv`. -/
theorem LLFPBirkhoffPeriodMapInv_eq_of_normalization
    (hN : LLFPPeriodBirkhoffNormalization L (LLFPBirkhoffPeriodMap L Φ))
    {Ψ : LLFPBirkhoffCoordinates → LLFPPeriodPhysicalL2 L}
    (hl : Function.LeftInverse Ψ (LLFPBirkhoffPeriodMap L Φ))
    (hr : Function.RightInverse Ψ (LLFPBirkhoffPeriodMap L Φ)) :
    LLFPBirkhoffPeriodMapInv L Φ = Ψ := by
  have _ := hN
  funext y
  have hinj : Function.Injective (LLFPBirkhoffPeriodMap L Φ) := hl.injective
  have := Function.leftInverse_invFun hinj (Ψ y)
  unfold LLFPBirkhoffPeriodMapInv
  have h2 : Function.invFun (LLFPBirkhoffPeriodMap L Φ) y =
      Function.invFun (LLFPBirkhoffPeriodMap L Φ) (LLFPBirkhoffPeriodMap L Φ (Ψ y)) := by
    rw [hr y]
  rw [h2, Function.leftInverse_invFun hinj (Ψ y)]

/-- Core: everything but the choice of the contract; `hN` is the conclusion of the (conditional) F0-006. -/
theorem LLFPQ5001_core (hN : LLFPPeriodBirkhoffNormalization L (LLFPBirkhoffPeriodMap L Φ))
    (E : ℤ → ℝ) (u0 : LLFPPeriodPhysicalL2 L) (ell : ℤ → ℤ)
    (hfin : (Function.support ell).Finite) (_hne : ell ≠ 0)
    (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) (θ : ℤ → ℝ) :
    ∃ δ > 0,
      ContDiffOn ℝ 1
        (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0)) (Set.Ioo (-δ) δ) ∧
      ContDiffOn ℝ 1
        (fun s => LLFPBirkhoffPeriodMapInv L Φ
          (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s))
        (Set.Ioo (-δ) δ) ∧
      ∀ n : ℤ,
        HasDerivAt (fun s => LLFPBirkhoffAction L Φ n (LLFPBirkhoffPeriodMapInv L Φ
          (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s))) (ell n : ℝ) 0 ∧
        deriv (fun s => LLFPBirkhoffAction L Φ n (LLFPBirkhoffPeriodMapInv L Φ
          (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s))) 0 = (ell n : ℝ) := by
  obtain ⟨Ψ, hl, hr, han⟩ := hN.exists_analytic_inverse
  have hInv := LLFPBirkhoffPeriodMapInv_eq_of_normalization L Φ hN hl hr
  set z0 := LLFPBirkhoffPeriodMap L Φ u0 with hz0
  -- the radius: all finitely many radicands stay positive
  have hev : ∀ᶠ s in nhds (0 : ℝ), ∀ n ∈ hfin.toFinset, 0 < E (-n) + s * (ell n : ℝ) := by
    refine (Filter.eventually_all_finset _).2 fun n hn => ?_
    have hn' : ell n ≠ 0 := by simpa using hn
    have hcont : Continuous fun s : ℝ => E (-n) + s * (ell n : ℝ) := by fun_prop
    have h0 : (0 : ℝ) < E (-n) + 0 * (ell n : ℝ) := by simpa using hactive n hn'
    exact hcont.continuousAt.eventually (lt_mem_nhds h0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hpos : ∀ s ∈ Set.Ioo (-δ) δ, ∀ n, ell n ≠ 0 → 0 < E (-n) + s * (ell n : ℝ) := by
    intro s hs n hn
    have hd : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨hs.1, hs.2⟩
    exact hball hd n (by simpa using hn)
  have hpath := LLFPActionVariationPath_contDiffOn E ell hfin θ z0 _ hpos
  refine ⟨δ, hδ, hpath, ?_, fun n => ?_⟩
  · rw [hInv]
    exact (han.contDiff (n := 1)).comp_contDiffOn hpath
  · -- I_n(u(s)) = |z_n(s)|^2
    have hI : ∀ s, LLFPBirkhoffAction L Φ n (LLFPBirkhoffPeriodMapInv L Φ
        (LLFPActionVariationPath E ell hfin θ z0 s)) =
        ‖(LLFPActionVariationPath E ell hfin θ z0 s : ℤ → ℂ) n‖ ^ 2 := by
      intro s
      unfold LLFPBirkhoffAction
      rw [hInv, hr]
    have hmem : Set.Ioo (-δ) δ ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ
    have hD : HasDerivAt (fun s => LLFPBirkhoffAction L Φ n (LLFPBirkhoffPeriodMapInv L Φ
        (LLFPActionVariationPath E ell hfin θ z0 s))) (ell n : ℝ) 0 := by
      by_cases hn : ell n = 0
      · have hconst : (fun s => LLFPBirkhoffAction L Φ n (LLFPBirkhoffPeriodMapInv L Φ
            (LLFPActionVariationPath E ell hfin θ z0 s))) = fun _ => ‖(z0 : ℤ → ℂ) n‖ ^ 2 := by
          funext s
          rw [hI, LLFPActionVariationPath_apply_of_eq E ell hfin θ z0 s hn]
        rw [hconst, hn]
        simpa using hasDerivAt_const (0 : ℝ) (‖(z0 : ℤ → ℂ) n‖ ^ 2)
      · have hlin : HasDerivAt (fun s : ℝ => E (-n) + s * (ell n : ℝ)) (ell n : ℝ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ell n : ℝ)).const_add (E (-n))
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [hmem] with s hs
        rw [hI]
        exact LLFPActionVariationPath_norm_sq E ell hfin θ z0 s hn (hpos s hs n hn)
    exact ⟨hD, hD.deriv⟩

end Inverse

/-! ### The conditional theorems -/

/-- The finer form: BK1-BK4 as the type `LLFPBirkhoffCanonicalMap` (in fact only `analytic_symm` is touched). -/
theorem LLFPQ5001_of_canonicalMap (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPBirkhoffCanonicalMap Φ)
    (E : ℤ → ℝ) (u0 : LLFPPeriodPhysicalL2 L) (ell : ℤ → ℤ)
    (hfin : (Function.support ell).Finite) (hne : ell ≠ 0)
    (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) (θ : ℤ → ℝ) :
    ∃ δ > 0,
      ContDiffOn ℝ 1
        (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0)) (Set.Ioo (-δ) δ) ∧
      ContDiffOn ℝ 1
        (fun s => LLFPBirkhoffPeriodMapInv L Φ
          (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s))
        (Set.Ioo (-δ) δ) ∧
      ∀ n : ℤ,
        HasDerivAt (fun s => LLFPBirkhoffAction L Φ n (LLFPBirkhoffPeriodMapInv L Φ
          (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s))) (ell n : ℝ) 0 ∧
        deriv (fun s => LLFPBirkhoffAction L Φ n (LLFPBirkhoffPeriodMapInv L Φ
          (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s))) 0 = (ell n : ℝ) :=
  LLFPQ5001_core L Φ (LLFPF0006Conditional_of_canonicalMap L Φ hB) E u0 ell hfin hne hactive θ

/-- **`LLFP-Q5-001`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (via the conditional `LLFP-F0-006`): for every `L > 0`, every
unit-period `Phi` satisfying the shared contract, every action sequence `E` (`I_n^E = E_{-n}`), every base point `u0`
(whose coordinates `Phi_L(u0)_n` are the unchanged ones off the support), every finitely supported nonzero integer
sequence `ell` supported in `{n : E_{-n} > 0}` and all phases `theta`, there is `delta > 0` such that the path
`z_n(s) = sqrt(E_{-n} + s ell_n) exp(i theta_n)` (support) / `Phi_L(u0)_n` (elsewhere) is `C^1` into `ell^2` on
`(-delta, delta)`, the inverse-Birkhoff path `u(s) = Phi_L^{-1}(z(s))` is `C^1` into `L^2(T_L)`, and
`d/ds I_n(u(s))` at `s = 0` equals `ell_n` for every `n` (`I_n(u) = |Phi_L(u)_n|^2`). -/
theorem LLFPQ5001_conditional (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (u0 : LLFPPeriodPhysicalL2 L) (ell : ℤ → ℤ)
    (hfin : (Function.support ell).Finite) (hne : ell ≠ 0)
    (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) (θ : ℤ → ℝ) :
    ∃ δ > 0,
      ContDiffOn ℝ 1
        (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0)) (Set.Ioo (-δ) δ) ∧
      ContDiffOn ℝ 1
        (fun s => LLFPBirkhoffPeriodMapInv L Φ
          (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s))
        (Set.Ioo (-δ) δ) ∧
      ∀ n : ℤ,
        HasDerivAt (fun s => LLFPBirkhoffAction L Φ n (LLFPBirkhoffPeriodMapInv L Φ
          (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s))) (ell n : ℝ) 0 ∧
        deriv (fun s => LLFPBirkhoffAction L Φ n (LLFPBirkhoffPeriodMapInv L Φ
          (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) s))) 0 = (ell n : ℝ) :=
  LLFPQ5001_core L Φ (LLFPF0006Conditional_normalization L Φ hB) E u0 ell hfin hne hactive θ

/-- `LLFPBirkhoffPeriodMapInv` is the two-sided inverse of `Phi_L` (conditional F0-006). -/
theorem LLFPBirkhoffPeriodMapInv_left (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) :
    Function.LeftInverse (LLFPBirkhoffPeriodMapInv L Φ) (LLFPBirkhoffPeriodMap L Φ) :=
  Function.leftInverse_invFun
    (LLFPF0006Conditional_normalization L Φ hB).exists_analytic_inverse.choose_spec.1.injective

theorem LLFPBirkhoffPeriodMapInv_right (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) :
    Function.RightInverse (LLFPBirkhoffPeriodMapInv L Φ) (LLFPBirkhoffPeriodMap L Φ) := by
  obtain ⟨Ψ, hl, hr, _⟩ := (LLFPF0006Conditional_normalization L Φ hB).exists_analytic_inverse
  rw [LLFPBirkhoffPeriodMapInv_eq_of_normalization L Φ (LLFPF0006Conditional_normalization L Φ hB) hl hr]
  exact hr

/-- The torus form: if the base point lies in `K_E` (`I_n(u0) = E_{-n}` for all `n`), the path starts on `K_E`'s
action level: `I_n(u(0)) = E_{-n}`. -/
theorem LLFPQ5001_conditional_KE (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (u0 : LLFPPeriodPhysicalL2 L)
    (hK : ∀ n, LLFPBirkhoffAction L Φ n u0 = E (-n)) (ell : ℤ → ℤ)
    (hfin : (Function.support ell).Finite) (hactive : ∀ n, ell n ≠ 0 → 0 < E (-n)) (θ : ℤ → ℝ) (n : ℤ) :
    LLFPBirkhoffAction L Φ n (LLFPBirkhoffPeriodMapInv L Φ
      (LLFPActionVariationPath E ell hfin θ (LLFPBirkhoffPeriodMap L Φ u0) 0)) = E (-n) := by
  have hr := LLFPBirkhoffPeriodMapInv_right L Φ hB
  unfold LLFPBirkhoffAction
  rw [hr]
  by_cases hn : ell n = 0
  · rw [LLFPActionVariationPath_apply_of_eq E ell hfin θ _ 0 hn]
    exact hK n
  · have hp : 0 < E (-n) + 0 * (ell n : ℝ) := by simpa using hactive n hn
    rw [LLFPActionVariationPath_norm_sq E ell hfin θ _ 0 hn hp]
    simp

end LiebLiniger.FixedPeriod.Conditional
