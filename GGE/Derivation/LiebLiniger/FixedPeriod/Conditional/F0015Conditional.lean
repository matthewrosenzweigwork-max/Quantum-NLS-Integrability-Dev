import LiebLiniger.FixedPeriod.Conditional.F0015Rotation
import LiebLiniger.FixedPeriod.Conditional.F0012Conditional
import LiebLiniger.FixedPeriod.Conditional.F0014Bracket

/-!
# LLFP-F0-015 (CONDITIONAL on `LLFP-EXT-BIRKHOFF`): individual action rotation and discriminant invariance

SUPPORT-ONLY, no ledger credit. Providers EXT-BIRKHOFF / NLS-UNIT stay OPEN.

Original statement (atomic record, source l.243-245): in canonical complex Birkhoff coordinates, the Hamiltonian flow of
`I_n = |z_n|^2` rotates only coordinate `n`; with `{z, conj z} = -i` the `z_n` solution is `e^{-it} z_n`; the discriminant is
constant along this real action flow (proposed head `delta L (rotateAction L n t u) zeta = delta L u zeta`).

Proof skeleton (record): (1) `{z_j, I_n} = -i delta_jn z_n` (`LLFPF0015_bracket_coord_action`), solve the scalar ODE
(`rotCLM`, `hasDerivAt_rot`); (2) transport the curve through the same Birkhoff inverse (`rotateAction`,
`hasDerivAt_curve`, `LLFPF0015_hasDerivAt_flow`); (3) differentiate the discriminant along it and use F0-014
(`LLFPF0014_discriminant_action_bracket`), the identification `|Phi_L(v)_n|^2 = I_n^{(L)}(v)` being the action link
(BK6, `LLFPF0012_actionLink_of_field`).
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.F0015

open MeasureTheory NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ComplexConjugate ClosedSubmodule

/-- The scalar ODE: `s ↦ rotCLM n s z0` has derivative `-i z_n(t) e_n` at `t`. -/
theorem hasDerivAt_rot (n : ℤ) (z0 : LLFPBirkhoffCoordinates) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rotCLM n s z0)
      ((-Complex.I * (rotCLM n t z0 : ℤ → ℂ) n) • lp.single 2 n (1 : ℂ)) t := by
  have hc : HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ) * Complex.I))
      (Complex.exp (-(t : ℂ) * Complex.I) * (-1 * Complex.I)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    exact ((h1.neg).mul_const Complex.I).cexp
  have e : (fun s : ℝ => rotCLM n s z0) =
      fun s : ℝ => z0 + (Complex.exp (-(s : ℂ) * Complex.I) - 1) •
        ((z0 : ℤ → ℂ) n • lp.single 2 n (1 : ℂ)) := by
    funext s
    simp [rotCLM, LLFPCond_aux_F6_coord_apply]
  rw [e]
  have hy := ((hc.sub_const 1).smul_const ((z0 : ℤ → ℂ) n • lp.single 2 n (1 : ℂ))).const_add z0
  convert hy using 1
  rw [smul_smul, rotCLM_apply, if_pos rfl]
  congr 1
  ring

section Flow

variable (L : ℝ) [Fact (0 < L)] {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

theorem fderiv_inv_comp_map (hC : LLFPBirkhoffCanonicalMap Φ) (v : LLFPPeriodPhysicalL2 L)
    (w : LLFPPeriodPhysicalL2 L) :
    fderiv ℝ (LLFPCond_aux_F6_inv L Φ) (LLFPBirkhoffPeriodMap L Φ v)
      (fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) v w) = w := by
  have h1 : HasFDerivAt (LLFPBirkhoffPeriodMap L Φ) (fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) v) v :=
    (differentiableAt_map L hC v).hasFDerivAt
  have h2 : HasFDerivAt (LLFPCond_aux_F6_inv L Φ)
      (fderiv ℝ (LLFPCond_aux_F6_inv L Φ) (LLFPBirkhoffPeriodMap L Φ v)) (LLFPBirkhoffPeriodMap L Φ v) :=
    (differentiableAt_inv L hC _).hasFDerivAt
  have h3 := h2.comp v h1
  have h4 : (LLFPCond_aux_F6_inv L Φ ∘ LLFPBirkhoffPeriodMap L Φ) = id :=
    funext (LLFPCond_aux_F6_left_inv L Φ)
  rw [h4] at h3
  have h5 := h3.unique (hasFDerivAt_id v)
  exact congrArg (fun A => A w) h5

/-- **The curve `s ↦ rotateAction n s u` is an integral curve of the Hamiltonian vector field of `I_n`.** -/
theorem hasDerivAt_curve (hC : LLFPBirkhoffCanonicalMap Φ) (n : ℤ) (u : LLFPPeriodPhysicalL2 L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rotateAction L Φ n s u) (hamN L Φ n (rotateAction L Φ n t u)) t := by
  set v := rotateAction L Φ n t u with hv
  have hΦv : LLFPBirkhoffPeriodMap L Φ v = rotCLM n t (LLFPBirkhoffPeriodMap L Φ u) :=
    birkhoff_rotateAction L Φ n t u
  have hy := hasDerivAt_rot n (LLFPBirkhoffPeriodMap L Φ u) t
  have hΨ : HasFDerivAt (LLFPCond_aux_F6_inv L Φ)
      (fderiv ℝ (LLFPCond_aux_F6_inv L Φ) (rotCLM n t (LLFPBirkhoffPeriodMap L Φ u)))
      (rotCLM n t (LLFPBirkhoffPeriodMap L Φ u)) :=
    (differentiableAt_inv L hC _).hasFDerivAt
  have hc := hΨ.comp_hasDerivAt t hy
  have hy' : (-Complex.I * (rotCLM n t (LLFPBirkhoffPeriodMap L Φ u) : ℤ → ℂ) n) • lp.single 2 n (1 : ℂ) =
      fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) v (hamN L Φ n v) := by
    rw [fderiv_map_hamN L hC n v]
    unfold birkhoffCoord
    rw [hΦv]
  have e : fderiv ℝ (LLFPCond_aux_F6_inv L Φ) (rotCLM n t (LLFPBirkhoffPeriodMap L Φ u))
      ((-Complex.I * (rotCLM n t (LLFPBirkhoffPeriodMap L Φ u) : ℤ → ℂ) n) • lp.single 2 n (1 : ℂ)) =
      hamN L Φ n v := by
    rw [hy', ← hΦv]
    exact fderiv_inv_comp_map L hC v _
  rw [e] at hc
  exact hc

/-- **Hamiltonian flow property**: for every `f` differentiable at `gamma(t)`, `d/ds f(gamma(s))|_{s=t} = {f, I_n}(gamma(t))`
(canonical physical bracket, `I_n = |Phi_L(.)_n|^2`). -/
theorem LLFPF0015_hasDerivAt_flow (hC : LLFPBirkhoffCanonicalMap Φ) (n : ℤ) (u : LLFPPeriodPhysicalL2 L) (t : ℝ)
    (f : LLFPPeriodPhysicalL2 L → ℂ) (hf : DifferentiableAt ℝ f (rotateAction L Φ n t u)) :
    HasDerivAt (fun s : ℝ => f (rotateAction L Φ n s u))
      (q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) f (birkhoffAction L Φ n)
        (rotateAction L Φ n t u)) t := by
  have h := hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_curve L hC n u t)
  rw [birkhoffAction_eq, poisson_normSq]
  exact h

/-- The action link: `|Phi_L(v)_n|^2 = I_n^{(L)}(v)` (BK6 via F0-007/F0-012) turns `I_n` into the F0-014 object. -/
theorem birkhoffAction_eq_gapAction
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n) (n : ℤ) :
    birkhoffAction L Φ n = fun v : LLFPPeriodPhysicalL2 L => (periodGapAction L v n : ℂ) := by
  funext v
  unfold birkhoffAction
  rw [LLFPF0012_actionLink_of_field L Φ hact v n]

/-- **LLFP-F0-015, finer form** (hypotheses `LLFPBirkhoffCanonicalMap Φ` = BK1-BK4 and the bare action field BK6):
the discriminant is constant along the action rotation `rotateAction n`. -/
theorem LLFPF0015_discriminant_of_fields (hC : LLFPBirkhoffCanonicalMap Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (n : ℤ) (t : ℝ) (ζ : ℂ) (u : LLFPPeriodPhysicalL2 L) :
    periodRawDiscriminant L (rotateAction L Φ n t u) ζ = periodRawDiscriminant L u ζ := by
  have hg : ∀ s : ℝ, HasDerivAt (fun r : ℝ => periodRawDiscriminant L (rotateAction L Φ n r u) ζ) 0 s := by
    intro s
    have h := LLFPF0015_hasDerivAt_flow L hC n u s (fun v => periodRawDiscriminant L v ζ)
      ((periodRawDiscriminant_analytic_real L ζ _ (Set.mem_univ _)).differentiableAt)
    rw [birkhoffAction_eq_gapAction L hact n, F0014.LLFPF0014_discriminant_action_bracket] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  simpa [rotateAction_zero] using h

/-- **LLFP-F0-015, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (graph parents F0-006, F0-014; contract fields BK1, BK3, BK6; not BK2,
BK4, BK5 beyond what F0-006's period transport uses).  For `L > 0`, every unit-period map `Phi` satisfying the shared contract,
every `n : Z`, `u in L^2(T_L; C)`, with `rotateAction n t u := Phi_L^{-1}(e^{-it} on coordinate n, identity elsewhere)(Phi_L u)`:
1. the coordinates of the rotated potential are `e^{-it} Phi_L(u)_n` at `n` and `Phi_L(u)_j` for `j ≠ n`;
2. `t ↦ rotateAction n t u` starts at `u` and is the Hamiltonian flow of `I_n = |Phi_L(.)_n|^2` in the canonical physical bracket:
   `d/ds f(gamma(s))|_t = {f, I_n}(gamma(t))` for every `f` differentiable at `gamma(t)`; and `{z_j, I_n} = -i delta_jn z_n`;
3. the discriminant is constant: `Delta(gamma(t))(zeta) = Delta(u)(zeta)` for all `t`, all complex `zeta`. -/
theorem LLFPF0015_conditional (Φ' : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (hB : LLFPExtBirkhoffContract Φ')
    (n : ℤ) (u : LLFPPeriodPhysicalL2 L) :
    (∀ (t : ℝ) (j : ℤ), (LLFPBirkhoffPeriodMap L Φ' (rotateAction L Φ' n t u) : ℤ → ℂ) j =
      if j = n then Complex.exp (-(t : ℂ) * Complex.I) * (LLFPBirkhoffPeriodMap L Φ' u : ℤ → ℂ) j
      else (LLFPBirkhoffPeriodMap L Φ' u : ℤ → ℂ) j) ∧
    rotateAction L Φ' n 0 u = u ∧
    (∀ (j : ℤ) (w : LLFPPeriodPhysicalL2 L),
      q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (birkhoffCoord L Φ' j) (birkhoffAction L Φ' n) w =
        (if j = n then -Complex.I else 0) * birkhoffCoord L Φ' n w) ∧
    (∀ (t : ℝ) (f : LLFPPeriodPhysicalL2 L → ℂ), DifferentiableAt ℝ f (rotateAction L Φ' n t u) →
      HasDerivAt (fun s : ℝ => f (rotateAction L Φ' n s u))
        (q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) f (birkhoffAction L Φ' n)
          (rotateAction L Φ' n t u)) t) ∧
    (∀ (t : ℝ) (ζ : ℂ), periodRawDiscriminant L (rotateAction L Φ' n t u) ζ = periodRawDiscriminant L u ζ) :=
  ⟨fun t j => coord_rotateAction L Φ' n t u j, rotateAction_zero L Φ' n u,
    fun j w => LLFPF0015_bracket_coord_action L hB.toCanonicalMap j n w,
    fun t f hf => LLFPF0015_hasDerivAt_flow L hB.toCanonicalMap n u t f hf,
    fun t ζ => LLFPF0015_discriminant_of_fields L hB.toCanonicalMap hB.action n t ζ u⟩

/-- The proposed head of the atomic record, with the contract visible: `Delta(rotateAction n t u)(zeta) = Delta(u)(zeta)`. -/
theorem LLFPF0015_discriminant_coordinate_rotation (Φ' : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ') (n : ℤ) (t : ℝ) (ζ : ℂ) (u : LLFPPeriodPhysicalL2 L) :
    periodRawDiscriminant L (rotateAction L Φ' n t u) ζ = periodRawDiscriminant L u ζ :=
  LLFPF0015_discriminant_of_fields L hB.toCanonicalMap hB.action n t ζ u

end Flow

end LiebLiniger.FixedPeriod.Conditional.F0015
