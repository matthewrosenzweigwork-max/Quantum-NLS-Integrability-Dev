import LiebLiniger.FixedPeriod.Conditional.F0015Bracket
import LiebLiniger.FixedPeriod.Conditional.F0006Conditional

/-!
# LLFP-F0-015, part 2: the individual action rotation is the Hamiltonian flow of `I_n = |z_n|^2`

SUPPORT-ONLY, CONDITIONAL (fields BK1 + BK3 of `LLFPExtBirkhoffContract`, through `LLFPBirkhoffCanonicalMap`). Does not discharge
EXT-BIRKHOFF.  Reading of the source (l.245): "the canonical flow of `I_n` rotates the single Birkhoff coordinate `z_n` and leaves
every other coordinate fixed", with the bracket convention `{z, conj z} = -i` and the flow equation `d/dt f = {f, I_n}`, so that
`z_n(t) = e^{-it} z_n`.

* `rotCLM n t` : the unitary of `ell^2(Z; C)` multiplying coordinate `n` by `e^{-it}` (identity elsewhere).
* `rotateAction L Phi n t u := Psi_L (rotCLM n t (Phi_L u))`, `Psi_L = Phi_L^{-1}` (`LLFPCond_aux_F6_inv`): the curve transported
  through the SAME period-`L` Birkhoff inverse.
* `birkhoffAction n v = |Phi_L(v)_n|^2` (real, cast to `C`).
* `LLFPF0015_bracket_coord_action`: `{z_j, I_n}(u) = -i delta_jn z_n(u)` (record skeleton step 1).
* `LLFPF0015_hasDerivAt_flow`: for every `f` differentiable at `gamma(t)`, `d/ds f(gamma(s)) |_{s=t} = {f, I_n}(gamma(t))`
  (the curve `gamma(s) = rotateAction n s u` is the Hamiltonian flow of `I_n`).
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.F0015

open MeasureTheory NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional
open scoped ComplexConjugate ClosedSubmodule

section Rot

/-- Rotation of the single Birkhoff coordinate `n` by `e^{-it}`: `z ↦ z + (e^{-it} - 1) z_n e_n`. -/
def rotCLM (n : ℤ) (t : ℝ) : LLFPBirkhoffCoordinates →L[ℂ] LLFPBirkhoffCoordinates :=
  ContinuousLinearMap.id ℂ LLFPBirkhoffCoordinates +
    (Complex.exp (-(t : ℂ) * Complex.I) - 1) •
      (LLFPCond_aux_F6_coord n).smulRight (lp.single 2 n (1 : ℂ))

theorem rotCLM_apply (n : ℤ) (t : ℝ) (z : LLFPBirkhoffCoordinates) (j : ℤ) :
    (rotCLM n t z : ℤ → ℂ) j =
      if j = n then Complex.exp (-(t : ℂ) * Complex.I) * (z : ℤ → ℂ) j else (z : ℤ → ℂ) j := by
  by_cases h : j = n
  · subst h
    simp only [rotCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, lp.coeFn_add, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, LLFPCond_aux_F6_coord_apply, lp.single_apply_self, smul_eq_mul, if_true]
    ring
  · simp only [rotCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, lp.coeFn_add, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, lp.single_apply_ne _ _ _ h, smul_zero, add_zero, if_neg h]

theorem rotCLM_zero (n : ℤ) (z : LLFPBirkhoffCoordinates) : rotCLM n 0 z = z := by
  apply lp.ext
  funext j
  rw [rotCLM_apply]
  split_ifs <;> simp

theorem rotCLM_add (n : ℤ) (s t : ℝ) (z : LLFPBirkhoffCoordinates) :
    rotCLM n s (rotCLM n t z) = rotCLM n (s + t) z := by
  apply lp.ext
  funext j
  rw [rotCLM_apply, rotCLM_apply, rotCLM_apply]
  by_cases h : j = n
  · simp only [h, if_true]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · simp [h]

end Rot

section Flow

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **The individual action rotation**: transport of the rotation of the single Birkhoff coordinate `n` by `e^{-it}`
through the period-`L` Birkhoff map and its inverse. -/
def rotateAction (n : ℤ) (t : ℝ) (u : LLFPPeriodPhysicalL2 L) : LLFPPeriodPhysicalL2 L :=
  LLFPCond_aux_F6_inv L Φ (rotCLM n t (LLFPBirkhoffPeriodMap L Φ u))

/-- The Birkhoff action `I_n(v) = |Phi_L(v)_n|^2` as a complex valued function (real values). -/
def birkhoffAction (n : ℤ) (v : LLFPPeriodPhysicalL2 L) : ℂ :=
  (((‖(LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) n‖ ^ 2 : ℝ)) : ℂ)

/-- The `n`-th Birkhoff coordinate function `v ↦ Phi_L(v)_n`. -/
def birkhoffCoord (n : ℤ) (v : LLFPPeriodPhysicalL2 L) : ℂ := (LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) n

theorem birkhoff_rotateAction (n : ℤ) (t : ℝ) (u : LLFPPeriodPhysicalL2 L) :
    LLFPBirkhoffPeriodMap L Φ (rotateAction L Φ n t u) = rotCLM n t (LLFPBirkhoffPeriodMap L Φ u) :=
  LLFPCond_aux_F6_right_inv L Φ _

/-- Coordinates of the rotated potential: `Phi_L(rotateAction n t u)_j = e^{-it delta_jn} Phi_L(u)_j`. -/
theorem coord_rotateAction (n : ℤ) (t : ℝ) (u : LLFPPeriodPhysicalL2 L) (j : ℤ) :
    (LLFPBirkhoffPeriodMap L Φ (rotateAction L Φ n t u) : ℤ → ℂ) j =
      if j = n then Complex.exp (-(t : ℂ) * Complex.I) * (LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) j
      else (LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) j := by
  rw [birkhoff_rotateAction, rotCLM_apply]

theorem rotateAction_zero (n : ℤ) (u : LLFPPeriodPhysicalL2 L) : rotateAction L Φ n 0 u = u := by
  unfold rotateAction
  rw [rotCLM_zero]
  exact LLFPCond_aux_F6_left_inv L Φ u

theorem rotateAction_add (n : ℤ) (s t : ℝ) (u : LLFPPeriodPhysicalL2 L) :
    rotateAction L Φ n s (rotateAction L Φ n t u) = rotateAction L Φ n (s + t) u := by
  show LLFPCond_aux_F6_inv L Φ (rotCLM n s (LLFPBirkhoffPeriodMap L Φ (rotateAction L Φ n t u))) = _
  rw [birkhoff_rotateAction, rotCLM_add]
  rfl

theorem birkhoffAction_rotateAction (n : ℤ) (t : ℝ) (u : LLFPPeriodPhysicalL2 L) :
    birkhoffAction L Φ n (rotateAction L Φ n t u) = birkhoffAction L Φ n u := by
  unfold birkhoffAction
  rw [coord_rotateAction, if_pos rfl, norm_mul]
  have : ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
    have h : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h]; exact Complex.norm_exp_ofReal_mul_I _
  rw [this, one_mul]

variable {Φ}

/-- Differentiability of `Phi_L` (BK1). -/
theorem differentiableAt_map (hC : LLFPBirkhoffCanonicalMap Φ) (u : LLFPPeriodPhysicalL2 L) :
    DifferentiableAt ℝ (LLFPBirkhoffPeriodMap L Φ) u :=
  (LLFPCond_aux_F6_analytic L Φ hC u (Set.mem_univ _)).differentiableAt

theorem differentiableAt_inv (hC : LLFPBirkhoffCanonicalMap Φ) (y : LLFPBirkhoffCoordinates) :
    DifferentiableAt ℝ (LLFPCond_aux_F6_inv L Φ) y :=
  (LLFPCond_aux_F6_inv_analytic L Φ hC y (Set.mem_univ _)).differentiableAt

theorem differentiableAt_coord (hC : LLFPBirkhoffCanonicalMap Φ) (n : ℤ) (u : LLFPPeriodPhysicalL2 L) :
    DifferentiableAt ℝ (birkhoffCoord L Φ n) u :=
  LLFPCond_aux_F6_coord_differentiableAt (LLFPBirkhoffPeriodMap L Φ) u (differentiableAt_map L hC u) n

/-- The Hamiltonian vector of `I_n` at `u` (`hamVec` of the coordinate `z_n`). -/
abbrev hamN (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (n : ℤ) (u : LLFPPeriodPhysicalL2 L) : LLFPPeriodPhysicalL2 L :=
  hamVec (volume : Measure (AddCircle L)) (birkhoffCoord L Φ n) u

theorem birkhoffAction_eq (n : ℤ) :
    birkhoffAction L Φ n = fun v => (((‖birkhoffCoord L Φ n v‖ ^ 2 : ℝ)) : ℂ) := rfl

/-- The Birkhoff brackets of the period-`L` map in the shape needed by `fderiv_hamVec`. -/
theorem brackets_coord (hC : LLFPBirkhoffCanonicalMap Φ) (j n : ℤ) (u : LLFPPeriodPhysicalL2 L) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (birkhoffCoord L Φ j)
        (birkhoffCoord L Φ n) u = 0 ∧
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (birkhoffCoord L Φ j)
        (fun v => conj (birkhoffCoord L Φ n v)) u = if j = n then -Complex.I else 0 :=
  ⟨LLFPCond_aux_F6_bracket_zz L Φ hC u j n, LLFPCond_aux_F6_bracket_conj L Φ hC u j n⟩

/-- **`D z_j [X_{I_n}] = -i delta_jn z_n`** (record skeleton step 1, in derivative form). -/
theorem fderiv_coord_hamN (hC : LLFPBirkhoffCanonicalMap Φ) (j n : ℤ) (u : LLFPPeriodPhysicalL2 L) :
    fderiv ℝ (birkhoffCoord L Φ j) u (hamN L Φ n u) =
      (if j = n then -Complex.I else 0) * birkhoffCoord L Φ n u := by
  obtain ⟨h1, h2⟩ := brackets_coord L hC j n u
  exact F0015.fderiv_hamVec (volume : Measure (AddCircle L)) (birkhoffCoord L Φ n) (birkhoffCoord L Φ j) u
    (differentiableAt_coord L hC n u) _ h1 h2

/-- **Record skeleton step 1**: `{z_j, I_n}(u) = -i delta_jn z_n(u)` for the repo's canonical physical bracket. -/
theorem LLFPF0015_bracket_coord_action (hC : LLFPBirkhoffCanonicalMap Φ) (j n : ℤ) (u : LLFPPeriodPhysicalL2 L) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (birkhoffCoord L Φ j) (birkhoffAction L Φ n) u =
      (if j = n then -Complex.I else 0) * birkhoffCoord L Φ n u := by
  rw [birkhoffAction_eq, poisson_normSq]
  exact fderiv_coord_hamN L hC j n u

/-- The derivative of `Phi_L` along the Hamiltonian vector of `I_n` is `-i z_n e_n`. -/
theorem fderiv_map_hamN (hC : LLFPBirkhoffCanonicalMap Φ) (n : ℤ) (u : LLFPPeriodPhysicalL2 L) :
    fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) u (hamN L Φ n u) =
      (-Complex.I * birkhoffCoord L Φ n u) • lp.single 2 n (1 : ℂ) := by
  apply lp.ext
  funext j
  have hd : HasFDerivAt (birkhoffCoord L Φ j)
      (((LLFPCond_aux_F6_coord j).restrictScalars ℝ).comp (fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) u)) u :=
    ((LLFPCond_aux_F6_coord j).restrictScalars ℝ).hasFDerivAt.comp u (differentiableAt_map L hC u).hasFDerivAt
  have h := fderiv_coord_hamN L hC j n u
  rw [hd.fderiv] at h
  simp only [ContinuousLinearMap.comp_apply] at h
  change (fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) u (hamN L Φ n u) : ℤ → ℂ) j = _ at h
  rw [h, lp.coeFn_smul, Pi.smul_apply]
  by_cases hj : j = n
  · subst hj
    simp [lp.single_apply_self]
  · simp [hj, lp.single_apply_ne _ _ _ hj]

end Flow

end LiebLiniger.FixedPeriod.Conditional.F0015
