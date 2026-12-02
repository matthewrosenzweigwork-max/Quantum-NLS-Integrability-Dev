import LiebLiniger.FixedPeriod.Conditional.F0015Conditional
import LiebLiniger.FixedPeriod.FiniteRotations

/-!
# LLFP-F0-017, forward half (CONDITIONAL on `LLFP-EXT-BIRKHOFF`): equal actions imply equal discriminants

SUPPORT-ONLY, no ledger credit.  Providers EXT-BIRKHOFF / NLS-UNIT stay OPEN.

Original statement (atomic record `LLFP-F0-017`, source l.243-244): "For summable actions, Delta is constant on each corresponding Birkhoff
torus by finite-rotation invariance, density, and continuity."  Skeleton: "Apply F0-015 successively to finitely many rotations.  Pass to the
ell2 limit through continuous Phi inverse and Delta."

Content (the finite-collection corollary is NOT a theorem of F0-015, which has a single rotation and the group law for one coordinate):
* `rotateCoordinates_step`, `discriminant_finite_rotation`: `Delta(Psi_L(rot_theta(Phi_L u))) = Delta(u)` for every finitely supported angle
  vector `theta`, by induction on the support using `LLFPF0015_discriminant_coordinate_rotation` one coordinate at a time;
* `discriminant_eq_on_closure`: the same on the `ell2`-closure of the finite-rotation orbit (continuity of `Psi_L` = BK1 `analytic_symm`,
  and of `Delta(zeta)` = F0-005);
* `discriminant_eq_of_normSq_eq`: with F0-016 (`finite_rotations_dense`, exact), two potentials with the same `|Phi_L(.)_n|^2` have the same
  discriminant; `gapAction_eq_normSq` identifies `|Phi_L(v)_n|^2` with the F0-007 gap action `I_n^{(L)}` (BK6).
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.F0017

open MeasureTheory NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open LiebLiniger.FixedPeriod.Conditional.F0015
open LiebLiniger.FixedPeriod.FiniteRotations
open scoped ENNReal

section Rot

variable (L : ℝ) [Fact (0 < L)] {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

theorem rotateCoordinates_zero (z : LLFPBirkhoffCoordinates) :
    rotateCoordinates (fun _ => 0) z = z := by
  apply lp.ext
  funext j
  simp

/-- Peeling off the rotation of one coordinate `a` (`rotCLM a (-theta a)` rotates by the angle `theta a`). -/
theorem rotateCoordinates_step (θ : ℤ → ℝ) (a : ℤ) (z : LLFPBirkhoffCoordinates) :
    rotateCoordinates θ z = rotateCoordinates (Function.update θ a 0) (rotCLM a (-θ a) z) := by
  apply lp.ext
  funext j
  rw [rotateCoordinates_apply, rotateCoordinates_apply, rotCLM_apply]
  by_cases h : j = a
  · subst h
    simp
  · simp [h, Function.update_of_ne h]

/-- **Finite collections of rotations** (source l.243-244): `Delta` is invariant under `Psi_L ∘ rot_theta ∘ Phi_L` for every
`theta` with finite support. -/
theorem discriminant_finite_rotation_aux (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) :
    ∀ (s : Finset ℤ) (θ : ℤ → ℝ), (∀ n, n ∉ s → θ n = 0) → ∀ u : LLFPPeriodPhysicalL2 L,
      periodRawDiscriminant L
          (LLFPCond_aux_F6_inv L Φ (rotateCoordinates θ (LLFPBirkhoffPeriodMap L Φ u))) ζ =
        periodRawDiscriminant L u ζ := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro θ hθ u
    have hθ0 : θ = fun _ => 0 := funext fun n => hθ n (Finset.notMem_empty n)
    subst hθ0
    rw [rotateCoordinates_zero, LLFPCond_aux_F6_left_inv]
  | insert a s ha ih =>
    intro θ hθ u
    rw [rotateCoordinates_step θ a, ← birkhoff_rotateAction L Φ a (-θ a) u]
    have hθ' : ∀ n, n ∉ s → Function.update θ a 0 n = 0 := by
      intro n hn
      by_cases h : n = a
      · subst h
        simp
      · rw [Function.update_of_ne h]
        exact hθ n (by simp [h, hn])
    rw [ih _ hθ']
    exact LLFPF0015_discriminant_coordinate_rotation L Φ hB a (-θ a) ζ u

theorem LLFPF0017_discriminant_finite_rotation (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ)
    (hfin : Set.Finite {n | θ n ≠ 0}) (u : LLFPPeriodPhysicalL2 L) (ζ : ℂ) :
    periodRawDiscriminant L
        (LLFPCond_aux_F6_inv L Φ (rotateCoordinates θ (LLFPBirkhoffPeriodMap L Φ u))) ζ =
      periodRawDiscriminant L u ζ :=
  discriminant_finite_rotation_aux L hB ζ hfin.toFinset θ
    (fun n hn => by
      by_contra h
      exact hn (hfin.mem_toFinset.mpr h)) u

theorem discriminant_eq_on_orbit (hB : LLFPExtBirkhoffContract Φ) (u : LLFPPeriodPhysicalL2 L) (ζ : ℂ)
    {v : RotationL2} (hv : v ∈ finiteRotationOrbit (LLFPBirkhoffPeriodMap L Φ u)) :
    periodRawDiscriminant L (LLFPCond_aux_F6_inv L Φ v) ζ = periodRawDiscriminant L u ζ := by
  obtain ⟨θ, hfin, rfl⟩ := hv
  exact LLFPF0017_discriminant_finite_rotation L hB θ hfin u ζ

/-- Passage to the `ell^2` limit: continuity of `Psi_L` (BK1) and of `u ↦ Delta_u(zeta)` (F0-005). -/
theorem discriminant_eq_on_closure (hB : LLFPExtBirkhoffContract Φ) (u : LLFPPeriodPhysicalL2 L) (ζ : ℂ)
    {v : RotationL2} (hv : v ∈ closure (finiteRotationOrbit (LLFPBirkhoffPeriodMap L Φ u))) :
    periodRawDiscriminant L (LLFPCond_aux_F6_inv L Φ v) ζ = periodRawDiscriminant L u ζ := by
  have h1 : Continuous (LLFPCond_aux_F6_inv L Φ) :=
    continuousOn_univ.mp (LLFPCond_aux_F6_inv_analytic L Φ hB.toCanonicalMap).continuousOn
  have h2 : Continuous (fun w : LLFPPeriodPhysicalL2 L => periodRawDiscriminant L w ζ) :=
    continuousOn_univ.mp (periodRawDiscriminant_analytic_real L ζ).continuousOn
  have hclosed : IsClosed {z : RotationL2 |
      periodRawDiscriminant L (LLFPCond_aux_F6_inv L Φ z) ζ = periodRawDiscriminant L u ζ} :=
    isClosed_eq (h2.comp h1) continuous_const
  exact closure_minimal (fun w hw => discriminant_eq_on_orbit L hB u ζ hw) hclosed hv

theorem norm_sq_summable (z : LLFPBirkhoffCoordinates) : Summable (fun n : ℤ => ‖(z : ℤ → ℂ) n‖ ^ 2) := by
  have h2 := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) z
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
  exact h2.summable

/-- **Discriminant is constant on each action torus** (forward half): equal Birkhoff actions `|Phi_L(.)_n|^2` imply equal
discriminants (finite-rotation invariance + F0-016 density + continuity). -/
theorem discriminant_eq_of_normSq_eq (hB : LLFPExtBirkhoffContract Φ) (u v : LLFPPeriodPhysicalL2 L)
    (h : ∀ n : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) n‖ ^ 2 = ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n‖ ^ 2)
    (ζ : ℂ) : periodRawDiscriminant L v ζ = periodRawDiscriminant L u ζ := by
  have hI := norm_sq_summable (LLFPBirkhoffPeriodMap L Φ u)
  have hz : actionFiber (fun n : ℤ => ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n‖ ^ 2)
      (LLFPBirkhoffPeriodMap L Φ u) := fun n => rfl
  have hw : actionFiber (fun n : ℤ => ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n‖ ^ 2)
      (LLFPBirkhoffPeriodMap L Φ v) := h
  have hcl := finite_rotations_dense hI hz hw
  have := discriminant_eq_on_closure L hB u ζ hcl
  rwa [LLFPCond_aux_F6_left_inv] at this

/-- BK6 at period `L`: `|Phi_L(v)_n|^2 = I_n^{(L)}(v)` (F0-007 scaling through `LLFPF0012_actionLink_of_field`). -/
theorem gapAction_eq_normSq (hB : LLFPExtBirkhoffContract Φ) (v : LLFPPeriodPhysicalL2 L) (n : ℤ) :
    ‖(LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) n‖ ^ 2 = periodGapAction L v n := by
  have h := congrFun (birkhoffAction_eq_gapAction L hB.action n) v
  have h' : (((‖(LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) n‖ ^ 2 : ℝ)) : ℂ) = (periodGapAction L v n : ℂ) := h
  exact_mod_cast h'

/-- Forward half in terms of the gap actions `I_n^{(L)}`. -/
theorem LLFPF0017_discriminant_eq_of_actions_eq (hB : LLFPExtBirkhoffContract Φ)
    (u v : LLFPPeriodPhysicalL2 L) (h : ∀ n : ℤ, periodGapAction L u n = periodGapAction L v n) (ζ : ℂ) :
    periodRawDiscriminant L u ζ = periodRawDiscriminant L v ζ := by
  symm
  refine discriminant_eq_of_normSq_eq L hB u v (fun n => ?_) ζ
  rw [gapAction_eq_normSq L hB, gapAction_eq_normSq L hB, h n]

end Rot

end LiebLiniger.FixedPeriod.Conditional.F0017
