import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseBetheContact
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseBetheRootExistence
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
The physical two-particle relative-coordinate Bethe wavefunction has a
nonzero cusp at contact. This verifies the precise local obstruction to
first-order differentiability of the periodic lift. The global H²-domain
exclusion and physical Gibbs identification remain separate obligations.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

/-- The exact even local lift of the physical relative-coordinate Bethe
profile at the periodic contact, with its original period L and momentum k. -/
def betheContactLift (C k L : ℝ) (x : ℝ) : ℝ :=
  C * Real.cos (k * (|x| - L / 2))

private theorem betheContactLift_right (C k L : ℝ) :
    HasDerivWithinAt (betheContactLift C k L)
      (C * k * Real.sin (k * L / 2)) (Set.Ici 0) 0 := by
  apply (bethe_profile_contact_right_derivative C k L).hasDerivWithinAt.congr
  · intro x hx
    change 0 ≤ x at hx
    simp only [betheContactLift, abs_of_nonneg hx]
  · simp [betheContactLift]

private theorem betheContactLift_left (C k L : ℝ) :
    HasDerivWithinAt (betheContactLift C k L)
      (-(C * k * Real.sin (k * L / 2))) (Set.Iic 0) 0 := by
  have hneg : HasDerivAt (fun x : ℝ => -x) (-1) 0 := by
    have heq : (fun x : ℝ => -x) = -(id : ℝ → ℝ) := by
      funext x
      simp [Pi.neg_apply]
    rw [heq]
    exact (hasDerivAt_id (0 : ℝ)).neg
  have hprof : HasDerivAt (fun x : ℝ => C * Real.cos (k * (x - L / 2)))
      (C * k * Real.sin (k * L / 2)) (-(0 : ℝ)) := by
    simpa using bethe_profile_contact_right_derivative C k L
  have hcomp := hprof.comp (0 : ℝ) hneg
  have hbase : HasDerivAt
      (fun x : ℝ => C * Real.cos (k * ((-x) - L / 2)))
      (-(C * k * Real.sin (k * L / 2))) 0 := by
    convert hcomp using 1 <;> simp [Function.comp_def, mul_neg]
  apply hbase.hasDerivWithinAt.congr
  · intro x hx
    change x ≤ 0 at hx
    simp only [betheContactLift, abs_of_nonpos hx]
  · simp [betheContactLift]

/-- Distinct one-sided contact derivatives forbid differentiability of the
exact local periodic Bethe profile. -/
theorem betheContactLift_not_differentiableAt
    (C k L eps : ℝ) (hC : 0 < C) (heps : 0 < eps)
    (hphase : k * L / 2 ∈ Set.Ioo 0 (Real.pi / 2))
    (hroot : 2 * k * Real.tan (k * L / 2) = eps) :
    ¬ DifferentiableAt ℝ (betheContactLift C k L) 0 := by
  intro hd
  have hright := betheContactLift_right C k L
  have hleft := betheContactLift_left C k L
  have hglobal : HasDerivAt (betheContactLift C k L)
      (deriv (betheContactLift C k L) 0) 0 := hd.hasDerivAt
  have hrightEq : C * k * Real.sin (k * L / 2) =
      deriv (betheContactLift C k L) 0 := by
    have h := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq
      hright.hasFDerivWithinAt hglobal.hasDerivWithinAt.hasFDerivWithinAt
    have := congrArg (fun F : ℝ →L[ℝ] ℝ => F 1) h
    simpa using this
  have hleftEq : -(C * k * Real.sin (k * L / 2)) =
      deriv (betheContactLift C k L) 0 := by
    have h := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq
      hleft.hasFDerivWithinAt hglobal.hasDerivWithinAt.hasFDerivWithinAt
    have := congrArg (fun F : ℝ →L[ℝ] ℝ => F 1) h
    simpa using this
  have hjump := (bethe_profile_contact_derivative_jump C k L eps hC heps hphase hroot).2
  apply hjump
  nlinarith [hrightEq, hleftEq]

/-- For every positive period and coupling the original exact Bethe root
produces a contact profile which is not differentiable at the physical
periodic collision. No Bethe-root existence hypothesis is inserted. -/
theorem exists_betheContactLift_not_differentiableAt
    (L eps : ℝ) (hL : 0 < L) (heps : 0 < eps) :
    ∃ k : ℝ, 0 < k ∧ k < Real.pi / L ∧
      2 * k * Real.tan (k * L / 2) = eps ∧
      ∀ C : ℝ, 0 < C →
        ¬ DifferentiableAt ℝ (betheContactLift C k L) 0 := by
  obtain ⟨k, hk, hkbound, hroot⟩ := bethe_positive_root_exists L eps hL heps
  refine ⟨k, hk, hkbound, hroot, ?_⟩
  intro C hC
  exact betheContactLift_not_differentiableAt C k L eps hC heps
    (bethe_positive_root_phase L k hL hk hkbound) hroot

end LLFP.A009Reuse
