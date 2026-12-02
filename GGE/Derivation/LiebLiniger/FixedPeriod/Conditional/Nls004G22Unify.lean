import LiebLiniger.FixedPeriod.Conditional.Nls004G22Transport
import LiebLiniger.FixedPeriod.Conditional.Nls004G23Transport

/-! # NLS-004 G22/G23 vocabulary unification (support only)

The G22T literal aliases are definitionally the G23 public definitions; this file
records that by `rfl` and restates both G22T clauses in the G23 vocabulary.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot NlsGge.Weights

theorem G22T_Admissible_eq_Admissible : G22T_Admissible = Admissible := rfl

theorem G22T_admissible_iff_Admissible (b : ℝ) (d : ℕ → ℝ) (E : ℤ → ℝ) :
    G22T_Admissible b d E ↔ Admissible b d E := Iff.rfl

theorem G22T_polar_eq_polar (E : ℤ → ℝ) (θ : ℤ → Circle) :
    G22T_polar E θ = polar (E, θ) := rfl

theorem G22T_inverseActionAngle_eq_inverseActionAngle (E : ℤ → ℝ) (θ : ℤ → Circle) :
    G22T_inverseActionAngle E θ = inverseActionAngle (E, θ) := rfl

theorem G22T_reflectedGapDifference_eq_reflectedGapDifference :
    G22T_reflectedGapDifference = reflectedGapDifference := rfl

/-- Clause (i) of G22T in the G23 vocabulary. -/
theorem G22_discriminant_phase_independent_G23 {b lo up : ℝ} (hb : 0 < b)
    (d : BoundedCoefficients lo up) (E : ℤ → ℝ)
    (hE : Admissible b d.val E) (θ θ' : ℤ → Circle) (ζ : ℂ) :
    NlsGge.GK38.discrim (NlsGge.GK38.realSlice (inverseActionAngle (E, θ))) ζ =
      NlsGge.GK38.discrim (NlsGge.GK38.realSlice (inverseActionAngle (E, θ'))) ζ :=
  G22T_discriminant_phase_independent hb d E hE θ θ' ζ

/-- Clause (ii) of G22T in the G23 vocabulary. -/
theorem G22_summable_reflectedGapDifference_G23 {b lo up : ℝ} (hb : 0 < b)
    (d : BoundedCoefficients lo up) (E : ℤ → ℝ)
    (hE : Admissible b d.val E) (θ : ℤ → Circle) :
    Summable (fun m => |reflectedGapDifference (V b d.val)
      (inverseActionAngle (E, θ)) m|) :=
  G22T_summable_reflectedGapDifference hb d E hE θ

end LiebLiniger.FixedPeriod.Conditional.Nls004
