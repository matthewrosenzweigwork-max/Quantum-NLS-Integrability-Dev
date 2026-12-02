import Mathlib.Analysis.Complex.Norm

/-! Exact scalar identity required by the Hilbert-basis compression proof. -/
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

theorem q2003Complex_conj_mul_re_eq_norm_sq (z : ℂ) :
    (conj z * z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_conj_mul_self]
  change Complex.normSq z = ‖z‖ ^ 2
  exact Complex.normSq_eq_norm_sq z

end LiebLiniger.FixedPeriod.Quantum

end
