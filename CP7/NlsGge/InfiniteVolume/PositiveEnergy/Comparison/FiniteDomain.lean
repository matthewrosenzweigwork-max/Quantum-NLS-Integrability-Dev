import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.Spatial

/-!
# Source-domain real quantities `Q_j`, `V_j` (MO-11, MO-12)

The source introduces the real numbers `Q_j = w_j ∫ χ_y² ρ_{2j}` and `V_j = √Q_j` only after
all individual weighted integrals are known to be finite (Lemma MO-10).  Accordingly these
definitions take the finiteness proof as an argument: `toReal` is never applied to `⊤`, and
`weightedQFin_ofReal` characterizes `Q_j` exactly.  (The unrestricted totalized `weightedQ`/`weightedV` in
`Spatial.lean` are internal and are not used by the MO-11/MO-12 statements.)  No `sorry`.
-/
set_option autoImplicit false

open scoped ENNReal NNReal
open MeasureTheory

namespace NlsGge.InfiniteVolume.PositiveEnergy

noncomputable section

/-- `Q_j = w_j ∫ χ_y² ρ_{2j}` as a real number, on the finite source domain. -/
def weightedQFin (p a b lam y : ℝ) (u : ℝ → ℂ) (j : ℕ)
    (_h : weight p a b j * weightedIntegral lam y u j < ⊤) : ℝ :=
  (weight p a b j * weightedIntegral lam y u j).toReal

/-- `V_j = √Q_j`, on the finite source domain. -/
def weightedVFin (p a b lam y : ℝ) (u : ℝ → ℂ) (j : ℕ)
    (h : weight p a b j * weightedIntegral lam y u j < ⊤) : ℝ :=
  Real.sqrt (weightedQFin p a b lam y u j h)

/-- exact characterization of `Q_j` on its finite domain -/
theorem ofReal_weightedQFin (p a b lam y : ℝ) (u : ℝ → ℂ) (j : ℕ)
    (h : weight p a b j * weightedIntegral lam y u j < ⊤) :
    ENNReal.ofReal (weightedQFin p a b lam y u j h) = weight p a b j * weightedIntegral lam y u j :=
  ENNReal.ofReal_toReal h.ne

end

end NlsGge.InfiniteVolume.PositiveEnergy
