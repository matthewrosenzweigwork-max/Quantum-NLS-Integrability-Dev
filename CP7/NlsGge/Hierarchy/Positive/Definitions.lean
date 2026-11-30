import Mathlib
import NlsGge.Hierarchy.RiccatiAttachedRecursionCore
import NlsGge.Hierarchy.RiccatiPolynomialEvaluationAPI
import NlsGge.Hierarchy.RiccatiSmoothJetDerivativeAfterProductPrerequisite

set_option autoImplicit false

/-!
# DEF-GRADED-CHARGES: graded components, positive densities, the two grade conventions


(identical text in `spec/statements/B01.tex`, lines 66-89), and the statements of
`thm:IN-FORMAL-RESOLVENT`, `thm:IN-GRADED-SYMMETRY`, `thm:IN-JACOBI`, `thm:IN-GRADE-CHANGE`.

Carrier convention.  A field is a raw function `u : ℝ → ℂ`.  A field on the circle
`ℝ / Lℤ` is an `L`-periodic function (`Function.Periodic u L`); a field on the line is any
function.  Smoothness (`ContDiff ℝ ∞ u`), periodicity, and compact support are hypotheses of
the theorems, never built into these definitions.  (A `SmoothLocal` field `u` of DEF-SMOOTH is
used through `u.toFun`.)  All derivatives are `deriv`, which is totalized; for the smooth
fields of the theorems every object below is smooth and `deriv` is the classical derivative.

Grade-indexed vectors of functions are `GradedField := ℕ → ℝ → ℂ`.

* ONE-BASED (POSITIVE) convention: index `m ≥ 1` is the grade; index `0` is the slot
  `F_{j,0} = 0`.  Recursion operator `A_u`, seed `F_0 = ū e₁`, components `F_{j,m}`.
* ZERO-BASED (AllOrder) convention: index `k ≥ 0` is the grade, `h_{-1} = 0`.
  Operator `𝒜_u`, seed `v_u = (u, 0, 0, …)`.

No closed or self-adjoint extension is part of these definitions.  Only definitions and
definitional sanity lemmas appear in this file.
-/

namespace NlsGge.Hierarchy.Positive

open scoped ComplexConjugate

noncomputable section

/-- Grade-indexed vectors of complex functions of one real variable. -/
abbrev GradedField : Type := ℕ → ℝ → ℂ

/-! ## One-based (POSITIVE) convention -/

/-- The one-based recursion operator `A_u` of the specified densities:
`(A_u h)_0 = 0` and, for `m ≥ 1`,
`(A_u h)_m = -(i/m) ∂ₓ h_m + i ū h_{m-1} - i u h_{m+1}`. -/
def oneBasedOperator (u : ℝ → ℂ) (h : GradedField) : GradedField :=
  fun m x =>
    if m = 0 then 0
    else -(Complex.I / (m : ℂ)) * deriv (h m) x + Complex.I * conj (u x) * h (m - 1) x
      - Complex.I * u x * h (m + 1) x

/-- The one-based seed `F_0 = ū e₁`: `F_{0,1} = ū`, `F_{0,m} = 0` for `m ≠ 1`. -/
def oneBasedSeed (u : ℝ → ℂ) : GradedField :=
  fun m x => if m = 1 then conj (u x) else 0

/-- The graded vector `F_j = A_u^j (ū e₁)`. -/
def gradedVector (u : ℝ → ℂ) (j : ℕ) : GradedField :=
  (oneBasedOperator u)^[j] (oneBasedSeed u)

/-- DEF-GRADED-CHARGES: the component `F_{j,m}(u; x)`. -/
def gradedComponent (j m : ℕ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  gradedVector u j m x

/-- DEF-GRADED-CHARGES: the specified positive density
`ρ_{2j}(u; x) = ∑_{m=1}^{j+1} |F_{j,m}(x)|²`. -/
def density (j : ℕ) (u : ℝ → ℂ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (j + 1), ‖gradedComponent j m u x‖ ^ 2

/-- DEF-GRADED-CHARGES: the charge `Q_{2j,L}(u) = ∫₀ᴸ ρ_{2j}(u; x) dx`. -/
def periodCharge (j : ℕ) (L : ℝ) (u : ℝ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..L, density j u x

/-! ## Zero-based (AllOrder) convention -/

/-- The lower neighbour `k ↦ h_{k-1}` with `h_{-1} = 0`. -/
def lowerGrade (h : GradedField) : GradedField
  | 0 => fun _ => 0
  | k + 1 => h k

/-- The zero-based operator
`(𝒜_u h)_k = (i/(k+1)) ∂ₓ h_k + u h_{k-1} + ū h_{k+1}`, `h_{-1} = 0`. -/
def zeroBasedOperator (u : ℝ → ℂ) (h : GradedField) : GradedField :=
  fun k x =>
    Complex.I / ((k : ℂ) + 1) * deriv (h k) x + u x * lowerGrade h k x
      + conj (u x) * h (k + 1) x

/-- The zero-based seed `v_u = (u, 0, 0, …)`. -/
def zeroBasedSeed (u : ℝ → ℂ) : GradedField :=
  fun k x => if k = 0 then u x else 0

/-! ## Riccati coefficients (reused exact recursion) -/

/-- The evaluated Riccati coefficient `p_k(u; x)`, using the existing exact finite recursion
`NlsGge.HierarchyRiccati.Core.p` (`p₁ = -ū`, `p_{k+1} = p_k' + u ∑_{a=1}^{k-1} p_{k-a} p_a`,
totalized by `p₀ = 0`) evaluated on the jets `(false, n) ↦ u⁽ⁿ⁾`, `(true, n) ↦ (ū)⁽ⁿ⁾`. -/
def riccatiCoefficient (u : ℝ → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  NlsGge.HierarchyRiccati.Core.riccatiJetEvaluation u x (NlsGge.HierarchyRiccati.Core.p k)

/-- `r_j = -i^{j-1} \overline{p_j}` (IN-FORMAL-RESOLVENT); `r_0 = 0` because `p_0 = 0`. -/
def resolventCoefficient (u : ℝ → ℂ) (j : ℕ) : ℝ → ℂ :=
  fun x => -(Complex.I ^ (j - 1)) * conj (riccatiCoefficient u j x)

/-- The formal series `r(z) = ∑_{j ≥ 1} r_j z^{-j}`, written as a power series in the formal
variable `X = z⁻¹` with coefficients in functions `ℝ → ℂ`. -/
def riccatiSeries (u : ℝ → ℂ) : PowerSeries (ℝ → ℂ) :=
  PowerSeries.mk (resolventCoefficient u)

/-- Coefficientwise spatial derivative `∂ₓ` of a formal series with function coefficients. -/
def spatialSeriesDeriv (s : PowerSeries (ℝ → ℂ)) : PowerSeries (ℝ → ℂ) :=
  PowerSeries.mk fun n => deriv (PowerSeries.coeff n s)

/-! ## Grade change, finite grades, pairings and norms -/

/-- The conjugate-linear grade change `(U h)_m = i^{m-1} \overline{h_{m-1}}` from zero-based
to one-based grades; the one-based slot `0` is `0`. -/
def gradeChange (h : GradedField) : GradedField :=
  fun m x => if m = 0 then 0 else Complex.I ^ (m - 1) * conj (h (m - 1) x)

/-- A graded vector has only finitely many nonzero grades. -/
def HasFiniteGrades (h : GradedField) : Prop :=
  ∃ N : ℕ, ∀ k, N ≤ k → h k = 0

/-- Pointwise squared `ℓ²` norm `∑_k |h_k(x)|²` (a genuine finite sum for finite-grade
vectors; `finsum` is `0` on infinite support, which never occurs in the theorems). -/
def pointwiseSqNorm (h : GradedField) (x : ℝ) : ℝ :=
  ∑ᶠ k, ‖h k x‖ ^ 2

/-- Periodic pairing `⟨h, g⟩ = ∑_k ∫₀ᴸ \overline{h_k} g_k`. -/
def periodPairing (L : ℝ) (h g : GradedField) : ℂ :=
  ∑ᶠ k, ∫ x in (0 : ℝ)..L, conj (h k x) * g k x

/-- Line pairing `⟨h, g⟩ = ∑_k ∫_ℝ \overline{h_k} g_k`. -/
def linePairing (h g : GradedField) : ℂ :=
  ∑ᶠ k, ∫ x, conj (h k x) * g k x

/-! ## Definitional sanity lemmas -/

theorem gradedVector_zero (u : ℝ → ℂ) : gradedVector u 0 = oneBasedSeed u := rfl

theorem gradedVector_succ (u : ℝ → ℂ) (j : ℕ) :
    gradedVector u (j + 1) = oneBasedOperator u (gradedVector u j) := by
  simp only [gradedVector, Function.iterate_succ_apply']

/-- `F_{0,1} = ū`. -/
theorem gradedComponent_zero_one (u : ℝ → ℂ) (x : ℝ) :
    gradedComponent 0 1 u x = conj (u x) := by
  simp [gradedComponent, gradedVector, oneBasedSeed]

/-- `F_{0,m} = 0` for `m ≠ 1`. -/
theorem gradedComponent_zero_of_ne (u : ℝ → ℂ) (m : ℕ) (hm : m ≠ 1) (x : ℝ) :
    gradedComponent 0 m u x = 0 := by
  simp [gradedComponent, gradedVector, oneBasedSeed, hm]

/-- `F_{j,0} = 0`. -/
theorem gradedComponent_grade_zero (j : ℕ) (u : ℝ → ℂ) (x : ℝ) :
    gradedComponent j 0 u x = 0 := by
  cases j with
  | zero => simp [gradedComponent, gradedVector, oneBasedSeed]
  | succ j => simp [gradedComponent, gradedVector_succ, oneBasedOperator]

/-- The literal recursion
`F_{j+1,m} = -(i/m) ∂ₓ F_{j,m} + i ū F_{j,m-1} - i u F_{j,m+1}` for `m ≥ 1`. -/
theorem gradedComponent_succ (j m : ℕ) (hm : 1 ≤ m) (u : ℝ → ℂ) (x : ℝ) :
    gradedComponent (j + 1) m u x =
      -(Complex.I / (m : ℂ)) * deriv (fun y => gradedComponent j m u y) x
        + Complex.I * conj (u x) * gradedComponent j (m - 1) u x
        - Complex.I * u x * gradedComponent j (m + 1) u x := by
  have hm0 : m ≠ 0 := by omega
  simp only [gradedComponent, gradedVector_succ, oneBasedOperator, hm0, ite_false]

theorem density_nonneg (j : ℕ) (u : ℝ → ℂ) (x : ℝ) : 0 ≤ density j u x :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Normalization `ρ₀ = |u|²`. -/
theorem density_zero (u : ℝ → ℂ) (x : ℝ) : density 0 u x = ‖u x‖ ^ 2 := by
  simp [density, gradedComponent_zero_one]

/-- `F_{1,1} = -i ∂ₓ ū`. -/
theorem gradedComponent_one_one (u : ℝ → ℂ) (x : ℝ) :
    gradedComponent 1 1 u x = -Complex.I * deriv (fun y => conj (u y)) x := by
  rw [gradedComponent_succ 0 1 le_rfl]
  simp [gradedComponent_grade_zero, gradedComponent_zero_one,
    gradedComponent_zero_of_ne u 2 (by decide)]

/-- `F_{1,2} = i ū²`. -/
theorem gradedComponent_one_two (u : ℝ → ℂ) (x : ℝ) :
    gradedComponent 1 2 u x = Complex.I * conj (u x) ^ 2 := by
  rw [gradedComponent_succ 0 2 (by decide)]
  have h2 : (fun y => gradedComponent 0 2 u y) = fun _ => 0 :=
    funext fun y => gradedComponent_zero_of_ne u 2 (by decide) y
  simp [h2, gradedComponent_zero_one, gradedComponent_zero_of_ne u 3 (by decide)]
  ring

/-- Normalization `ρ₂ = |u'|² + |u|⁴` (pointwise, for every function `u`). -/
theorem density_one (u : ℝ → ℂ) (x : ℝ) :
    density 1 u x = ‖deriv u x‖ ^ 2 + ‖u x‖ ^ 4 := by
  have hstar : deriv (fun y => conj (u y)) x = conj (deriv u x) :=
    deriv.star (f := u) (x := x)
  have hIcc : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
  rw [density, hIcc, Finset.sum_pair (by decide), gradedComponent_one_one,
    gradedComponent_one_two, hstar]
  simp [norm_pow]
  ring

/-- Normalization `Q_{0,L} = ∫₀ᴸ |u|²`. -/
theorem periodCharge_zero (L : ℝ) (u : ℝ → ℂ) :
    periodCharge 0 L u = ∫ x in (0 : ℝ)..L, ‖u x‖ ^ 2 := by
  simp only [periodCharge, density_zero]

/-- Normalization `Q_{2,L} = ∫₀ᴸ (|u'|² + |u|⁴)`. -/
theorem periodCharge_one (L : ℝ) (u : ℝ → ℂ) :
    periodCharge 1 L u = ∫ x in (0 : ℝ)..L, (‖deriv u x‖ ^ 2 + ‖u x‖ ^ 4) := by
  simp only [periodCharge, density_one]

/-- `p₀ = 0` in the reused totalized recursion, hence `r₀ = 0`. -/
theorem resolventCoefficient_zero (u : ℝ → ℂ) : resolventCoefficient u 0 = 0 := by
  funext x
  simp [resolventCoefficient, riccatiCoefficient, NlsGge.HierarchyRiccati.Core.p,
    NlsGge.HierarchyRiccati.Core.riccatiJetEvaluation]

end

end NlsGge.Hierarchy.Positive
