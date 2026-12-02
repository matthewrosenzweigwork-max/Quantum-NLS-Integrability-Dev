import LiebLiniger.FixedPeriod.Quantum.VlaarSelectedOperator

/-! The free r=0 elementary terms are genuine scalar identity operators on
EVERY finite sector, including vacuum. They are derived from the empty-product
interval integral, not supplied as an alternative definition branch.
UNCOMPILED author source; no operator-comparison conclusion is asserted.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

theorem selectedCoordinateReplacement_zero {X : Type*} {n : ℕ}
    (e : Fin 0 ↪ Fin n) (x : Fin n → X) (y : Fin 0 → X) :
    selectedCoordinateReplacement e x y = x := by
  funext j
  exact selectedCoordinateReplacement_unselected e x y j (by
    rintro ⟨i, hi⟩
    exact Fin.elim0 i)

theorem vlaarPlusKernel_zero (L : ℝ) (ζ : ℂ)
    (z : TransferCoordinate 0 × TransferCoordinate 0) :
    vlaarPlusKernel L ζ 0 z = Complex.exp (Complex.I * ζ * ((-L / 2 : ℝ) : ℂ)) := by
  have hz : z ∈ vlaarPlusRegion L 0 :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  rw [vlaarPlusKernel, Set.indicator_of_mem hz]
  simp only [Fin.sum_univ_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]

theorem vlaarMinusKernel_zero (L : ℝ) (ζ : ℂ)
    (z : TransferCoordinate 0 × TransferCoordinate 0) :
    vlaarMinusKernel L ζ 0 z = Complex.exp (Complex.I * ζ * ((L / 2 : ℝ) : ℂ)) := by
  have hz : z ∈ vlaarMinusRegion L 0 :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  rw [vlaarMinusKernel, Set.indicator_of_mem hz]
  simp only [Fin.sum_univ_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]

theorem vlaarPlusSelectedOperator_zero {L : ℝ} (hL : 0 ≤ L)
    (ζ : ℂ) (n : ℕ) (e : Fin 0 ↪ Fin (0 + n))
    (u : ProductL2 (transferIntervalMeasure L) (Fin (0 + n))) :
    vlaarPlusSelectedOperator hL ζ 0 n e u =
      Complex.exp (Complex.I * ζ * ((-L / 2 : ℝ) : ℂ)) • u := by
  apply Lp.ext
  filter_upwards [(vlaarPlusSelectedOperator_integrable_and_apply hL ζ 0 n e u).2,
    Lp.coeFn_smul (Complex.exp (Complex.I * ζ * ((-L / 2 : ℝ) : ℂ))) u] with x hx hxu
  rw [hx, hxu]
  simp only [vlaarPlusKernel_zero, selectedCoordinateReplacement_zero, integral_const,
    measureReal_def, Measure.pi_empty_univ, ENNReal.toReal_one, one_smul, Pi.smul_apply, smul_eq_mul]

theorem vlaarMinusSelectedOperator_zero {L : ℝ} (hL : 0 ≤ L)
    (ζ : ℂ) (n : ℕ) (e : Fin 0 ↪ Fin (0 + n))
    (u : ProductL2 (transferIntervalMeasure L) (Fin (0 + n))) :
    vlaarMinusSelectedOperator hL ζ 0 n e u =
      Complex.exp (Complex.I * ζ * ((L / 2 : ℝ) : ℂ)) • u := by
  apply Lp.ext
  filter_upwards [(vlaarMinusSelectedOperator_integrable_and_apply hL ζ 0 n e u).2,
    Lp.coeFn_smul (Complex.exp (Complex.I * ζ * ((L / 2 : ℝ) : ℂ))) u] with x hx hxu
  rw [hx, hxu]
  simp only [vlaarMinusKernel_zero, selectedCoordinateReplacement_zero, integral_const,
    measureReal_def, Measure.pi_empty_univ, ENNReal.toReal_one, one_smul, Pi.smul_apply, smul_eq_mul]

/-- The full all-injection plus order zero is the source free phase on the
whole unsymmetric sector, including vacuum. -/
theorem vlaarPlusOrderOperator_zero {L : ℝ} (hL : 0 ≤ L)
    (γ : ℝ) (ζ : ℂ) (n : ℕ) :
    vlaarPlusOrderOperator hL γ ζ 0 n =
      Complex.exp (Complex.I * ζ * ((-L / 2 : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro u
  change ((γ : ℂ) ^ 0) • (∑ e : Fin 0 ↪ Fin (0 + n),
    vlaarPlusSelectedOperator hL ζ 0 n e u) = _
  simp only [pow_zero, one_smul]
  have he (e : Fin 0 ↪ Fin (0 + n)) := vlaarPlusSelectedOperator_zero hL ζ n e u
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  rfl

/-- The full all-injection minus order zero is the opposite free phase on the
whole unsymmetric sector, including vacuum. -/
theorem vlaarMinusOrderOperator_zero {L : ℝ} (hL : 0 ≤ L)
    (γ : ℝ) (ζ : ℂ) (n : ℕ) :
    vlaarMinusOrderOperator hL γ ζ 0 n =
      Complex.exp (Complex.I * ζ * ((L / 2 : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro u
  change ((γ : ℂ) ^ 0) • (∑ e : Fin 0 ↪ Fin (0 + n),
    vlaarMinusSelectedOperator hL ζ 0 n e u) = _
  simp only [pow_zero, one_smul]
  have he (e : Fin 0 ↪ Fin (0 + n)) := vlaarMinusSelectedOperator_zero hL ζ n e u
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  rfl

end LiebLiniger.FixedPeriod.Quantum
