import LiebLiniger.FixedPeriod.Quantum.Q1017OneBetheRepresentativeIntegral

/-! Concrete source A/D one-slot actions on the same physical one-particle
Bethe vector. The actual L² representative is substituted only after the
qualified AE/interval bridge. Source candidate; no eigenvalue or all-N claim. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set intervalIntegral
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

private def q1017_singletonPowerset : Set.powersetCard (Fin 1) 1 :=
  ⟨Finset.univ, by simp⟩

private instance q1017_singletonPowersetUnique : Unique (Set.powersetCard (Fin 1) 1) where
  default := q1017_singletonPowerset
  uniq s := by
    apply Subtype.ext
    change s.val = Finset.univ
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [s.property]; decide)
    have hij : i = j := Subsingleton.elim _ _
    simpa only [hij] using hj

private theorem q1017_oneReplacement (e : Fin 1 ↪ Fin 1)
    (x y : Fin 1 → ℝ) : selectedCoordinateReplacement e x y = y := by
  funext i
  have hi : i = e 0 := Subsingleton.elim _ _
  rw [hi, selectedCoordinateReplacement_selected]
  congr 1
  exact Subsingleton.elim _ _

/-- In the genuine source increasing A expression, one selected coordinate
reduces to the single literal interval from the left endpoint to x. -/
theorem q1017_oneSlot_AOrdinaryFormula (ζ : ℂ) (φ : (Fin 1 → ℝ) → ℂ)
    (x : Fin 1 → ℝ) :
    transferAOrdinaryFormula L ζ 0 0 φ x =
      Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
        ∫ y in (-L / 2)..(x 0), Complex.exp (Complex.I * ζ * ((x 0 - y : ℝ) : ℂ)) *
          φ (fun _ : Fin 1 => y) := by
  classical
  have he (e : Fin 1 ↪ Fin 1) : e 0 = 0 := Subsingleton.elim _ _
  have hphase (e : Fin 1 ↪ Fin 1) (t : ℝ) :
      (∑ i : Fin 1, (x (e i) - t)) = x 0 - t := by
    rw [Fin.sum_univ_one, he]
  have hcons (y : ℝ) : Fin.cons y (Fin.elim0 : Fin 0 → ℝ) = (fun _ : Fin 1 => y) := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  letI : Unique (Set.powersetCard (Fin (0 + 1 + 0)) (0 + 1)) :=
    q1017_singletonPowersetUnique
  simp only [transferAOrdinaryFormula]
  rw [Fintype.sum_unique]
  simp only [Nat.zero_add, Nat.add_zero, successiveOrdinaryIntervalIntegral, transferAInputLower, Fin.cases_zero,
    transferASelectedPhaseIntegrand, Function.comp_apply, Fin.sum_univ_one, Fin.cons_zero,
    he, q1017_oneReplacement, hcons]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [hphase]

/-- In the genuine source increasing D expression, one selected coordinate
reduces to the single literal interval from x to the right endpoint. -/
theorem q1017_oneSlot_DOrdinaryFormula (ζ : ℂ) (φ : (Fin 1 → ℝ) → ℂ)
    (x : Fin 1 → ℝ) :
    transferDOrdinaryFormula L ζ 0 0 φ x =
      Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
        ∫ y in (x 0)..(L / 2), Complex.exp (Complex.I * ζ * ((x 0 - y : ℝ) : ℂ)) *
          φ (fun _ : Fin 1 => y) := by
  classical
  have he (e : Fin 1 ↪ Fin 1) : e 0 = 0 := Subsingleton.elim _ _
  have hphase (e : Fin 1 ↪ Fin 1) (t : ℝ) :
      (∑ i : Fin 1, (x (e i) - t)) = x 0 - t := by
    rw [Fin.sum_univ_one, he]
  have hcons (y : ℝ) : Fin.cons y (Fin.elim0 : Fin 0 → ℝ) = (fun _ : Fin 1 => y) := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  letI : Unique (Set.powersetCard (Fin (0 + 1 + 0)) (0 + 1)) :=
    q1017_singletonPowersetUnique
  simp only [transferDOrdinaryFormula]
  rw [Fintype.sum_unique]
  simp only [Nat.zero_add, Nat.add_zero, successiveOrdinaryIntervalIntegral, transferDInputUpper, Fin.lastCases_last,
    transferDSelectedPhaseIntegrand, Function.comp_apply, Fin.sum_univ_one, Fin.cons_zero,
    he, q1017_oneReplacement, hcons]
  have hlast (f : Fin 0 → ℝ) : Fin.lastCases (L / 2) f (0 : Fin 1) = L / 2 := by
    exact Fin.lastCases_last
  simp only [hlast]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [hphase]

/-- Actual source A Wick coefficient acting on the SAME physical Bethe vector,
with its own representative substituted by the checked phase evaluation. -/
theorem q1017OneBetheVector_A_action_evaluated (k ε : ℝ) (ζ : ℂ) (hz : ζ.im ≠ 0) :
    ∀ᵐ x ∂transferCoordinateMeasure L 1, x 0 ∈ Set.Icc (-L / 2) (L / 2) →
      physicalTransferWavefunction L 1
        (wickNumberMap (volume : Measure (AddCircle L)) ε
          (transferCoefficientAOperator L ζ 1) 1 (q1017OneBetheVector L k)) x =
      (ε : ℂ) * (Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
        (((Real.sqrt L : ℂ)⁻¹ * Complex.exp (Complex.I * ζ * (x 0 : ℂ))) *
          ((Complex.exp (Complex.I * ((k : ℂ) - ζ) * (x 0 : ℂ)) -
            Complex.exp (Complex.I * ((k : ℂ) - ζ) * ((-L / 2 : ℝ) : ℂ))) /
              (Complex.I * ((k : ℂ) - ζ))))) := by
  filter_upwards [q1017OneBetheVector_A_coordinate_action L k ε ζ] with x hx
  intro hI
  rw [hx, q1017_oneSlot_AOrdinaryFormula]
  rw [q1017OneBethe_physicalRepresentative_phase_integral L ζ k (x 0) (-L / 2) (x 0)
    hz le_rfl hI.1 hI.2]

/-- Actual source D Wick coefficient acting on the SAME physical Bethe vector,
including the original upper endpoint and interval orientation. -/
theorem q1017OneBetheVector_D_action_evaluated (k ε : ℝ) (ζ : ℂ) (hz : ζ.im ≠ 0) :
    ∀ᵐ x ∂transferCoordinateMeasure L 1, x 0 ∈ Set.Icc (-L / 2) (L / 2) →
      physicalTransferWavefunction L 1
        (wickNumberMap (volume : Measure (AddCircle L)) ε
          (transferCoefficientDOperator L ζ 1) 1 (q1017OneBetheVector L k)) x =
      (ε : ℂ) * (Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
        (((Real.sqrt L : ℂ)⁻¹ * Complex.exp (Complex.I * ζ * (x 0 : ℂ))) *
          ((Complex.exp (Complex.I * ((k : ℂ) - ζ) * ((L / 2 : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((k : ℂ) - ζ) * (x 0 : ℂ))) /
              (Complex.I * ((k : ℂ) - ζ))))) := by
  filter_upwards [q1017OneBetheVector_D_coordinate_action L k ε ζ] with x hx
  intro hI
  rw [hx, q1017_oneSlot_DOrdinaryFormula]
  rw [q1017OneBethe_physicalRepresentative_phase_integral L ζ k (x 0) (x 0) (L / 2)
    hz hI.1 hI.2 le_rfl]
end LiebLiniger.FixedPeriod.Quantum
end
