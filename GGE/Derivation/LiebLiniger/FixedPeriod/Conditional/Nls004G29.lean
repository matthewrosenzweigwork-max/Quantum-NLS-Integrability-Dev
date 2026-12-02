import LiebLiniger.FixedPeriod.Spectral.FiniteChemicalPerturbation

/-!
# NLS-004 G29: explicit finite-perturbation radius (SUPPORT-ONLY)

The existing `LiebLiniger.FixedPeriod.Spectral.finite_chemical_perturbation` provides
only an existential neighbourhood `δ`, which cannot be recovered by projection. This file
re-proves its coefficient-bound content with the radius exposed:

  `|t| < hc.lower / (2 * chemicalPerturbationSize J h)`

gives a coefficient bound for the perturbed class `chemicalPerturbedCoefficients c J h t`
with `lower = hc.lower / 2` and `upper = hc.upper + hc.lower / 2`.

No hypothesis is added, no smaller radius is used, and every `J`, every perturbation
sequence `h` (including `h = 0`) and every `J = 0` case are covered by the universal
quantification. The shared literal aliases of `Nls004Defs.lean` are not used by this
statement and are not imported.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open LiebLiniger.FixedPeriod.Spectral NlsGge

/-- Explicit-radius finite chemical perturbation: for every finite order `J`, every
perturbation sequence `h` and every `t` with `|t| < hc.lower / (2 * chemicalPerturbationSize J h)`,
the perturbed class has coefficient bounds `hc.lower / 2` and `hc.upper + hc.lower / 2`. -/
theorem finite_chemical_perturbation_radius (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    ∀ (J : ℕ) (h : ℕ → ℝ) (t : ℝ),
      |t| < hc.lower / (2 * chemicalPerturbationSize J h) →
      ∃ ht : CoefficientBounds (chemicalPerturbedCoefficients c J h t),
        ht.lower = hc.lower / 2 ∧ ht.upper = hc.upper + hc.lower / 2 := by
  intro J h t hr
  have hC : 0 < chemicalPerturbationSize J h := chemicalPerturbationSize_pos J h
  have htC : |t| * chemicalPerturbationSize J h < hc.lower / 2 := by
    have hm := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hC)).mp hr
    linarith only [hm]
  have hshift (j : ℕ) (hj : j ≤ J) : |t * h j * (j.factorial : ℝ)^4| ≤ hc.lower / 2 := by
    have hm := mul_le_mul_of_nonneg_left
      (chemicalPerturbationSize_bound J h j hj) (abs_nonneg t)
    have habs : |t * h j * (j.factorial : ℝ)^4| =
        |t| * (|h j| * (j.factorial : ℝ)^4) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j.factorial : ℝ)^4)]
      ring
    rw [habs]
    exact hm.trans htC.le
  have hcoeff (j : ℕ) :
      hc.lower / 2 ≤ chemicalPerturbedCoefficients c J h t j ∧
      chemicalPerturbedCoefficients c J h t j ≤ hc.upper + hc.lower / 2 := by
    have hlo := hc.lower_le j
    have hup := hc.le_upper j
    have hp := hc.lower_pos
    by_cases hj : j ≤ J
    · simp only [chemicalPerturbedCoefficients, ite_eq_left hj]
      have hs := abs_le.mp (hshift j hj)
      constructor
      · linarith only [hs.2, hlo]
      · linarith only [hs.1, hup]
    · simp only [chemicalPerturbedCoefficients, ite_eq_right hj]
      exact ⟨by linarith only [hlo, hp], by linarith only [hup, hp]⟩
  let bt : CoefficientBounds (chemicalPerturbedCoefficients c J h t) :=
    { lower := hc.lower / 2
      upper := hc.upper + hc.lower / 2
      lower_pos := div_pos hc.lower_pos (by norm_num)
      lower_le_upper := by linarith only [hc.lower_le_upper, hc.lower_pos]
      lower_le := fun j => (hcoeff j).1
      le_upper := fun j => (hcoeff j).2 }
  exact ⟨bt, rfl, rfl⟩

/-- `J = 0` instance: the radius is `hc.lower / (2 * (1 + |h 0|))`. -/
theorem finite_chemical_perturbation_radius_J_zero (c : ℕ → ℝ) (hc : CoefficientBounds c)
    (h : ℕ → ℝ) (t : ℝ) (hr : |t| < hc.lower / (2 * (1 + |h 0|))) :
    ∃ ht : CoefficientBounds (chemicalPerturbedCoefficients c 0 h t),
      ht.lower = hc.lower / 2 ∧ ht.upper = hc.upper + hc.lower / 2 := by
  have hS : chemicalPerturbationSize 0 h = 1 + |h 0| := by
    simp [chemicalPerturbationSize]
  apply finite_chemical_perturbation_radius c hc 0 h t
  rw [hS]
  exact hr

/-- `h = 0` instance: the perturbation is the zero sequence, the size is `1` and the
radius is `hc.lower / 2` for every finite order `J`. -/
theorem finite_chemical_perturbation_radius_zero_h (c : ℕ → ℝ) (hc : CoefficientBounds c)
    (J : ℕ) (t : ℝ) (hr : |t| < hc.lower / 2) :
    ∃ ht : CoefficientBounds (chemicalPerturbedCoefficients c J (fun _ => (0:ℝ)) t),
      ht.lower = hc.lower / 2 ∧ ht.upper = hc.upper + hc.lower / 2 := by
  have hS : chemicalPerturbationSize J (fun _ => (0:ℝ)) = 1 := by
    simp [chemicalPerturbationSize]
  apply finite_chemical_perturbation_radius c hc J (fun _ => (0:ℝ)) t
  rw [hS, mul_one]
  exact hr

end LiebLiniger.FixedPeriod.Conditional.Nls004
