import LiebLiniger.FixedPeriod.Spectral.FullWeight

/-! LLFP-S5-015: a literal finite even chemical perturbation preserves the
unchanged full factorial coefficient class. One neighborhood is chosen before
all perturbation parameters, polynomial arguments and lattice modes. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Spectral
open NlsGge NlsGge.Weights

/-- The literal finite source chemical polynomial, including its constant term. -/
def finiteChemicalPolynomial (J : ℕ) (d : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J+1), d j * r ^ (2*j)

/-- Modify only the first J+1 full-weight coefficients, with the exact (j!)⁴ factor. -/
def chemicalPerturbedCoefficients (c : ℕ → ℝ) (J : ℕ) (d : ℕ → ℝ)
    (t : ℝ) (j : ℕ) : ℝ :=
  if j ≤ J then c j - t * d j * (j.factorial : ℝ) ^ 4 else c j

/-- A strictly positive finite coefficient bound, retaining zero polynomials. -/
def chemicalPerturbationSize (J : ℕ) (d : ℕ → ℝ) : ℝ :=
  1 + ∑ j ∈ Finset.range (J+1), |d j| * (j.factorial : ℝ) ^ 4

theorem chemicalPerturbationSize_pos (J : ℕ) (d : ℕ → ℝ) :
    0 < chemicalPerturbationSize J d := by
  have hs : 0 ≤ ∑ j ∈ Finset.range (J+1), |d j| * (j.factorial : ℝ) ^ 4 :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (by positivity))
  dsimp [chemicalPerturbationSize]
  linarith only [hs]

/-- The finite coefficient bound is uniform in every altered index. -/
theorem chemicalPerturbationSize_bound (J : ℕ) (d : ℕ → ℝ) (j : ℕ) (hj : j ≤ J) :
    |d j| * (j.factorial : ℝ) ^ 4 ≤ chemicalPerturbationSize J d := by
  have h := Finset.single_le_sum
    (fun i (_ : i ∈ Finset.range (J+1)) =>
      mul_nonneg (abs_nonneg (d i)) (by positivity : 0 ≤ (i.factorial : ℝ) ^ 4))
    (show j ∈ Finset.range (J+1) from Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact h.trans (le_add_of_nonneg_left zero_le_one)

/-- The finite correction has an actual HasSum, before it is used with full series. -/
theorem finiteChemicalPolynomial_hasSum (J : ℕ) (d : ℕ → ℝ) (r : ℝ) :
    HasSum (fun j : ℕ => if j ≤ J then d j * r ^ (2*j) else 0)
      (finiteChemicalPolynomial J d r) := by
  have h : HasSum (fun j : ℕ => if j ≤ J then d j * r ^ (2*j) else 0)
      (∑ j ∈ Finset.range (J+1), if j ≤ J then d j * r ^ (2*j) else 0) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range (J+1)) (fun j hj => by
      rw [ite_eq_right]
      exact Nat.not_le.mpr (Nat.le_of_not_lt (Finset.mem_range.not.mp hj)))
  convert h using 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

/-- Termwise identity of the literal new full hierarchy and the finite correction. -/
theorem chemicalPerturbed_weightTerm (c : ℕ → ℝ) (J : ℕ) (d : ℕ → ℝ)
    (t r : ℝ) (j : ℕ) :
    weightTerm (chemicalPerturbedCoefficients c J d t) r j =
      weightTerm c r j - t * (if j ≤ J then d j * r ^ (2*j) else 0) := by
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  by_cases hj : j ≤ J
  · simp only [weightTerm, coefficient, chemicalPerturbedCoefficients, ite_eq_left hj]
    field_simp [hf]
  · simp only [weightTerm, coefficient, chemicalPerturbedCoefficients, ite_eq_right hj,
      mul_zero, sub_zero]

/-- One open neighborhood preserves all infinite coefficients uniformly,
identifies W_t exactly with W-t*b, and gives the source one-half rate bound
at EVERY real frequency. The interval and coefficient bounds are chosen before t,r. -/
theorem finite_chemical_perturbation (c : ℕ → ℝ) (b : CoefficientBounds c)
    (J : ℕ) (d : ℕ → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      ∃ bt : CoefficientBounds (chemicalPerturbedCoefficients c J d t),
        bt.lower = b.lower / 2 ∧ bt.upper = b.upper + b.lower / 2 ∧
        (∀ j : ℕ, c j / 2 ≤ chemicalPerturbedCoefficients c J d t j) ∧
        ∀ r : ℝ,
          HasSum (weightTerm (chemicalPerturbedCoefficients c J d t) r)
            (weight c r - t * finiteChemicalPolynomial J d r) ∧
          weight (chemicalPerturbedCoefficients c J d t) r =
            weight c r - t * finiteChemicalPolynomial J d r ∧
          weight c r / 2 ≤ weight c r - t * finiteChemicalPolynomial J d r := by
  let C : ℝ := chemicalPerturbationSize J d
  have hC : 0 < C := chemicalPerturbationSize_pos J d
  refine ⟨b.lower / (2*C), div_pos b.lower_pos (mul_pos (by norm_num) hC), ?_⟩
  intro t ht
  have htC : |t| * C < b.lower / 2 := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hC)).mp ht
    linarith only [h]
  have hshift (j : ℕ) (hj : j ≤ J) : |t * d j * (j.factorial : ℝ)^4| ≤ b.lower/2 := by
    have h := mul_le_mul_of_nonneg_left
      (chemicalPerturbationSize_bound J d j hj) (abs_nonneg t)
    have habs : |t * d j * (j.factorial : ℝ)^4| =
        |t| * (|d j| * (j.factorial : ℝ)^4) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j.factorial : ℝ)^4)]
      ring
    rw [habs]
    exact h.trans htC.le
  have hcoeff (j : ℕ) :
      b.lower/2 ≤ chemicalPerturbedCoefficients c J d t j ∧
      chemicalPerturbedCoefficients c J d t j ≤ b.upper+b.lower/2 ∧
      c j/2 ≤ chemicalPerturbedCoefficients c J d t j := by
    by_cases hj : j ≤ J
    · simp only [chemicalPerturbedCoefficients, ite_eq_left hj]
      have hs := abs_le.mp (hshift j hj)
      have hlo := b.lower_le j
      have hup := b.le_upper j
      constructor
      · linarith only [hs.2, hlo]
      constructor
      · linarith only [hs.1, hup]
      · linarith only [hs.2, hlo]
    · simp only [chemicalPerturbedCoefficients, ite_eq_right hj]
      have hlo := b.lower_le j
      have hup := b.le_upper j
      have hp := b.lower_pos
      exact ⟨by linarith only [hlo, hp], by linarith only [hup, hp],
        by linarith only [hlo, hp]⟩
  let bt : CoefficientBounds (chemicalPerturbedCoefficients c J d t) :=
    { lower := b.lower/2
      upper := b.upper+b.lower/2
      lower_pos := div_pos b.lower_pos (by norm_num)
      lower_le_upper := by linarith only [b.lower_le_upper, b.lower_pos]
      lower_le := fun j => (hcoeff j).1
      le_upper := fun j => (hcoeff j).2.1 }
  refine ⟨bt, rfl, rfl, fun j => (hcoeff j).2.2, ?_⟩
  intro r
  have hs := weightTerm_summable b.lower b.upper c b.lower_pos b.lower_le b.le_upper r
  have hst := weightTerm_summable bt.lower bt.upper _ bt.lower_pos bt.lower_le bt.le_upper r
  have hsum := hs.hasSum.sub ((finiteChemicalPolynomial_hasSum J d r).mul_left t)
  have hactual : HasSum (weightTerm (chemicalPerturbedCoefficients c J d t) r)
      (weight c r - t * finiteChemicalPolynomial J d r) := by
    apply hsum.congr_fun
    intro j
    exact chemicalPerturbed_weightTerm c J d t r j
  have hhalf : ∀ j : ℕ, (1/2 : ℝ) * weightTerm c r j ≤
      weightTerm (chemicalPerturbedCoefficients c J d t) r j := by
    intro j
    have hr : 0 ≤ r ^ (2*j) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) j
    have hc := div_le_div_of_nonneg_right ((hcoeff j).2.2)
      (by positivity : 0 ≤ (j.factorial : ℝ)^4)
    have hh := mul_le_mul_of_nonneg_right hc hr
    change (1/2 : ℝ) * (c j / (j.factorial : ℝ)^4 * r^(2*j)) ≤
      chemicalPerturbedCoefficients c J d t j / (j.factorial : ℝ)^4 * r^(2*j)
    calc
      _ = (c j / 2 / (j.factorial : ℝ)^4) * r^(2*j) := by ring
      _ ≤ _ := hh
  have hW := (hs.mul_left (1/2 : ℝ)).tsum_le_tsum hhalf hst
  rw [hs.tsum_mul_left] at hW
  change (1/2 : ℝ) * weight c r ≤ weight (chemicalPerturbedCoefficients c J d t) r at hW
  have heq : weight (chemicalPerturbedCoefficients c J d t) r =
      weight c r - t * finiteChemicalPolynomial J d r := hactual.tsum_eq
  refine ⟨hactual, heq, ?_⟩
  rw [heq] at hW
  linarith only [hW]

/-- The same neighborhood works simultaneously for every positive period and
all physical lattice modes; zero mode is not removed. -/
theorem finite_chemical_perturbation_lattice (c : ℕ → ℝ) (b : CoefficientBounds c)
    (J : ℕ) (d : ℕ → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      ∀ (L : ℝ) (_hL : 0 < L) (m : ℤ),
        weight c (2*Real.pi*(m:ℝ)/L) -
          t * finiteChemicalPolynomial J d (2*Real.pi*(m:ℝ)/L) ≥
        weight c (2*Real.pi*(m:ℝ)/L) / 2 := by
  obtain ⟨δ, hδ, h⟩ := finite_chemical_perturbation c b J d
  refine ⟨δ, hδ, ?_⟩
  intro t ht L _hL m
  obtain ⟨_bt, _, _, _, hr⟩ := h t ht
  exact (hr (2*Real.pi*(m:ℝ)/L)).2.2

end LiebLiniger.FixedPeriod.Spectral
