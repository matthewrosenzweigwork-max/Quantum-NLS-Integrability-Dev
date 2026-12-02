import LiebLiniger.FixedPeriod.Quantum.HusimiMatrix

/-! Actual off-diagonal polynomial moments of the planar coherent kernels.
This is the analytic prerequisite of Q2-014. The displayed matrix coefficients
are computed from Lebesgue integrals; physical anti-normal identification is a
separate consumer. No physical operator identity is assumed here. -/
noncomputable section
open MeasureTheory Set Finset
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

/-- Literal z/bar-z monomial, including every zero exponent and d=0. -/
def husimiCoordinateMonomial {d : ℕ} (p q : Fin d → ℕ) (z : Fin d → ℂ) : ℂ :=
  ∏ j, z j ^ p j * conj (z j) ^ q j

/-- Exact shifted factorial coefficient, retaining the source planar normalization.
The indicator expresses the actual occupation transition m+p=n+q. -/
def coherentMixedMomentValue (ε : ℝ) (m n p q : ℕ) : ℂ :=
  if m + p = n + q then
    (((Real.pi * ε)⁻¹ /
      Real.sqrt ((ε ^ m * (m.factorial : ℝ)) * (ε ^ n * (n.factorial : ℝ))) *
        (Real.pi * ε ^ (m + p + 1) * ((m + p).factorial : ℝ)) : ℝ) : ℂ)
  else 0

lemma coherentCrossKernel_monomial_eq (ε : ℝ) (m n p q : ℕ) (z : ℂ) :
    (z ^ p * conj z ^ q) * coherentCrossKernel ε m n z =
      ((((Real.pi * ε)⁻¹ /
        Real.sqrt ((ε ^ m * (m.factorial : ℝ)) * (ε ^ n * (n.factorial : ℝ)))) : ℝ) : ℂ) *
        gaussianMixedMonomial ε⁻¹ (m + p) (n + q) 0 z := by
  unfold coherentCrossKernel gaussianMixedMonomial
  have he : -‖z‖ ^ 2 / ε = -ε⁻¹ * ‖z‖ ^ 2 := by ring
  rw [he]
  simp only [Nat.mul_zero, pow_zero, one_mul, pow_add]
  push_cast
  ring

/-- Earn absolute integrability before computing an off-diagonal moment. -/
theorem integrable_coherentCrossKernel_monomial (ε : ℝ) (hε : 0 < ε)
    (m n p q : ℕ) :
    Integrable (fun z : ℂ => (z ^ p * conj z ^ q) * coherentCrossKernel ε m n z) := by
  simp_rw [coherentCrossKernel_monomial_eq]
  exact (integrable_gaussianMixedMonomial ε⁻¹ (inv_pos.mpr hε)
    (m + p) (n + q) 0).const_mul _

lemma gaussianMixedMonomial_diagonal_zero (a : ℝ) (k : ℕ) (z : ℂ) :
    gaussianMixedMonomial a k k 0 z =
      ((‖z‖ ^ (2 * k) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  unfold gaussianMixedMonomial
  simp only [Nat.mul_zero, pow_zero, one_mul]
  have hz : z ^ k * conj z ^ k = ((‖z‖ ^ (2 * k) : ℝ) : ℂ) := by
    rw [← mul_pow, Complex.mul_conj']
    push_cast
    rw [pow_mul]
  rw [mul_assoc, hz]
  push_cast
  ring

/-- Mixed moments retain off-diagonal occupation transitions rather than discarding them. -/
theorem integral_coherentCrossKernel_monomial (ε : ℝ) (hε : 0 < ε)
    (m n p q : ℕ) :
    (∫ z : ℂ, (z ^ p * conj z ^ q) * coherentCrossKernel ε m n z) =
      coherentMixedMomentValue ε m n p q := by
  have _hi := integrable_coherentCrossKernel_monomial ε hε m n p q
  simp_rw [coherentCrossKernel_monomial_eq]
  rw [integral_const_mul]
  by_cases hshift : m + p = n + q
  · rw [← hshift]
    simp_rw [gaussianMixedMonomial_diagonal_zero]
    rw [integral_complex_ofReal,
      integral_planar_gaussian_moment ε⁻¹ (inv_pos.mpr hε), inv_inv]
    simp only [coherentMixedMomentValue, hshift, ite_true, Complex.ofReal_mul]
  · rw [integral_gaussianMixedMonomial_eq_zero ε⁻¹ (inv_pos.mpr hε)
      (m + p) (n + q) 0 hshift, mul_zero]
    simp only [coherentMixedMomentValue, hshift, ite_false]

lemma occupationCrossKernel_monomial_eq {d : ℕ} (ε : ℝ)
    (α β p q : Fin d → ℕ) (z : Fin d → ℂ) :
    husimiCoordinateMonomial p q z * occupationCrossKernel ε α β z =
      ∏ j, (z j ^ p j * conj (z j) ^ q j) *
        coherentCrossKernel ε (α j) (β j) (z j) := by
  simp only [husimiCoordinateMonomial, occupationCrossKernel, Finset.prod_mul_distrib]

/-- All finite-coordinate mixed moments are genuinely L1 for the actual product kernels. -/
theorem integrable_occupationCrossKernel_monomial {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α β p q : Fin d → ℕ) :
    Integrable (fun z : Fin d → ℂ =>
      husimiCoordinateMonomial p q z * occupationCrossKernel ε α β z) := by
  simp_rw [occupationCrossKernel_monomial_eq]
  exact Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℂ))
    (fun j => integrable_coherentCrossKernel_monomial ε hε (α j) (β j) (p j) (q j))

theorem integral_occupationCrossKernel_monomial {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α β p q : Fin d → ℕ) :
    (∫ z : Fin d → ℂ,
      husimiCoordinateMonomial p q z * occupationCrossKernel ε α β z) =
      ∏ j, coherentMixedMomentValue ε (α j) (β j) (p j) (q j) := by
  have _hi := integrable_occupationCrossKernel_monomial ε hε α β p q
  simp_rw [occupationCrossKernel_monomial_eq]
  rw [integral_fintype_prod_volume_eq_prod
    (fun j z => (z ^ p j * conj z ^ q j) * coherentCrossKernel ε (α j) (β j) z)]
  exact Finset.prod_congr rfl (fun j _ =>
    integral_coherentCrossKernel_monomial ε hε (α j) (β j) (p j) (q j))

lemma finiteOccupationMatrixDensity_monomial_expand {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ)
    (p q : Fin d → ℕ) (z : Fin d → ℂ) :
    husimiCoordinateMonomial p q z * finiteOccupationMatrixDensity ε α ρ z =
      ∑ i, ∑ j, ρ i j *
        (husimiCoordinateMonomial p q z * occupationCrossKernel ε (α j) (α i) z) := by
  unfold finiteOccupationMatrixDensity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem integrable_finiteOccupationMatrixDensity_monomial {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ)
    (p q : Fin d → ℕ) :
    Integrable (fun z : Fin d → ℂ =>
      husimiCoordinateMonomial p q z * finiteOccupationMatrixDensity ε α ρ z) := by
  simp_rw [finiteOccupationMatrixDensity_monomial_expand]
  apply integrable_finsetSum
  intro i hi
  apply integrable_finsetSum
  intro j hj
  exact (integrable_occupationCrossKernel_monomial ε hε (α j) (α i) p q).const_mul _

/-- The SAME reversed occupation density has an explicit mixed-monomial moment.
No diagonal-state assumption is used, so physical reduced-state coherences survive. -/
theorem integral_finiteOccupationMatrixDensity_monomial {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ)
    (p q : Fin d → ℕ) :
    (∫ z : Fin d → ℂ,
      husimiCoordinateMonomial p q z * finiteOccupationMatrixDensity ε α ρ z) =
      ∑ i, ∑ j, ρ i j *
        ∏ k, coherentMixedMomentValue ε (α j k) (α i k) (p k) (q k) := by
  have _hi := integrable_finiteOccupationMatrixDensity_monomial ε hε α ρ p q
  simp_rw [finiteOccupationMatrixDensity_monomial_expand]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul, integral_occupationCrossKernel_monomial ε hε]
    · intro j hj
      exact (integrable_occupationCrossKernel_monomial ε hε (α j) (α i) p q).const_mul _
  · intro i hi
    apply integrable_finsetSum
    intro j hj
    exact (integrable_occupationCrossKernel_monomial ε hε (α j) (α i) p q).const_mul _

end LiebLiniger.FixedPeriod.Quantum
