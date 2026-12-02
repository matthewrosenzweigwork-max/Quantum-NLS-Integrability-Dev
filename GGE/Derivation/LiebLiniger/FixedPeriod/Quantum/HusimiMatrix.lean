import LiebLiniger.FixedPeriod.Quantum.HusimiCompactness
import LiebLiniger.FixedPeriod.Quantum.HusimiOffDiagonal
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Concrete coherent occupation matrix kernels and their radial trace. -/

noncomputable section
open MeasureTheory Set Finset
open scoped Real ComplexConjugate ComplexOrder

namespace LiebLiniger.FixedPeriod.Quantum

/-- One-mode matrix kernel between occupations `m` and `n`, with exact Husimi normalization. -/
def coherentCrossKernel (ε : ℝ) (m n : ℕ) (z : ℂ) : ℂ :=
  (((Real.pi * ε)⁻¹ /
      Real.sqrt ((ε ^ m * (m.factorial : ℝ)) * (ε ^ n * (n.factorial : ℝ)))) : ℝ) *
    (Real.exp (-‖z‖ ^ 2 / ε) : ℂ) * z ^ m * conj z ^ n

lemma coherentCrossKernel_diagonal (ε : ℝ) (hε : 0 < ε) (n : ℕ) (z : ℂ) :
    coherentCrossKernel ε n n z = (coherentOccupationKernel ε n z : ℂ) := by
  unfold coherentCrossKernel coherentOccupationKernel
  rw [Real.sqrt_mul_self (by positivity : 0 ≤ ε ^ n * (n.factorial : ℝ))]
  have hz : z ^ n * conj z ^ n = ((‖z‖ ^ (2 * n) : ℝ) : ℂ) := by
    rw [← mul_pow, Complex.mul_conj']
    push_cast
    rw [pow_mul]
  calc
    _ = (((Real.pi * ε)⁻¹ / (ε ^ n * (n.factorial : ℝ))) : ℂ) *
        (Real.exp (-‖z‖ ^ 2 / ε) : ℂ) * (z ^ n * conj z ^ n) := by push_cast; ring
    _ = _ := by
      rw [hz]
      push_cast
      rw [div_pow, pow_mul]
      have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have he : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
      field_simp [hn, he]

lemma coherentCrossKernel_radial_eq (ε : ℝ) (m n s : ℕ) (z : ℂ) :
    (‖z‖ ^ (2 * s) : ℂ) * coherentCrossKernel ε m n z =
      (((Real.pi * ε)⁻¹ /
        Real.sqrt ((ε ^ m * (m.factorial : ℝ)) * (ε ^ n * (n.factorial : ℝ)))) : ℝ) *
        gaussianMixedMonomial ε⁻¹ m n s z := by
  unfold coherentCrossKernel gaussianMixedMonomial
  have he : -‖z‖ ^ 2 / ε = -ε⁻¹ * ‖z‖ ^ 2 := by ring
  rw [he]
  push_cast
  ring

lemma integrable_coherentCrossKernel_radial (ε : ℝ) (hε : 0 < ε) (m n s : ℕ) :
    Integrable (fun z : ℂ => (‖z‖ ^ (2 * s) : ℂ) * coherentCrossKernel ε m n z) := by
  simp_rw [coherentCrossKernel_radial_eq]
  exact (integrable_gaussianMixedMonomial ε⁻¹ (inv_pos.mpr hε) m n s).const_mul _

/-- The one-mode matrix moment is diagonal, with the previously proved occupation value. -/
theorem coherent_cross_moment (ε : ℝ) (hε : 0 < ε) (m n s : ℕ) :
    (∫ z : ℂ, (‖z‖ ^ (2 * s) : ℂ) * coherentCrossKernel ε m n z) =
      if m = n then (ε ^ s * ((n + s).factorial : ℝ) / (n.factorial : ℝ) : ℝ) else 0 := by
  have _hi := integrable_coherentCrossKernel_radial ε hε m n s
  by_cases hmn : m = n
  · subst m
    simp only [ite_true, coherentCrossKernel_diagonal ε hε,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    change (coherentOccupationMoment ε n s : ℂ) = _
    rw [coherent_diagonal_moment ε n s hε]
  · simp only [hmn, ite_false]
    simp_rw [coherentCrossKernel_radial_eq]
    rw [integral_const_mul,
      integral_gaussianMixedMonomial_eq_zero ε⁻¹ (inv_pos.mpr hε) m n s hmn, mul_zero]
    simp only [Complex.ofReal_zero]

/-- Genuine finite-dimensional occupation matrix kernel. -/
def occupationCrossKernel {d : ℕ} (ε : ℝ) (α β : Fin d → ℕ) (z : Fin d → ℂ) : ℂ :=
  ∏ j, coherentCrossKernel ε (α j) (β j) (z j)

lemma occupationCrossKernel_diagonal {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α : Fin d → ℕ) (z : Fin d → ℂ) :
    occupationCrossKernel ε α α z = (occupationProductKernel ε α z : ℂ) := by
  unfold occupationCrossKernel occupationProductKernel
  simp_rw [coherentCrossKernel_diagonal ε hε]
  norm_cast

lemma integrable_product_coherentCrossKernel_radial {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α β k : Fin d → ℕ) :
    Integrable (fun z : Fin d → ℂ =>
      ∏ j, (‖z j‖ ^ (2 * k j) : ℂ) * coherentCrossKernel ε (α j) (β j) (z j)) := by
  exact Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℂ))
    (fun j => integrable_coherentCrossKernel_radial ε hε (α j) (β j) (k j))

/-- A mismatched occupation coordinate kills every coordinatewise radial monomial. -/
lemma integral_product_coherentCrossKernel_eq_zero {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α β k : Fin d → ℕ) (hαβ : α ≠ β) :
    (∫ z : Fin d → ℂ,
      ∏ j, (‖z j‖ ^ (2 * k j) : ℂ) * coherentCrossKernel ε (α j) (β j) (z j)) = 0 := by
  have _hi := integrable_product_coherentCrossKernel_radial ε hε α β k
  rw [integral_fintype_prod_volume_eq_prod
    (fun j (z : ℂ) => (‖z‖ ^ (2 * k j) : ℂ) * coherentCrossKernel ε (α j) (β j) z)]
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ β j := Function.ne_iff.mp hαβ
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [coherent_cross_moment ε hε, ite_eq_right hj]
  exact Complex.ofReal_zero

lemma occupation_cross_radial_expand {d : ℕ} (ε : ℝ) (α β : Fin d → ℕ)
    (r : ℕ) (z : Fin d → ℂ) :
    (((∑ j, ‖z j‖ ^ 2) ^ r : ℝ) : ℂ) * occupationCrossKernel ε α β z =
      ∑ k ∈ piAntidiag (univ : Finset (Fin d)) r,
        (Nat.multinomial univ k : ℂ) *
          ∏ j, (‖z j‖ ^ (2 * k j) : ℂ) * coherentCrossKernel ε (α j) (β j) (z j) := by
  unfold occupationCrossKernel
  push_cast
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [← pow_mul, Finset.prod_mul_distrib]
  ring

lemma integrable_occupationCrossKernel_radial {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α β : Fin d → ℕ) (r : ℕ) :
    Integrable (fun z : Fin d → ℂ =>
      (((∑ j, ‖z j‖ ^ 2) ^ r : ℝ) : ℂ) * occupationCrossKernel ε α β z) := by
  simp_rw [occupation_cross_radial_expand]
  apply integrable_finsetSum
  intro k hk
  exact (integrable_product_coherentCrossKernel_radial ε hε α β k).const_mul _

/-- Exact finite-dimensional radial matrix moment: the diagonal survives and all cross terms vanish. -/
theorem occupation_cross_radial_moment {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α β : Fin d → ℕ) (r : ℕ) :
    (∫ z : Fin d → ℂ,
      (((∑ j, ‖z j‖ ^ 2) ^ r : ℝ) : ℂ) * occupationCrossKernel ε α β z) =
      if α = β then (ε ^ r * (((∑ j, α j) + d).ascFactorial r : ℝ) : ℝ) else 0 := by
  have _hi := integrable_occupationCrossKernel_radial ε hε α β r
  by_cases hαβ : α = β
  · subst β
    simp only [ite_true, occupationCrossKernel_diagonal ε hε, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    change (occupationRadialMoment ε α r : ℂ) = _
    rw [occupation_radial_moment ε hε]
  · simp only [hαβ, ite_false]
    simp_rw [occupation_cross_radial_expand]
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro k hk
      rw [integral_const_mul, integral_product_coherentCrossKernel_eq_zero ε hε α β k hαβ,
        mul_zero]
    · intro k hk
      exact (integrable_product_coherentCrossKernel_radial ε hε α β k).const_mul _

/-- The coherent Husimi matrix density: `<E(z), ρ E(z)>` in occupation coordinates. -/
def finiteOccupationMatrixDensity {ι : Type*} [Fintype ι] {d : ℕ} (ε : ℝ)
    (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ) (z : Fin d → ℂ) : ℂ :=
  ∑ i, ∑ j, ρ i j * occupationCrossKernel ε (α j) (α i) z

lemma finiteOccupationMatrixDensity_radial_expand {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ) (r : ℕ) (z : Fin d → ℂ) :
    (((∑ j, ‖z j‖ ^ 2) ^ r : ℝ) : ℂ) * finiteOccupationMatrixDensity ε α ρ z =
      ∑ i, ∑ j, ρ i j *
        ((((∑ l, ‖z l‖ ^ 2) ^ r : ℝ) : ℂ) * occupationCrossKernel ε (α j) (α i) z) := by
  unfold finiteOccupationMatrixDensity
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma integrable_finiteOccupationMatrixDensity_radial {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ) (r : ℕ) :
    Integrable (fun z : Fin d → ℂ =>
      (((∑ j, ‖z j‖ ^ 2) ^ r : ℝ) : ℂ) * finiteOccupationMatrixDensity ε α ρ z) := by
  simp_rw [finiteOccupationMatrixDensity_radial_expand]
  apply integrable_finsetSum
  intro i hi
  apply integrable_finsetSum
  intro j hj
  exact (integrable_occupationCrossKernel_radial ε hε (α j) (α i) r).const_mul _

/-- The radial Husimi moment is the literal trace of the diagonal number polynomial. -/
theorem finiteOccupationMatrixDensity_radial_trace {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (hα : Function.Injective α)
    (ρ : Matrix ι ι ℂ) (r : ℕ) :
    (∫ z : Fin d → ℂ,
      (((∑ j, ‖z j‖ ^ 2) ^ r : ℝ) : ℂ) * finiteOccupationMatrixDensity ε α ρ z) =
      ∑ i, ρ i i * (ε ^ r * (((∑ j, α i j) + d).ascFactorial r : ℝ) : ℝ) := by
  have _hi := integrable_finiteOccupationMatrixDensity_radial ε hε α ρ r
  simp_rw [finiteOccupationMatrixDensity_radial_expand]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · rw [Finset.sum_eq_single i]
      · rw [integral_const_mul, occupation_cross_radial_moment ε hε]
        simp only [ite_true]
      · intro j hj hji
        rw [integral_const_mul, occupation_cross_radial_moment ε hε,
          ite_eq_right (fun h => hji (hα h))]
        simp only [Complex.ofReal_zero, mul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    · intro j hj
      exact (integrable_occupationCrossKernel_radial ε hε (α j) (α i) r).const_mul _
  · intro i hi
    apply integrable_finsetSum
    intro j hj
    exact (integrable_occupationCrossKernel_radial ε hε (α j) (α i) r).const_mul _

/-- The integral of the actual finite matrix kernel equals its finite-dimensional trace. -/
theorem integral_finiteOccupationMatrixDensity {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (hα : Function.Injective α)
    (ρ : Matrix ι ι ℂ) :
    (∫ z : Fin d → ℂ, finiteOccupationMatrixDensity ε α ρ z) = Matrix.trace ρ := by
  have h := finiteOccupationMatrixDensity_radial_trace ε hε α hα ρ 0
  simpa only [pow_zero, Nat.ascFactorial_zero, Nat.cast_one, mul_one,
    Complex.ofReal_one, one_mul, Matrix.trace, Matrix.diag] using h

/-- A normalized coherent occupation wave on one complex mode. -/
def coherentModeWave (ε : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt ((Real.pi * ε)⁻¹) * Real.exp (-‖z‖ ^ 2 / (2 * ε)) /
    Real.sqrt (ε ^ n * (n.factorial : ℝ)) : ℝ) : ℂ) * z ^ n

lemma coherentCrossKernel_factor (ε : ℝ) (hε : 0 < ε) (m n : ℕ) (z : ℂ) :
    coherentCrossKernel ε m n z = coherentModeWave ε m z * conj (coherentModeWave ε n z) := by
  have hA : 0 ≤ ε ^ m * (m.factorial : ℝ) := by positivity
  have hC : 0 ≤ (Real.pi * ε)⁻¹ := by positivity
  have hsqrt : Real.sqrt ((Real.pi * ε)⁻¹) * Real.sqrt ((Real.pi * ε)⁻¹) =
      (Real.pi * ε)⁻¹ := Real.mul_self_sqrt hC
  have hexp : Real.exp (-‖z‖ ^ 2 / (2 * ε)) * Real.exp (-‖z‖ ^ 2 / (2 * ε)) =
      Real.exp (-‖z‖ ^ 2 / ε) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hcoef :
      (Real.sqrt ((Real.pi * ε)⁻¹) * Real.exp (-‖z‖ ^ 2 / (2 * ε)) /
        Real.sqrt (ε ^ m * (m.factorial : ℝ))) *
      (Real.sqrt ((Real.pi * ε)⁻¹) * Real.exp (-‖z‖ ^ 2 / (2 * ε)) /
        Real.sqrt (ε ^ n * (n.factorial : ℝ))) =
      ((Real.pi * ε)⁻¹ /
        Real.sqrt ((ε ^ m * (m.factorial : ℝ)) * (ε ^ n * (n.factorial : ℝ)))) *
          Real.exp (-‖z‖ ^ 2 / ε) := by
    rw [Real.sqrt_mul hA]
    calc
      _ = (Real.sqrt ((Real.pi * ε)⁻¹) * Real.sqrt ((Real.pi * ε)⁻¹)) *
          (Real.exp (-‖z‖ ^ 2 / (2 * ε)) * Real.exp (-‖z‖ ^ 2 / (2 * ε))) /
          (Real.sqrt (ε ^ m * (m.factorial : ℝ)) *
            Real.sqrt (ε ^ n * (n.factorial : ℝ))) := by ring
      _ = _ := by rw [hsqrt, hexp]; ring
  unfold coherentCrossKernel coherentModeWave
  rw [map_mul, map_pow]
  simp only [Complex.conj_ofReal]
  calc
    _ = ((((Real.pi * ε)⁻¹ /
        Real.sqrt ((ε ^ m * (m.factorial : ℝ)) * (ε ^ n * (n.factorial : ℝ)))) *
        Real.exp (-‖z‖ ^ 2 / ε) : ℝ) : ℂ) * (z ^ m * conj z ^ n) := by
      rw [Complex.ofReal_mul]
      ring
    _ = (((Real.sqrt ((Real.pi * ε)⁻¹) * Real.exp (-‖z‖ ^ 2 / (2 * ε)) /
        Real.sqrt (ε ^ m * (m.factorial : ℝ))) *
      (Real.sqrt ((Real.pi * ε)⁻¹) * Real.exp (-‖z‖ ^ 2 / (2 * ε)) /
        Real.sqrt (ε ^ n * (n.factorial : ℝ))) : ℝ) : ℂ) *
          (z ^ m * conj z ^ n) := by rw [hcoef]
    _ = _ := by rw [Complex.ofReal_mul]; ring

/-- The finite-dimensional normalized occupation wave is the product of the one-mode waves. -/
def occupationWave {d : ℕ} (ε : ℝ) (α : Fin d → ℕ) (z : Fin d → ℂ) : ℂ :=
  ∏ j, coherentModeWave ε (α j) (z j)

lemma occupationCrossKernel_factor {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α β : Fin d → ℕ) (z : Fin d → ℂ) :
    occupationCrossKernel ε α β z = occupationWave ε α z * conj (occupationWave ε β z) := by
  unfold occupationCrossKernel occupationWave
  simp_rw [coherentCrossKernel_factor ε hε]
  rw [Finset.prod_mul_distrib, map_prod]

/-- Positive finite matrices give pointwise nonnegative coherent Husimi densities. -/
theorem finiteOccupationMatrixDensity_nonneg {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (z : Fin d → ℂ) :
    0 ≤ finiteOccupationMatrixDensity ε α ρ z := by
  have h := hρ.dotProduct_mulVec_nonneg (fun i => occupationWave ε (α i) z)
  have heq : finiteOccupationMatrixDensity ε α ρ z =
      star (fun i => occupationWave ε (α i) z) ⬝ᵥ
        (Matrix.mulVec ρ (fun i => occupationWave ε (α i) z)) := by
    unfold finiteOccupationMatrixDensity
    simp_rw [occupationCrossKernel_factor ε hε]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    change ρ i j * (occupationWave ε (α j) z * conj (occupationWave ε (α i) z)) =
      conj (occupationWave ε (α i) z) * (ρ i j * occupationWave ε (α j) z)
    ring
  rw [heq]
  exact h

/-- Real nonnegative representative of the positive finite-matrix Husimi density. -/
def finiteOccupationMatrixRealDensity {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ) (z : Fin d → ℂ) : ℝ :=
  (finiteOccupationMatrixDensity ε α ρ z).re

/-- The real radial integral has precisely the nonnegative diagonal matrix weights. -/
theorem finiteOccupationMatrixRealDensity_radial_trace {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (hα : Function.Injective α)
    (ρ : Matrix ι ι ℂ) (r : ℕ) :
    (∫ z : Fin d → ℂ, (∑ j, ‖z j‖ ^ 2) ^ r * finiteOccupationMatrixRealDensity ε α ρ z) =
      ∑ i, (ρ i i).re * (ε ^ r * (((∑ j, α i j) + d).ascFactorial r : ℝ)) := by
  have hi := integrable_finiteOccupationMatrixDensity_radial ε hε α ρ r
  have h := congrArg Complex.re (finiteOccupationMatrixDensity_radial_trace ε hε α hα ρ r)
  have hr : (∫ z : Fin d → ℂ,
      ((((∑ j, ‖z j‖ ^ 2) ^ r : ℝ) : ℂ) * finiteOccupationMatrixDensity ε α ρ z).re) =
      (∫ z : Fin d → ℂ,
        (((∑ j, ‖z j‖ ^ 2) ^ r : ℝ) : ℂ) * finiteOccupationMatrixDensity ε α ρ z).re :=
    Complex.reCLM.integral_comp_comm hi
  rw [← hr] at h
  simpa only [finiteOccupationMatrixRealDensity, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.re_sum] using h

/-- The fixed-number estimate for every actual positive trace-one finite occupation matrix. -/
theorem finiteOccupationMatrixRealDensity_radial_bound {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (hα : Function.Injective α)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    (N r : ℕ) (hd : 1 ≤ d) (hN : ∀ i, ∑ j, α i j ≤ N) :
    (∫ z : Fin d → ℂ, (∑ j, ‖z j‖ ^ 2) ^ r * finiteOccupationMatrixRealDensity ε α ρ z) ≤
      (ε * ((N + d + r - 1 : ℕ) : ℝ)) ^ r := by
  have hwpos : ∀ i, 0 ≤ (ρ i i).re := fun i =>
    (Complex.nonneg_iff.mp (hρ.diag_nonneg (i := i))).1
  have hw : ∑ i, (ρ i i).re = 1 := by
    have h := congrArg Complex.re htrace
    simpa only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.one_re] using h
  rw [finiteOccupationMatrixRealDensity_radial_trace ε hε α hα]
  rw [← finiteOccupationDensity_radial_moment ε hε α (fun i => (ρ i i).re)]
  exact finiteOccupationDensity_radial_bound ε hε α (fun i => (ρ i i).re)
    hwpos hw N r hd hN

end LiebLiniger.FixedPeriod.Quantum
