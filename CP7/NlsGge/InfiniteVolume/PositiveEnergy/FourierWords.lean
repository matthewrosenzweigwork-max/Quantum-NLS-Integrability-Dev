import NlsGge.Hierarchy.Positive.MidpointWordMajorant

/-!
# MO-15 adapters: finite-Fourier expansion of the zero-based operator (A1)

Proof-internal helper of `thm:MO-15`.  For a finite Fourier series `u = ∑_{n∈ι} c_n e^{iξ_n x}` the
zero-based graded operator `𝒜_u` splits into the diagonal derivative and plane-wave up/down
multiplications, matching the two off-diagonal branches of `DerivativePlacement.letterAction`.
-/

set_option autoImplicit false
open scoped ComplexConjugate

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement

/-- finite Fourier series `∑ c_n e^{iξ_n x}` -/
noncomputable def fourierSeries {ι : Type*} [Fintype ι] (c : ι → ℂ) (ξ : ι → ℝ) (x : ℝ) : ℂ :=
  ∑ n, c n * planeWave (ξ n) x

/-- diagonal part `(i/(k+1)) ∂ₓ h_k` -/
noncomputable def diagOp (h : GradedField) : GradedField :=
  fun k x => Complex.I / ((k : ℂ) + 1) * deriv (h k) x

/-- up multiplication by `e^{iqx}`: `(U_q h)_k = e^{iqx} h_{k-1}` -/
noncomputable def upOp (q : ℝ) (h : GradedField) : GradedField :=
  fun k x => planeWave q x * lowerGrade h k x

/-- down multiplication by `e^{iqx}`: `(D_q h)_k = e^{iqx} h_{k+1}` -/
noncomputable def downOp (q : ℝ) (h : GradedField) : GradedField :=
  fun k x => planeWave q x * h (k + 1) x

theorem conj_planeWave (q x : ℝ) : conj (planeWave q x) = planeWave (-q) x := by
  simp only [planeWave, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg]
  congr 1; ring

theorem conj_fourierSeries {ι : Type*} [Fintype ι] (c : ι → ℂ) (ξ : ι → ℝ) (x : ℝ) :
    conj (fourierSeries c ξ x) = ∑ n, conj (c n) * planeWave (-ξ n) x := by
  simp only [fourierSeries, map_sum, map_mul, conj_planeWave]

/-- A1: operator expansion for a finite Fourier series. -/
theorem zeroBasedOperator_fourier {ι : Type*} [Fintype ι] (c : ι → ℂ) (ξ : ι → ℝ)
    (h : GradedField) (k : ℕ) (x : ℝ) :
    zeroBasedOperator (fourierSeries c ξ) h k x =
      diagOp h k x + ∑ n, c n * upOp (ξ n) h k x +
        ∑ n, conj (c n) * downOp (-ξ n) h k x := by
  have e1 : fourierSeries c ξ x * lowerGrade h k x = ∑ n, c n * upOp (ξ n) h k x := by
    simp only [fourierSeries, upOp, Finset.sum_mul, mul_assoc]
  have e2 : conj (fourierSeries c ξ x) * h (k + 1) x = ∑ n, conj (c n) * downOp (-ξ n) h k x := by
    rw [conj_fourierSeries]
    simp only [downOp, Finset.sum_mul, mul_assoc]
  unfold zeroBasedOperator
  rw [e1, e2]
  rfl

end FourierWords
end NlsGge.Hierarchy.Positive
