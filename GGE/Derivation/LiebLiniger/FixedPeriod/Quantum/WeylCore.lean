import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

 








noncomputable section
open scoped ComplexConjugate
namespace LLFPWeylCandidate

section Gram
variable {ι E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Equal Gram matrices give equal inner products of finite combinations. -/
theorem gram_linearCombination (a : ι → E) (b : ι → F)
    (h : ∀ i j, inner ℂ (b i) (b j) = inner ℂ (a i) (a j))
    (c d : ι →₀ ℂ) :
    inner ℂ (Finsupp.linearCombination ℂ b c) (Finsupp.linearCombination ℂ b d) =
      inner ℂ (Finsupp.linearCombination ℂ a c) (Finsupp.linearCombination ℂ a d) := by
  classical
  simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
    inner_smul_left, inner_smul_right, h]

/-- This includes preservation of all finite linear relations. -/
theorem gram_linearCombination_norm (a : ι → E) (b : ι → F)
    (h : ∀ i j, inner ℂ (b i) (b j) = inner ℂ (a i) (a j))
    (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ b c‖ = ‖Finsupp.linearCombination ℂ a c‖ := by
  have hs : ‖Finsupp.linearCombination ℂ b c‖^2 =
      ‖Finsupp.linearCombination ℂ a c‖^2 := by
    calc
      _ = (inner ℂ (Finsupp.linearCombination ℂ b c)
          (Finsupp.linearCombination ℂ b c)).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
      _ = (inner ℂ (Finsupp.linearCombination ℂ a c)
          (Finsupp.linearCombination ℂ a c)).re :=
        congrArg Complex.re (gram_linearCombination a b h c c)
      _ = _ := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  nlinarith only [hs, norm_nonneg (Finsupp.linearCombination ℂ b c),
    norm_nonneg (Finsupp.linearCombination ℂ a c)]

/-- Extend directly along coefficient evaluation, avoiding a choice of span representation. -/
def extendGramFamily [CompleteSpace F] (a : ι → E) (b : ι → F)
    (h : ∀ i j, inner ℂ (b i) (b j) = inner ℂ (a i) (a j))
    (hd : DenseRange (Finsupp.linearCombination ℂ a)) : E →ₗᵢ[ℂ] F :=
  (Finsupp.linearCombination ℂ b).extendOfIsometry hd
    (gram_linearCombination_norm a b h)

@[simp]
theorem extendGramFamily_apply [CompleteSpace F] (a : ι → E) (b : ι → F)
    (h : ∀ i j, inner ℂ (b i) (b j) = inner ℂ (a i) (a j))
    (hd : DenseRange (Finsupp.linearCombination ℂ a)) (i : ι) :
    extendGramFamily a b h hd (a i) = b i := by
  classical
  have he := (Finsupp.linearCombination ℂ b).extendOfIsometry_eq hd
    (gram_linearCombination_norm a b h) (Finsupp.single i 1)
  simpa only [extendGramFamily, Finsupp.linearCombination_single, one_smul] using he
end Gram

/- The scalar calculation uses the real parameter t first; specializing
   t = sqrt ε and rewriting Real.sq_sqrt he gives the exact packet scaling. -/
section Scalar
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The exact logarithmic multiplier for V_(t^2,f). -/
def exponent (t : ℝ) (f g : H) : ℂ :=
  -((t : ℂ)^2 * (‖f‖ : ℂ)^2) / 2 + Complex.I * (t : ℂ) * inner ℂ f g

def shift (t : ℝ) (f g : H) : H := g + (Complex.I * (t : ℂ)) • f

/-- Cancellation of the Weyl-image Gram exponent. -/
theorem gram_exponent (t : ℝ) (f g h : H) :
    conj (exponent t f g) + exponent t f h +
      inner ℂ (shift t f g) (shift t f h) = inner ℂ g h := by
  -- Normalize the generic RCLike cast at the inner-product boundary before
  -- ring normalization: its syntactic cast otherwise differs from Complex.ofReal.
  have hself : inner ℂ f f = (‖f‖ : ℂ)^2 := by
    simpa only [RCLike.ofReal_eq_complex_ofReal] using
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f)
  simp only [exponent, shift, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, map_add, map_neg, map_div₀, map_mul,
    map_pow, Complex.conj_ofReal, Complex.conj_I, inner_conj_symm,
    hself]
  simp only [map_ofNat]
  ring_nf <;> simp only [Complex.I_sq] <;> abel_nf <;>
    simp only [neg_one_zsmul, neg_mul, mul_neg, one_mul, mul_one, neg_neg] <;> abel

/-- The image Gram scalar is exactly the original exponential kernel. -/
theorem gram_scalar (t : ℝ) (f g h : H) :
    conj (Complex.exp (exponent t f g)) * Complex.exp (exponent t f h) *
      Complex.exp (inner ℂ (shift t f g) (shift t f h)) =
        Complex.exp (inner ℂ g h) := by
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, gram_exponent]
end Scalar

end LLFPWeylCandidate
