import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# DEF-HI-GENERATOR: normalized local generators (literal definitions; hard-chain, round 44)


DEF-HI-GENERATOR, DEF-HI-TEMPORAL-MATRIX, IN-HIERARCHY-GENERATOR).  For independent fields `q, r : ℝ → ℂ`:
`A_0 = 1`, `B_0 = C_0 = 0`, `B_{n+1} = (i/2)(∂B_n + 2qA_n)`, `C_{n+1} = −(i/2)(∂C_n − 2rA_n)`,
`A_n = −½ Σ_{k=1}^{n−1}(A_kA_{n−k} + B_kC_{n−k})` (`n ≥ 1`); `P_j(u) = −2^{2j} B_{2j+1}(u, ū)`;
`S_n = [[A_n, B_n], [C_n, −A_n]]`, `V_j(ζ) = −i 2^{2j−1} Σ_{n=0}^{2j} S_n (iζ/2)^{2j−n}`.
`deriv` is the ordinary derivative of the (smooth, in every use) differential-polynomial field; no fallback branch.
-/

set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy

/-- `(A_n, B_n, C_n)` of DEF-HI-GENERATOR for independent fields `q, r`. -/
def generatorABC (q r : ℝ → ℂ) : ℕ → (ℝ → ℂ) × (ℝ → ℂ) × (ℝ → ℂ)
  | 0 => (fun _ => 1, fun _ => 0, fun _ => 0)
  | n + 1 =>
    ((fun x => -(1 / 2 : ℂ) * ∑ k ∈ (Finset.Ioo 0 (n + 1)).attach,
        ((generatorABC q r k.1).1 x * (generatorABC q r (n + 1 - k.1)).1 x +
          (generatorABC q r k.1).2.1 x * (generatorABC q r (n + 1 - k.1)).2.2 x)),
      (fun x => (Complex.I / 2) * (deriv (generatorABC q r n).2.1 x + 2 * q x * (generatorABC q r n).1 x)),
      (fun x => -(Complex.I / 2) * (deriv (generatorABC q r n).2.2 x - 2 * r x * (generatorABC q r n).1 x)))
termination_by n => n
decreasing_by
  all_goals first
    | (have := k.2; simp only [Finset.mem_Ioo] at this; omega)
    | omega

/-- `P_j(u) = −2^{2j} B_{2j+1}(u, ū)` -/
def hiGenerator (j : ℕ) (u : ℝ → ℂ) : ℝ → ℂ :=
  fun x => -((2 : ℂ) ^ (2 * j)) * (generatorABC u (fun y => conj (u y)) (2 * j + 1)).2.1 x

/-- `S_n(x) = [[A_n, B_n], [C_n, −A_n]]` -/
def generatorMatrix (q r : ℝ → ℂ) (n : ℕ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(generatorABC q r n).1 x, (generatorABC q r n).2.1 x; (generatorABC q r n).2.2 x, -(generatorABC q r n).1 x]

/-- the temporal matrix `V_j(ζ) = −i 2^{2j−1} Σ_{n=0}^{2j} S_n (iζ/2)^{2j−n}` -/
def temporalMatrix (q r : ℝ → ℂ) (j : ℕ) (ζ : ℂ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I * (2 : ℂ) ^ (2 * j) / 2) •
    ∑ n ∈ Finset.range (2 * j + 1), (Complex.I * ζ / 2) ^ (2 * j - n) • generatorMatrix q r n x

end NlsGge.InfiniteVolume.Hierarchy
