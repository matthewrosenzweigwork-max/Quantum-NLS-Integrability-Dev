import NlsGge.InfiniteVolume.Hierarchy.GeneratorsDiagonal
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# IN-HIERARCHY-GENERATOR clause (3): zero curvature (hard-chain, round 45)

`proof:IN-HIERARCHY-GENERATOR`, last paragraph: for `T = Σ_{n ≤ N} S_n z^{N−n}` (`N = 2j`),
`T_x − [U_A, T] = −i[σ₃, S_{N+1}]` (coefficient recurrences `B_n' = −2iB_{n+1} − 2qA_n`, `C_n' = 2iC_{n+1} + 2rA_n`,
diagonal equation `A_n' = qC_n − rB_n`, and telescoping with `S_0 = σ₃`), so `V_j = −i2^{2j−1}T` satisfies
`U_t − (V_j)_x + [U, V_j] = 0` with `q_t = −2^{2j}B_{2j+1}`, `r_t = 2^{2j}C_{2j+1}`, at `z = iζ/2`.
-/

set_option autoImplicit false
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

/-- telescoping with a vanishing seed -/
theorem tele_seed (w : ℂ) (f : ℕ → ℂ) (f0 : f 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), w ^ (N - n) * f (n + 1) - w * ∑ n ∈ Finset.range (N + 1), w ^ (N - n) * f n =
      f (N + 1) := by
  rw [Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ' (fun n => w * (w ^ (N - n) * f n)), f0,
    mul_zero, mul_zero, add_zero, Nat.sub_self, pow_zero, one_mul]
  have : ∑ n ∈ Finset.range N, w * (w ^ (N - (n + 1)) * f (n + 1)) =
      ∑ n ∈ Finset.range N, w ^ (N - n) * f (n + 1) :=
    Finset.sum_congr rfl fun n hn => by
      have := Finset.mem_range.1 hn
      rw [← mul_assoc, ← pow_succ', show N - (n + 1) + 1 = N - n by omega]
  rw [this]
  ring

variable (q r : ℝ → ℂ)

/-- the weighted coefficient sums of `T(y) = Σ_{n ≤ N} w^{N−n} S_n(y)` -/
noncomputable def tsumA (N : ℕ) (w : ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), w ^ (N - n) * (generatorABC q r n).1 y
noncomputable def tsumB (N : ℕ) (w : ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), w ^ (N - n) * (generatorABC q r n).2.1 y
noncomputable def tsumC (N : ℕ) (w : ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), w ^ (N - n) * (generatorABC q r n).2.2 y

theorem temporalMatrix_eq (j : ℕ) (ζ : ℂ) (y : ℝ) :
    temporalMatrix q r j ζ y =
      !![(-Complex.I * (2 : ℂ) ^ (2 * j) / 2) * tsumA q r (2 * j) (Complex.I * ζ / 2) y,
          (-Complex.I * (2 : ℂ) ^ (2 * j) / 2) * tsumB q r (2 * j) (Complex.I * ζ / 2) y;
         (-Complex.I * (2 : ℂ) ^ (2 * j) / 2) * tsumC q r (2 * j) (Complex.I * ζ / 2) y,
          -((-Complex.I * (2 : ℂ) ^ (2 * j) / 2) * tsumA q r (2 * j) (Complex.I * ζ / 2) y)] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [temporalMatrix, generatorMatrix, tsumA, tsumB, tsumC, Matrix.sum_apply, Finset.mul_sum, Finset.sum_neg_distrib]

theorem hasDerivAt_tsum (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (N : ℕ) (w : ℂ) (x : ℝ) :
    HasDerivAt (tsumA q r N w) (∑ n ∈ Finset.range (N + 1), w ^ (N - n) * deriv (generatorABC q r n).1 x) x ∧
    HasDerivAt (tsumB q r N w) (∑ n ∈ Finset.range (N + 1), w ^ (N - n) * deriv (generatorABC q r n).2.1 x) x ∧
    HasDerivAt (tsumC q r N w) (∑ n ∈ Finset.range (N + 1), w ^ (N - n) * deriv (generatorABC q r n).2.2 x) x := by
  have hsm := contDiff_generatorABC q r hq hr
  refine ⟨HasDerivAt.fun_sum fun n _ => ?_, HasDerivAt.fun_sum fun n _ => ?_, HasDerivAt.fun_sum fun n _ => ?_⟩
  · exact (((hsm n).1.differentiable (by simp)) x).hasDerivAt.const_mul _
  · exact (((hsm n).2.1.differentiable (by simp)) x).hasDerivAt.const_mul _
  · exact (((hsm n).2.2.differentiable (by simp)) x).hasDerivAt.const_mul _

/-- **IN-HIERARCHY-GENERATOR clause (3)**: the zero-curvature identity. -/
theorem zero_curvature (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (j : ℕ) (ζ : ℂ) (x : ℝ) :
    let z : ℂ := Complex.I * ζ / 2
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I * z, q x; r x, Complex.I * z]
    let Ut : Matrix (Fin 2) (Fin 2) ℂ :=
      !![0, -((2 : ℂ) ^ (2 * j)) * (generatorABC q r (2 * j + 1)).2.1 x;
         (2 : ℂ) ^ (2 * j) * (generatorABC q r (2 * j + 1)).2.2 x, 0]
    let Vx : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i k => deriv (fun y => temporalMatrix q r j ζ y i k) x
    Ut - Vx + (U * temporalMatrix q r j ζ x - temporalMatrix q r j ζ x * U) = 0 := by
  intro z U Ut Vx
  set N := 2 * j with hN
  set κ : ℂ := -Complex.I * (2 : ℂ) ^ (2 * j) / 2 with hκ
  obtain ⟨hA, hB, hC⟩ := hasDerivAt_tsum q r hq hr N z x
  have hVfun : ∀ i k, (fun y => temporalMatrix q r j ζ y i k) =
      fun y => (!![κ * tsumA q r N z y, κ * tsumB q r N z y; κ * tsumC q r N z y, -(κ * tsumA q r N z y)] :
        Matrix (Fin 2) (Fin 2) ℂ) i k := fun i k => funext fun y => by rw [temporalMatrix_eq]
  -- the three coefficient derivative sums
  have dA : ∑ n ∈ Finset.range (N + 1), z ^ (N - n) * deriv (generatorABC q r n).1 x =
      q x * tsumC q r N z x - r x * tsumB q r N z x := by
    simp only [tsumB, tsumC, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by rw [deriv_generatorA q r hq hr]; ring
  have dB : ∑ n ∈ Finset.range (N + 1), z ^ (N - n) * deriv (generatorABC q r n).2.1 x =
      -2 * Complex.I * ∑ n ∈ Finset.range (N + 1), z ^ (N - n) * (generatorABC q r (n + 1)).2.1 x -
        2 * q x * tsumA q r N z x := by
    simp only [tsumA, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by rw [deriv_generatorB]; ring
  have dC : ∑ n ∈ Finset.range (N + 1), z ^ (N - n) * deriv (generatorABC q r n).2.2 x =
      2 * Complex.I * ∑ n ∈ Finset.range (N + 1), z ^ (N - n) * (generatorABC q r (n + 1)).2.2 x +
        2 * r x * tsumA q r N z x := by
    simp only [tsumA, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by rw [deriv_generatorC]; ring
  have tB := tele_seed z (fun n => (generatorABC q r n).2.1 x) (by simp [generatorABC_zero]) N
  have tC := tele_seed z (fun n => (generatorABC q r n).2.2 x) (by simp [generatorABC_zero]) N
  have hκ2 : 2 * Complex.I * κ = (2 : ℂ) ^ (2 * j) := by
    rw [hκ]; ring_nf; rw [Complex.I_sq]; ring
  have dV00 : deriv (fun y => temporalMatrix q r j ζ y 0 0) x = κ * (q x * tsumC q r N z x - r x * tsumB q r N z x) := by
    rw [hVfun]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [(hA.const_mul κ).deriv, dA]
  have dV01 : deriv (fun y => temporalMatrix q r j ζ y 0 1) x = κ *
      (-2 * Complex.I * ∑ n ∈ Finset.range (N + 1), z ^ (N - n) * (generatorABC q r (n + 1)).2.1 x -
        2 * q x * tsumA q r N z x) := by
    rw [hVfun]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    rw [(hB.const_mul κ).deriv, dB]
  have dV10 : deriv (fun y => temporalMatrix q r j ζ y 1 0) x = κ *
      (2 * Complex.I * ∑ n ∈ Finset.range (N + 1), z ^ (N - n) * (generatorABC q r (n + 1)).2.2 x +
        2 * r x * tsumA q r N z x) := by
    rw [hVfun]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    rw [(hC.const_mul κ).deriv, dC]
  have dV11 : deriv (fun y => temporalMatrix q r j ζ y 1 1) x = -(κ * (q x * tsumC q r N z x - r x * tsumB q r N z x)) := by
    rw [hVfun]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    have h11 : HasDerivAt (fun y => -(κ * tsumA q r N z y))
        (-(κ * ∑ n ∈ Finset.range (N + 1), z ^ (N - n) * deriv (generatorABC q r n).1 x)) x :=
      (hA.const_mul κ).neg
    rw [h11.deriv, dA]
  rw [temporalMatrix_eq]
  ext i k
  fin_cases i <;> fin_cases k
  · simp only [Ut, Vx, U, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.zero_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [dV00]; ring
  · simp only [Ut, Vx, U, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.zero_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [dV01]
    have : (generatorABC q r (N + 1)).2.1 x = ∑ n ∈ Finset.range (N + 1), z ^ (N - n) * (generatorABC q r (n + 1)).2.1 x -
        z * tsumB q r N z x := tB.symm
    rw [this]
    linear_combination (-2 * Complex.I * κ + (2 : ℂ) ^ (2 * j)) *
      (∑ n ∈ Finset.range (N + 1), z ^ (N - n) * (generatorABC q r (n + 1)).2.1 x - z * tsumB q r N z x) - 0 * hκ2 +
      (∑ n ∈ Finset.range (N + 1), z ^ (N - n) * (generatorABC q r (n + 1)).2.1 x - z * tsumB q r N z x) * hκ2
  · simp only [Ut, Vx, U, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.zero_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [dV10]
    have : (generatorABC q r (N + 1)).2.2 x = ∑ n ∈ Finset.range (N + 1), z ^ (N - n) * (generatorABC q r (n + 1)).2.2 x -
        z * tsumC q r N z x := tC.symm
    rw [this]
    linear_combination (-(∑ n ∈ Finset.range (N + 1), z ^ (N - n) * (generatorABC q r (n + 1)).2.2 x -
      z * tsumC q r N z x)) * hκ2
  · simp only [Ut, Vx, U, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.zero_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [dV11]; ring

end NlsGge.InfiniteVolume.Hierarchy
