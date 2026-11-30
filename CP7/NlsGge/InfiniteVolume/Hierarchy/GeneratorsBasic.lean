import NlsGge.InfiniteVolume.Hierarchy.Generators
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# IN-HIERARCHY-GENERATOR proof pieces (hard-chain, round 44): the lowest generators

From the literal recurrence (`Generators.lean`): `B_1 = iq`, `C_1 = ir`, `A_1 = 0`, `B_2 = −q'/2`, `A_2 = qr/2`,
`B_3 = (i/2)(−q''/2 + q²r)`; hence `P_0(u) = −iu` and `P_1(u) = iu_xx − 2i|u|²u` (the proposition's fourth clause;
source: "Directly, `B_1 = iq` and `B_3 = −iq_xx/4 + iq²r/2`").
-/

set_option autoImplicit false
open scoped ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy

theorem generatorABC_zero (q r : ℝ → ℂ) :
    generatorABC q r 0 = (fun _ => 1, fun _ => 0, fun _ => 0) := by
  rw [generatorABC]

theorem generatorABC_one (q r : ℝ → ℂ) :
    generatorABC q r 1 = (fun _ => 0, fun x => Complex.I * q x, fun x => Complex.I * r x) := by
  rw [generatorABC, generatorABC_zero]
  simp only [Prod.mk.injEq]
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · rw [Finset.sum_eq_zero (fun k _ => by have h := k.2; simp only [Finset.mem_Ioo] at h; omega)]
    simp
  · simp only [deriv_const', zero_add, mul_one]; ring
  · simp only [deriv_const', zero_sub, mul_one]; ring

theorem generatorABC_two (q r : ℝ → ℂ) (hq : Differentiable ℝ q) :
    (generatorABC q r 2).1 = (fun x => q x * r x / 2) ∧
      (generatorABC q r 2).2.1 = (fun x => -(deriv q x) / 2) := by
  rw [generatorABC]
  simp only [generatorABC_one]
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · have hset : (Finset.Ioo 0 (1 + 1)) = {1} := by decide
    rw [Finset.sum_attach (Finset.Ioo 0 (1 + 1)) (fun k => (generatorABC q r k).1 x *
      (generatorABC q r (1 + 1 - k)).1 x + (generatorABC q r k).2.1 x * (generatorABC q r (1 + 1 - k)).2.2 x),
      hset, Finset.sum_singleton]
    simp only [show 1 + 1 - 1 = 1 from rfl, generatorABC_one]
    ring_nf
    rw [Complex.I_sq]; ring
  · have hd : deriv (fun x => Complex.I * q x) x = Complex.I * deriv q x :=
      deriv_const_mul _ (hq x)
    simp only [hd, mul_zero, add_zero]
    ring_nf
    rw [Complex.I_sq]; ring

theorem generatorABC_three_B (q r : ℝ → ℂ) (hq : ContDiff ℝ 2 q) (x : ℝ) :
    (generatorABC q r 3).2.1 x = (Complex.I / 2) * (-(iteratedDeriv 2 q x) / 2 + q x ^ 2 * r x) := by
  have hq1 : Differentiable ℝ q := hq.differentiable (by norm_num)
  have h2 := generatorABC_two q r hq1
  rw [generatorABC]
  simp only [h2.1, h2.2]
  have hd : deriv (fun x => -deriv q x / 2) x = -(iteratedDeriv 2 q x) / 2 := by
    have hdq : Differentiable ℝ (deriv q) :=
      ((contDiff_succ_iff_deriv (n := 1)).1 hq).2.2.differentiable (by norm_num)
    have h3 : HasDerivAt (fun x => -deriv q x / 2) (-deriv (deriv q) x / 2) x :=
      HasDerivAt.div_const (HasDerivAt.neg (hdq x).hasDerivAt) 2
    rw [h3.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hd]
  ring

/-- `P_0(u) = −iu` -/
theorem hiGenerator_zero (u : ℝ → ℂ) (x : ℝ) : hiGenerator 0 u x = -Complex.I * u x := by
  unfold hiGenerator
  rw [generatorABC_one]
  simp

/-- `P_1(u) = iu_xx − 2i|u|²u` -/
theorem hiGenerator_one (u : ℝ → ℂ) (hu : ContDiff ℝ 2 u) (x : ℝ) :
    hiGenerator 1 u x = Complex.I * iteratedDeriv 2 u x - 2 * Complex.I * (‖u x‖ ^ 2 : ℝ) * u x := by
  unfold hiGenerator
  rw [generatorABC_three_B u _ hu x]
  have hn : ((‖u x‖ ^ 2 : ℝ) : ℂ) = u x * conj (u x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hn]
  norm_num
  ring

end NlsGge.InfiniteVolume.Hierarchy
