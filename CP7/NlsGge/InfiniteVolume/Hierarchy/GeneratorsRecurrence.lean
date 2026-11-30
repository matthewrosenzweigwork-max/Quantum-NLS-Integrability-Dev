import NlsGge.InfiniteVolume.Hierarchy.GeneratorsBasic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# IN-HIERARCHY-GENERATOR proof pieces (hard-chain, round 45): recurrence API and smoothness

* `generatorA_succ`, `generatorB_succ`, `generatorC_succ`: the defining recurrences as equations
  (the `A`-recurrence written over `range`).
* `contDiff_generatorABC`: for smooth `q, r`, every `A_n, B_n, C_n` is smooth.
* `deriv_generatorB`, `deriv_generatorC`: `B_n' = −2i B_{n+1} − 2qA_n`, `C_n' = 2i C_{n+1} + 2rA_n`.
* `diag_cauchy_zero`: `Σ_{k=0}^{n}(A_kA_{n−k} + B_kC_{n−k}) = 0` for `n ≥ 1` (the series identity `A² + BC = 1`, i.e. `S² = I`).
-/

set_option autoImplicit false
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

variable (q r : ℝ → ℂ)

theorem generatorA_succ (n : ℕ) (x : ℝ) :
    (generatorABC q r (n + 1)).1 x = -(1 / 2 : ℂ) * ∑ k ∈ Finset.range n,
      ((generatorABC q r (k + 1)).1 x * (generatorABC q r (n - k)).1 x +
        (generatorABC q r (k + 1)).2.1 x * (generatorABC q r (n - k)).2.2 x) := by
  rw [generatorABC]
  simp only
  congr 1
  rw [Finset.sum_attach (Finset.Ioo 0 (n + 1)) (fun k => (generatorABC q r k).1 x *
      (generatorABC q r (n + 1 - k)).1 x + (generatorABC q r k).2.1 x * (generatorABC q r (n + 1 - k)).2.2 x)]
  refine Finset.sum_nbij' (fun x => x - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_Ioo, Finset.mem_range] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_Ioo, Finset.mem_range] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_Ioo] at ha; omega
  · intro a ha; omega
  · intro a ha
    simp only [Finset.mem_Ioo] at ha
    rw [show a - 1 + 1 = a by omega, show n - (a - 1) = n + 1 - a by omega]

theorem generatorB_succ (n : ℕ) (x : ℝ) :
    (generatorABC q r (n + 1)).2.1 x =
      (Complex.I / 2) * (deriv (generatorABC q r n).2.1 x + 2 * q x * (generatorABC q r n).1 x) := by
  rw [generatorABC]

theorem generatorC_succ (n : ℕ) (x : ℝ) :
    (generatorABC q r (n + 1)).2.2 x =
      -(Complex.I / 2) * (deriv (generatorABC q r n).2.2 x - 2 * r x * (generatorABC q r n).1 x) := by
  rw [generatorABC]

theorem deriv_generatorB (n : ℕ) (x : ℝ) :
    deriv (generatorABC q r n).2.1 x =
      -2 * Complex.I * (generatorABC q r (n + 1)).2.1 x - 2 * q x * (generatorABC q r n).1 x := by
  rw [generatorB_succ]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem deriv_generatorC (n : ℕ) (x : ℝ) :
    deriv (generatorABC q r n).2.2 x =
      2 * Complex.I * (generatorABC q r (n + 1)).2.2 x + 2 * r x * (generatorABC q r n).1 x := by
  rw [generatorC_succ]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem contDiff_generatorABC (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (n : ℕ) :
    ContDiff ℝ ∞ (generatorABC q r n).1 ∧ ContDiff ℝ ∞ (generatorABC q r n).2.1 ∧
      ContDiff ℝ ∞ (generatorABC q r n).2.2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [generatorABC_zero]; exact ⟨contDiff_const, contDiff_const, contDiff_const⟩
    · have hm := ih m (Nat.lt_succ_self m)
      have hd : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (deriv f) := fun f hf =>
        hf.iterate_deriv 1
      refine ⟨?_, ?_, ?_⟩
      · have : (generatorABC q r (m + 1)).1 = fun x => -(1 / 2 : ℂ) * ∑ k ∈ Finset.range m,
            ((generatorABC q r (k + 1)).1 x * (generatorABC q r (m - k)).1 x +
              (generatorABC q r (k + 1)).2.1 x * (generatorABC q r (m - k)).2.2 x) :=
          funext (generatorA_succ q r m)
        rw [this]
        refine ContDiff.mul contDiff_const (ContDiff.sum fun k hk => ?_)
        have hk' := Finset.mem_range.1 hk
        have h1 := ih (k + 1) (by omega)
        have h2 := ih (m - k) (by omega)
        exact (h1.1.mul h2.1).add (h1.2.1.mul h2.2.2)
      · have : (generatorABC q r (m + 1)).2.1 = fun x => (Complex.I / 2) *
            (deriv (generatorABC q r m).2.1 x + 2 * q x * (generatorABC q r m).1 x) :=
          funext (generatorB_succ q r m)
        rw [this]
        exact ContDiff.mul contDiff_const ((hd _ hm.2.1).add ((ContDiff.mul contDiff_const hq).mul hm.1))
      · have : (generatorABC q r (m + 1)).2.2 = fun x => -(Complex.I / 2) *
            (deriv (generatorABC q r m).2.2 x - 2 * r x * (generatorABC q r m).1 x) :=
          funext (generatorC_succ q r m)
        rw [this]
        exact ContDiff.mul contDiff_const ((hd _ hm.2.2).sub ((ContDiff.mul contDiff_const hr).mul hm.1))

/-- `A² + BC = 1` coefficientwise: `Σ_{k=0}^{n}(A_kA_{n−k} + B_kC_{n−k}) = 0` for `n ≥ 1` -/
theorem diag_cauchy_zero (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((generatorABC q r k).1 x * (generatorABC q r (n - k)).1 x +
      (generatorABC q r k).2.1 x * (generatorABC q r (n - k)).2.2 x) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hA := generatorA_succ q r m x
  simp only [Nat.sub_self, Nat.sub_zero, generatorABC_zero]
  have hsum : ∑ k ∈ Finset.range m, ((generatorABC q r (k + 1)).1 x * (generatorABC q r (m + 1 - (k + 1))).1 x +
      (generatorABC q r (k + 1)).2.1 x * (generatorABC q r (m + 1 - (k + 1))).2.2 x) =
      ∑ k ∈ Finset.range m, ((generatorABC q r (k + 1)).1 x * (generatorABC q r (m - k)).1 x +
        (generatorABC q r (k + 1)).2.1 x * (generatorABC q r (m - k)).2.2 x) :=
    Finset.sum_congr rfl fun k _ => by rw [show m + 1 - (k + 1) = m - k by omega]
  rw [hsum]
  have : ∑ k ∈ Finset.range m, ((generatorABC q r (k + 1)).1 x * (generatorABC q r (m - k)).1 x +
        (generatorABC q r (k + 1)).2.1 x * (generatorABC q r (m - k)).2.2 x) =
      -2 * (generatorABC q r (m + 1)).1 x := by rw [hA]; ring
  rw [this]
  ring

end NlsGge.InfiniteVolume.Hierarchy
