import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalMatrix

/-!
# IN-HIERARCHY-GENERATOR clause (1), step V5: the real reduction

The conjugation-exchange `τ` (coefficients conjugated, `q^{(k)} ↔ r^{(k)}`) fixes `A_n` and maps
`B_n ↦ −C_n`, `C_n ↦ −B_n` (source: "induction gives `A_n` real and `C_n = −\overline{B_n}` when

`C_n = −\overline{B_n}`.
-/

set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy

def swapB : ℕ × Bool → ℕ × Bool := fun v => (v.1, !v.2)

/-- conjugate coefficients and exchange `q ↔ r` -/
def τc : JetPoly →+* JetPoly :=
  (rename swapB).toRingHom.comp (MvPolynomial.map (starRingEnd ℂ))

theorem τc_X (v : ℕ × Bool) : τc (X v) = X (v.1, !v.2) := by
  simp [τc, swapB]

theorem τc_C (c : ℂ) : τc (C c) = C (conj c) := by
  simp [τc]

theorem τc_jetDer (P : JetPoly) : τc (jetDer P) = jetDer (τc P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [jetDer_C, map_zero, τc_C, jetDer_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, jetDer_X, τc_X,
      τc_X, hP, map_mul, τc_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, jetDer_X]

theorem eval_τc (val : ℕ × Bool → ℂ) (h : ∀ v : ℕ × Bool, val (v.1, !v.2) = conj (val v))
    (P : JetPoly) : eval val (τc P) = conj (eval val P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [τc_C, eval_C, eval_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P v hP => rw [map_mul, map_mul, τc_X, map_mul, hP, eval_X, eval_X, h, map_mul]

theorem conj_half : conj (Complex.I / 2) = -(Complex.I / 2) := by
  rw [map_div₀, Complex.conj_I, map_ofNat]; ring

theorem τc_two : τc (2 : JetPoly) = 2 := map_ofNat _ 2

theorem τc_pABC (n : ℕ) : τc (pABC n).1 = (pABC n).1 ∧ τc (pABC n).2.1 = -(pABC n).2.2 ∧
    τc (pABC n).2.2 = -(pABC n).2.1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [pABC_zero]; simp
    obtain ⟨hA, hB, hC⟩ := ih n (by omega)
    rw [pABC_succ]
    refine ⟨?_, ?_, ?_⟩
    · show τc (C (-(1 / 2 : ℂ)) * _) = C (-(1 / 2 : ℂ)) * _
      rw [map_mul, τc_C, map_sum]
      have hc : conj (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
        rw [map_neg, map_div₀, map_one, map_ofNat]
      rw [hc]
      congr 1
      rw [Finset.sum_attach (Finset.Ioo 0 (n + 1)) (fun k => τc ((pABC k).1 * (pABC (n + 1 - k)).1 +
          (pABC k).2.1 * (pABC (n + 1 - k)).2.2)),
        Finset.sum_attach (Finset.Ioo 0 (n + 1)) (fun k => (pABC k).1 * (pABC (n + 1 - k)).1 +
          (pABC k).2.1 * (pABC (n + 1 - k)).2.2),
        sum_Ioo_zero_eq_range, sum_Ioo_zero_eq_range]
      have e1 : ∀ i ∈ Finset.range n, τc ((pABC (i + 1)).1 * (pABC (n + 1 - (i + 1))).1 +
          (pABC (i + 1)).2.1 * (pABC (n + 1 - (i + 1))).2.2) =
          (pABC (i + 1)).1 * (pABC (n + 1 - (i + 1))).1 +
            (pABC (i + 1)).2.2 * (pABC (n + 1 - (i + 1))).2.1 := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        obtain ⟨a1, b1, c1⟩ := ih (i + 1) (by omega)
        obtain ⟨a2, b2, c2⟩ := ih (n + 1 - (i + 1)) (by omega)
        rw [map_add, map_mul, map_mul, a1, a2, b1, c2]; ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [show n - 1 - i + 1 = n + 1 - (i + 1) by omega,
        show n + 1 - (n + 1 - (i + 1)) = i + 1 by omega, mul_comm]
    · show τc (C (Complex.I / 2) * _) = -(C (-(Complex.I / 2)) * _)
      rw [map_mul, map_add, map_mul, map_mul, τc_C, τc_jetDer, τc_X, τc_two, hA, hB, conj_half,
        map_neg]
      simp only [map_neg, Bool.not_false, Bool.not_true]
      ring
    · show τc (C (-(Complex.I / 2)) * _) = -(C (Complex.I / 2) * _)
      rw [map_mul, map_sub, map_mul, map_mul, τc_C, τc_jetDer, τc_X, τc_two, hA, hC, map_neg,
        conj_half, neg_neg, map_neg]
      simp only [map_neg, Bool.not_false, Bool.not_true]
      ring

/-- on the real reduction `r = \bar q`: `C_n = −\overline{B_n}` -/
theorem eval_pC_eq_neg_conj (val : ℕ × Bool → ℂ) (h : ∀ v : ℕ × Bool, val (v.1, !v.2) = conj (val v))
    (n : ℕ) : eval val (pABC n).2.2 = -conj (eval val (pABC n).2.1) := by
  rw [← eval_τc val h, (τc_pABC n).2.1, map_neg, neg_neg]

end NlsGge.InfiniteVolume.Hierarchy
