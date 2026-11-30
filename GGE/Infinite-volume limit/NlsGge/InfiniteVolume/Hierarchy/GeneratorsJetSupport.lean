import NlsGge.InfiniteVolume.Hierarchy.GeneratorsJetPoly
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# IN-HIERARCHY-GENERATOR clause (2), part 2: monomial invariants of the jet polynomials (hard-chain, round 46)

Weight `wt m = Σ (k+1) m(k,b)` (= derivative count + field degree).  By induction on the recurrence:
`A_n`: every monomial has weight `n`, even degree, degree `≥ 2` for `n ≥ 1`; `B_n, C_n`: weight `n`, odd degree;
and for `n ≥ 1`, `B_n − i(i/2)^{n−1}X(n−1,q)` and `C_n − i(−i/2)^{n−1}X(n−1,r)` have only monomials of weight `n`, odd degree `≥ 3`
(`proof:IN-HIERARCHY-GENERATOR`, weight/charge paragraph).
-/

set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

abbrev JetPoly := MvPolynomial (ℕ × Bool) ℂ
abbrev JetMon := (ℕ × Bool) →₀ ℕ

/-- weight `Σ (k+1) m(k,b)` -/
def wt : JetMon →+ ℕ := Finsupp.weight (fun v : ℕ × Bool => v.1 + 1)

/-- every monomial of `P` satisfies `p` -/
def AllMon (P : JetPoly) (p : JetMon → Prop) : Prop := ∀ m ∈ P.support, p m

theorem allMon_zero (p : JetMon → Prop) : AllMon 0 p := fun m hm => by simp at hm

theorem allMon_add {P Q : JetPoly} {p : JetMon → Prop} (hP : AllMon P p) (hQ : AllMon Q p) : AllMon (P + Q) p :=
  fun m hm => by
    classical
    rcases Finset.mem_union.1 (support_add hm) with h | h
    · exact hP m h
    · exact hQ m h

theorem allMon_sub {P Q : JetPoly} {p : JetMon → Prop} (hP : AllMon P p) (hQ : AllMon Q p) : AllMon (P - Q) p :=
  fun m hm => by
    rw [mem_support_iff, coeff_sub] at hm
    by_cases h : P.coeff m = 0
    · exact hQ m (mem_support_iff.2 fun h' => hm (by rw [h, h', sub_zero]))
    · exact hP m (mem_support_iff.2 h)

theorem allMon_C_mul {P : JetPoly} {p : JetMon → Prop} (c : ℂ) (hP : AllMon P p) : AllMon (C c * P) p :=
  fun m hm => by
    rw [mem_support_iff, coeff_C_mul] at hm
    exact hP m (mem_support_iff.2 fun h => hm (by rw [h, mul_zero]))

theorem allMon_two_mul {P : JetPoly} {p : JetMon → Prop} (hP : AllMon P p) : AllMon (2 * P) p := by
  rw [two_mul]; exact allMon_add hP hP

theorem allMon_mul {P Q : JetPoly} {p p' p'' : JetMon → Prop} (hP : AllMon P p) (hQ : AllMon Q p')
    (h : ∀ m1 m2, p m1 → p' m2 → p'' (m1 + m2)) : AllMon (P * Q) p'' := fun m hm => by
  classical
  obtain ⟨m1, h1, m2, h2, rfl⟩ := Finset.mem_add.1 (support_mul P Q hm)
  exact h m1 m2 (hP m1 h1) (hQ m2 h2)

theorem allMon_sum {ι : Type*} (s : Finset ι) (f : ι → JetPoly) {p : JetMon → Prop}
    (h : ∀ i ∈ s, AllMon (f i) p) : AllMon (∑ i ∈ s, f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using allMon_zero p
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact allMon_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem allMon_X (v : ℕ × Bool) {p : JetMon → Prop} (h : p (Finsupp.single v 1)) : AllMon (X v) p :=
  fun m hm => by rw [support_X, Finset.mem_singleton] at hm; rw [hm]; exact h

theorem allMon_monomial (s : JetMon) (c : ℂ) {p : JetMon → Prop} (h : p s) : AllMon (monomial s c) p :=
  fun m hm => by rw [Finset.mem_singleton.1 (support_monomial_subset hm)]; exact h

theorem allMon_mono {P : JetPoly} {p p' : JetMon → Prop} (hP : AllMon P p) (h : ∀ m, p m → p' m) : AllMon P p' :=
  fun m hm => h m (hP m hm)

/-- the formal derivative shifts one variable of each monomial -/
theorem allMon_jetDer (P : JetPoly) {p' : JetMon → Prop}
    (h : ∀ m ∈ P.support, ∀ v ∈ m.support, p' (m - Finsupp.single v 1 + Finsupp.single (v.1 + 1, v.2) 1)) :
    AllMon (jetDer P) p' := by
  classical
  conv => arg 1; rw [P.as_sum]
  rw [map_sum]
  refine allMon_sum _ _ fun m hm => ?_
  unfold jetDer
  rw [mkDerivation_monomial, Finsupp.sum]
  intro m' hm'
  rw [mem_support_iff, coeff_smul] at hm'
  have hm'' : m' ∈ (∑ i ∈ m.support, monomial (m - Finsupp.single i 1) ((m i : ℕ) : ℂ) •
      X (i.1 + 1, i.2) : JetPoly).support :=
    mem_support_iff.2 fun h0 => hm' (by rw [h0, smul_zero])
  refine allMon_sum _ _ (fun i hi => ?_) m' hm''
  rw [smul_eq_mul, X, monomial_mul, mul_one]
  exact allMon_monomial _ _ (h m hm i hi)

theorem degree_shift (m : JetMon) (v : ℕ × Bool) (hv : v ∈ m.support) (w : ℕ × Bool) :
    (m - Finsupp.single v 1 + Finsupp.single w 1).degree = m.degree := by
  have hle : Finsupp.single v 1 ≤ m := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]

theorem wt_single (v : ℕ × Bool) : wt (Finsupp.single v 1) = v.1 + 1 := by
  unfold wt; rw [Finsupp.weight_single, one_smul]

theorem wt_shift (m : JetMon) (v : ℕ × Bool) (hv : v ∈ m.support) :
    wt (m - Finsupp.single v 1 + Finsupp.single (v.1 + 1, v.2) 1) = wt m + 1 := by
  have hle : Finsupp.single v 1 ≤ m := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [map_add, map_add, wt_single, wt_single]
  ring

/-- predicates -/
def PA (n : ℕ) (m : JetMon) : Prop := wt m = n ∧ Even m.degree ∧ (1 ≤ n → 2 ≤ m.degree)
def PB (n : ℕ) (m : JetMon) : Prop := wt m = n ∧ Odd m.degree
def PR (n : ℕ) (m : JetMon) : Prop := wt m = n ∧ Odd m.degree ∧ 3 ≤ m.degree

/-- linear parts -/
def bLin (n : ℕ) : JetPoly := C (Complex.I * (Complex.I / 2) ^ (n - 1)) * X (n - 1, false)
def cLin (n : ℕ) : JetPoly := C (Complex.I * (-(Complex.I / 2)) ^ (n - 1)) * X (n - 1, true)

theorem pABC_zero : pABC 0 = (1, 0, 0) := by rw [pABC]

theorem pABC_succ (n : ℕ) : pABC (n + 1) =
    (C (-(1 / 2 : ℂ)) * ∑ k ∈ (Finset.Ioo 0 (n + 1)).attach,
        ((pABC k.1).1 * (pABC (n + 1 - k.1)).1 + (pABC k.1).2.1 * (pABC (n + 1 - k.1)).2.2),
      C (Complex.I / 2) * (jetDer (pABC n).2.1 + 2 * X (0, false) * (pABC n).1),
      C (-(Complex.I / 2)) * (jetDer (pABC n).2.2 - 2 * X (0, true) * (pABC n).1)) := by
  rw [pABC]

theorem two_eq_C : (2 : JetPoly) = C 2 := (map_ofNat C 2).symm

theorem pB_one : (pABC 1).2.1 = bLin 1 := by
  rw [pABC_succ, pABC_zero]
  simp only [map_zero, zero_add, mul_one, bLin, Nat.sub_self, pow_zero]
  rw [two_eq_C, ← mul_assoc, ← map_mul]
  congr 2; ring

theorem pC_one : (pABC 1).2.2 = cLin 1 := by
  rw [pABC_succ, pABC_zero]
  simp only [map_zero, zero_sub, mul_one, cLin, Nat.sub_self, pow_zero]
  rw [two_eq_C, mul_neg, ← mul_assoc, ← map_mul, ← neg_mul, ← map_neg]
  congr 2; ring

theorem jetDer_C (c : ℂ) : jetDer (C c : JetPoly) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]; exact jetDer.map_algebraMap _

theorem jetDer_bLin (n : ℕ) (hn : 1 ≤ n) : C (Complex.I / 2) * jetDer (bLin n) = bLin (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold bLin
  simp only [Nat.add_sub_cancel]
  rw [Derivation.leibniz, jetDer_X, smul_eq_mul, jetDer_C, smul_zero, add_zero, ← mul_assoc, ← map_mul]
  congr 2; ring

theorem jetDer_cLin (n : ℕ) (hn : 1 ≤ n) : C (-(Complex.I / 2)) * jetDer (cLin n) = cLin (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold cLin
  simp only [Nat.add_sub_cancel]
  rw [Derivation.leibniz, jetDer_X, smul_eq_mul, jetDer_C, smul_zero, add_zero, ← mul_assoc, ← map_mul]
  congr 2; ring

end NlsGge.InfiniteVolume.Hierarchy
