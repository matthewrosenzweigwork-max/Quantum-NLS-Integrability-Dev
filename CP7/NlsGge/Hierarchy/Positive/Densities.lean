import Mathlib
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Hierarchy.Positive.GradeChange
import NlsGge.Hierarchy.Positive.FormalResolvent
import NlsGge.Hierarchy.Positive.JacobiIdentity
import NlsGge.InfiniteVolume.Fields.Smooth

set_option autoImplicit false

/-!
# IN-POSITIVE-DENSITIES: positive densities and the Riccati component



(review_terra.md, second resubmission).

Proof route (source): induction in the defining recursion shows that every `F_{j,m}` is a finite
complex polynomial in the jets `u, ū, …, u^{(j)}, ū^{(j)}` (`fPoly`); its squared modulus is a real
nonnegative polynomial in the real coordinates.  The charge identity follows from IN-GRADE-CHANGE
and IN-JACOBI, the first-component identity from IN-FORMAL-RESOLVENT.  Local fields are reduced to
whole-line smooth fields by a bump-function localization (all objects are germ-local), and
Borel measurability follows from continuity of finite jet evaluation in the local smooth topology.
-/

namespace NlsGge.Hierarchy.Positive

open scoped ComplexConjugate ContDiff Topology
open MvPolynomial

noncomputable section

/-! ### Complex jet polynomials -/

/-- Complex polynomials in the jet symbols `(false, n) = u^{(n)}`, `(true, n) = ū^{(n)}`. -/
abbrev CJet : Type := MvPolynomial (Bool × ℕ) ℂ

/-- Value of a jet symbol. -/
def cjVal (u : ℝ → ℂ) (x : ℝ) (v : Bool × ℕ) : ℂ :=
  if v.1 then conj (iteratedDeriv v.2 u x) else iteratedDeriv v.2 u x

/-- Evaluation of a complex jet polynomial at a point. -/
def cjEval (u : ℝ → ℂ) (x : ℝ) : CJet →+* ℂ :=
  MvPolynomial.eval (cjVal u x)

/-- Spatial derivation on jet polynomials. -/
def cjD : Derivation ℂ CJet CJet :=
  MvPolynomial.mkDerivation ℂ (fun v : Bool × ℕ => (X (v.1, v.2 + 1) : CJet))

@[simp] theorem cjD_X (v : Bool × ℕ) : cjD (X v) = X (v.1, v.2 + 1) := by
  unfold cjD
  exact MvPolynomial.mkDerivation_X ℂ _ v

theorem hasDerivAt_iteratedDeriv_of_contDiff {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n u) (iteratedDeriv (n + 1) u x) x := by
  have hc : ContDiff ℝ ∞ (iteratedDeriv n u) := by
    rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv n hu
  have hd : Differentiable ℝ (iteratedDeriv n u) := hc.differentiable (by simp)
  have h := (hd x).hasDerivAt
  rwa [← iteratedDeriv_succ] at h

theorem hasDerivAt_cjVal {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (v : Bool × ℕ) (x : ℝ) :
    HasDerivAt (fun y => cjVal u y v) (cjVal u x (v.1, v.2 + 1)) x := by
  rcases v with ⟨b, n⟩
  cases b with
  | false =>
      simpa [cjVal] using hasDerivAt_iteratedDeriv_of_contDiff hu n x
  | true =>
      have h := (hasDerivAt_iteratedDeriv_of_contDiff hu n x).star
      simpa [cjVal] using h

theorem hasDerivAt_cjEval {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (Q : CJet) (x : ℝ) :
    HasDerivAt (fun y => cjEval u y Q) (cjEval u x (cjD Q)) x := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
      have h0 : cjD (C a) = 0 := cjD.map_algebraMap a
      simpa [cjEval, h0] using hasDerivAt_const x a
  | add P Q hP hQ =>
      convert hP.add hQ using 1
      · funext y
        simp [map_add]
      · simp [map_add]
  | mul_X P v hP =>
      have hX : HasDerivAt (fun y => cjEval u y (X v)) (cjEval u x (cjD (X v))) x := by
        simpa [cjEval] using hasDerivAt_cjVal hu v x
      have h := NlsGge.HierarchyRiccati.hasDerivAt_mul_complex_core hP hX
      have hval : cjEval u x (cjD (P * X v)) =
          cjEval u x (cjD P) * cjEval u x (X v) + cjEval u x P * cjEval u x (cjD (X v)) := by
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
        ring
      rw [hval]
      convert h using 1
      funext y
      simp [map_mul]

/-! ### The graded components as jet polynomials -/

/-- The jet polynomial of `F_{j,m}`, mirroring the one-based recursion. -/
def fPoly : ℕ → ℕ → CJet
  | 0, m => if m = 1 then X (true, 0) else 0
  | j + 1, m =>
      if m = 0 then 0
      else -(Complex.I / (m : ℂ)) • cjD (fPoly j m) + (Complex.I • X (true, 0)) * fPoly j (m - 1)
        - (Complex.I • X (false, 0)) * fPoly j (m + 1)

theorem gradedVector_eq_fPoly {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    ∀ m, gradedVector u j m = fun x => cjEval u x (fPoly j m) := by
  induction j with
  | zero =>
      intro m
      funext x
      by_cases hm : m = 1
      · subst hm
        simp [gradedVector_zero, oneBasedSeed, fPoly, cjEval, cjVal]
      · simp [gradedVector_zero, oneBasedSeed, fPoly, hm]
  | succ j ih =>
      intro m
      funext x
      rw [gradedVector_succ]
      by_cases hm : m = 0
      · subst hm
        simp [oneBasedOperator, fPoly]
      · have hderiv : deriv (gradedVector u j m) x = cjEval u x (cjD (fPoly j m)) := by
          rw [ih m]
          exact (hasDerivAt_cjEval hu (fPoly j m) x).deriv
        simp only [oneBasedOperator, hm, ite_false, fPoly]
        rw [hderiv, ih (m - 1), ih (m + 1)]
        simp only [map_sub, map_add, map_mul, MvPolynomial.smul_eq_C_mul, cjEval,
          MvPolynomial.eval_C, MvPolynomial.eval_X, cjVal]
        simp

/-! ### Order bound -/

/-- Jet polynomials involving only derivative orders `≤ j`. -/
def jetAdjoin (j : ℕ) : Subalgebra ℂ CJet :=
  Algebra.adjoin ℂ {p : CJet | ∃ v : Bool × ℕ, v.2 ≤ j ∧ p = X v}

theorem jetAdjoin_mono {j k : ℕ} (h : j ≤ k) : jetAdjoin j ≤ jetAdjoin k := by
  apply Algebra.adjoin_mono
  rintro p ⟨v, hv, rfl⟩
  exact ⟨v, le_trans hv h, rfl⟩

theorem X_mem_jetAdjoin {j : ℕ} (v : Bool × ℕ) (hv : v.2 ≤ j) : (X v : CJet) ∈ jetAdjoin j :=
  Algebra.subset_adjoin ⟨v, hv, rfl⟩

theorem cjD_mem_jetAdjoin {j : ℕ} {Q : CJet} (hQ : Q ∈ jetAdjoin j) : cjD Q ∈ jetAdjoin (j + 1) := by
  induction hQ using Algebra.adjoin_induction with
  | mem p hp =>
      obtain ⟨v, hv, rfl⟩ := hp
      rw [cjD_X]
      exact X_mem_jetAdjoin _ (by simp; omega)
  | algebraMap r =>
      rw [cjD.map_algebraMap]
      exact Subalgebra.zero_mem _
  | add p q _ _ hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
  | mul p q hp' hq' hp hq =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (jetAdjoin_mono (Nat.le_succ j) hp') hq)
        (Subalgebra.mul_mem _ (jetAdjoin_mono (Nat.le_succ j) hq') hp)

theorem fPoly_mem_jetAdjoin (j : ℕ) : ∀ m, fPoly j m ∈ jetAdjoin j := by
  induction j with
  | zero =>
      intro m
      unfold fPoly
      split
      · exact X_mem_jetAdjoin _ le_rfl
      · exact Subalgebra.zero_mem _
  | succ j ih =>
      intro m
      unfold fPoly
      split
      · exact Subalgebra.zero_mem _
      · have h0 : ∀ b : Bool, (Complex.I • (X (b, 0) : CJet)) ∈ jetAdjoin (j + 1) := fun b =>
          Subalgebra.smul_mem _ (X_mem_jetAdjoin _ (Nat.zero_le _)) _
        refine Subalgebra.sub_mem _ (Subalgebra.add_mem _ ?_ ?_) ?_
        · exact Subalgebra.smul_mem _ (cjD_mem_jetAdjoin (ih m)) _
        · exact Subalgebra.mul_mem _ (h0 true) (jetAdjoin_mono (Nat.le_succ j) (ih (m - 1)))
        · exact Subalgebra.mul_mem _ (h0 false) (jetAdjoin_mono (Nat.le_succ j) (ih (m + 1)))


/-! ### Real coordinates -/

/-- Real coordinates of the jets of order `≤ j`: `(n, false) = Re u^{(n)}(x)`, `(n, true) = Im u^{(n)}(x)`. -/
def realJet (j : ℕ) (u : ℝ → ℂ) (x : ℝ) : Fin (j + 1) × Bool → ℝ := fun v =>
  if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re

/-- The substitution `u^{(n)} = a_n + i b_n`, `ū^{(n)} = a_n − i b_n` (orders `> j` are sent to `0`). -/
def realSubst (j : ℕ) : CJet →ₐ[ℂ] MvPolynomial (Fin (j + 1) × Bool) ℂ :=
  MvPolynomial.aeval fun v : Bool × ℕ =>
    if h : v.2 ≤ j then
      (if v.1 then
        X (⟨v.2, Nat.lt_succ_of_le h⟩, false) - Complex.I • X (⟨v.2, Nat.lt_succ_of_le h⟩, true)
      else
        X (⟨v.2, Nat.lt_succ_of_le h⟩, false) + Complex.I • X (⟨v.2, Nat.lt_succ_of_le h⟩, true))
    else 0

theorem cjEval_eq_realSubst {j : ℕ} {Q : CJet} (hQ : Q ∈ jetAdjoin j) (u : ℝ → ℂ) (x : ℝ) :
    cjEval u x Q = MvPolynomial.eval (fun v => (realJet j u x v : ℂ)) (realSubst j Q) := by
  induction hQ using Algebra.adjoin_induction with
  | mem p hp =>
      obtain ⟨v, hv, rfl⟩ := hp
      rcases v with ⟨b, n⟩
      have hv' : n ≤ j := hv
      cases b with
      | false =>
          simp only [realSubst, MvPolynomial.aeval_X, hv', dite_eq_left, cjEval, MvPolynomial.eval_X, cjVal]
          simp only [Bool.false_eq_true, ite_false, map_add, map_smul, MvPolynomial.eval_X, realJet,
            smul_eq_mul, ite_true]
          apply Complex.ext <;> simp
      | true =>
          simp only [realSubst, MvPolynomial.aeval_X, hv', dite_eq_left, cjEval, MvPolynomial.eval_X, cjVal]
          simp only [ite_true, map_sub, map_smul, MvPolynomial.eval_X, realJet, smul_eq_mul,
            Bool.false_eq_true, ite_false]
          apply Complex.ext <;> simp
  | algebraMap r =>
      simp [cjEval, realSubst, MvPolynomial.algebraMap_eq]
  | add p q _ _ hp hq =>
      rw [map_add, map_add, map_add, hp, hq]
  | mul p q _ _ hp hq =>
      rw [map_mul, map_mul, map_mul, hp, hq]

/-- Real part of the coefficients of a complex polynomial. -/
def realPart {σ : Type*} (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d).re

theorem eval_realPart {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) (y : σ → ℝ) :
    MvPolynomial.eval y (realPart P) = (MvPolynomial.eval (fun v => (y v : ℂ)) P).re := by
  rw [realPart, map_sum, MvPolynomial.eval_eq' (fun v => (y v : ℂ)) P, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  have : (∏ i, ((y i : ℂ)) ^ d i) = ((∏ i, y i ^ d i : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_mul_ofReal]

theorem eval_map_conj_of_real {σ : Type*} (P : MvPolynomial σ ℂ) (y : σ → ℝ) :
    MvPolynomial.eval (fun v => (y v : ℂ)) (MvPolynomial.map (starRingEnd ℂ) P) =
      conj (MvPolynomial.eval (fun v => (y v : ℂ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P v hP => simp [hP]

/-- The real polynomial representing `ρ_{2j}`. -/
def rhoPoly (j : ℕ) : MvPolynomial (Fin (j + 1) × Bool) ℝ :=
  realPart (∑ m ∈ Finset.Icc 1 (j + 1),
    realSubst j (fPoly j m) * MvPolynomial.map (starRingEnd ℂ) (realSubst j (fPoly j m)))

theorem eval_rhoPoly (j : ℕ) (y : Fin (j + 1) × Bool → ℝ) :
    MvPolynomial.eval y (rhoPoly j) =
      ∑ m ∈ Finset.Icc 1 (j + 1),
        ‖MvPolynomial.eval (fun v => (y v : ℂ)) (realSubst j (fPoly j m))‖ ^ 2 := by
  rw [rhoPoly, eval_realPart, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, eval_map_conj_of_real, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

theorem rhoPoly_nonneg (j : ℕ) (y : Fin (j + 1) × Bool → ℝ) : 0 ≤ MvPolynomial.eval y (rhoPoly j) := by
  rw [eval_rhoPoly]
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem density_eq_eval_rhoPoly {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) (x : ℝ) :
    density j u x = MvPolynomial.eval (realJet j u x) (rhoPoly j) := by
  rw [eval_rhoPoly, density]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [gradedComponent, gradedVector_eq_fPoly hu j m]
  simp only
  rw [cjEval_eq_realSubst (fPoly_mem_jetAdjoin j m) u x]


/-! ### Densities as pointwise squared norms; charge and first-component identities -/

/-- `ρ_{2j}(u; x) = ∑_k |(𝒜_u^j v_u)_k(x)|²` (IN-GRADE-CHANGE), for every function `u`. -/
theorem density_eq_pointwiseSqNorm (u : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    density j u x = pointwiseSqNorm (seedIterate u j) x := by
  rw [pointwiseSqNorm_eq_sum (N := j + 1)
    (fun k hk => iterate_zeroBasedSeed_support u j k (by omega)) x, density]
  have hF : ∀ m ∈ Finset.Icc 1 (j + 1),
      ‖gradedComponent j m u x‖ ^ 2 = ‖seedIterate u j (m - 1) x‖ ^ 2 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [grade_conventions_agree.2.2.2.2.2 u j m x hm1]
    simp [norm_pow, seedIterate]
  rw [Finset.sum_congr rfl hF]
  refine Finset.sum_nbij' (fun m => m - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at hm
    simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range]
    omega
  · intro k hk
    simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range] at hk
    simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc]
    omega
  · intro m hm
    simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at hm
    show m - 1 + 1 = m
    omega
  · intro k _
    show k + 1 - 1 = k
    omega
  · intro m _
    rfl

theorem periodCharge_eq_riccati {j : ℕ} {L : ℝ} {u : ℝ → ℂ} (hL : 0 < L) (hu : ContDiff ℝ ∞ u)
    (hp : Function.Periodic u L) :
    ((periodCharge j L u : ℝ) : ℂ) =
      (-1 : ℂ) ^ (j + 1) * ∫ x in (0 : ℝ)..L, u x * riccatiCoefficient u (2 * j + 1) x := by
  obtain ⟨h1, h2, _⟩ := jacobi_charge_identity.1 j L u hL hu hp
  rw [h1, h2, periodCharge]
  congr 2
  funext x
  exact density_eq_pointwiseSqNorm u j x

/-- `(-1)^{j+1} p_{j+1} = (-i)^j F_{j,1}` for smooth `u`. -/
theorem riccati_first_component {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) (x : ℝ) :
    (-1 : ℂ) ^ (j + 1) * riccatiCoefficient u (j + 1) x =
      (-Complex.I) ^ j * gradedComponent j 1 u x := by
  rw [grade_conventions_agree.2.2.2.2.2 u j 1 x le_rfl]
  have h0 := (formal_resolvent_identity u hu).2.2.2.2.2.2 j
  simp only [Nat.sub_self, pow_zero, one_mul]
  rw [h0]
  simp only [resolventCoefficient, Nat.add_sub_cancel, map_mul, map_neg, map_pow, Complex.conj_I,
    Complex.conj_conj]
  have hsq : ((-Complex.I) ^ j) * ((-Complex.I) ^ j) = (-1 : ℂ) ^ j := by
    rw [← mul_pow]
    congr 1
    rw [neg_mul_neg, Complex.I_mul_I]
  linear_combination (riccatiCoefficient u (j + 1) x) * hsq

theorem riccati_sq_le_density {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) (x : ℝ) :
    ‖riccatiCoefficient u (j + 1) x‖ ^ 2 ≤ density j u x := by
  have h := riccati_first_component hu j x
  have hn : ‖riccatiCoefficient u (j + 1) x‖ = ‖gradedComponent j 1 u x‖ := by
    have := congrArg norm h
    simpa [norm_mul, norm_pow] using this
  rw [hn, density]
  exact Finset.single_le_sum (f := fun m => ‖gradedComponent j m u x‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)

/-! ### Germ locality -/

theorem gradedVector_eventuallyEq {f g : ℝ → ℂ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) (j : ℕ) :
    ∀ m, gradedVector f j m =ᶠ[𝓝 x] gradedVector g j m := by
  induction j with
  | zero =>
      intro m
      filter_upwards [h] with y hy
      simp [gradedVector_zero, oneBasedSeed, hy]
  | succ j ih =>
      intro m
      have hd := (ih m).deriv
      filter_upwards [h, hd, ih (m - 1), ih (m + 1)] with y hy hdy h1 h2
      rw [gradedVector_succ, gradedVector_succ]
      simp only [oneBasedOperator]
      rw [hy, hdy, h1, h2]

theorem density_eq_of_eventuallyEq {f g : ℝ → ℂ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) (j : ℕ) :
    density j f x = density j g x := by
  unfold density gradedComponent
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(gradedVector_eventuallyEq h j m).eq_of_nhds]

theorem gradedComponent_eq_of_eventuallyEq {f g : ℝ → ℂ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) (j m : ℕ) :
    gradedComponent j m f x = gradedComponent j m g x :=
  (gradedVector_eventuallyEq h j m).eq_of_nhds

theorem riccatiCoefficient_eq_of_eventuallyEq {f g : ℝ → ℂ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) (k : ℕ) :
    riccatiCoefficient f k x = riccatiCoefficient g k x := by
  unfold riccatiCoefficient NlsGge.HierarchyRiccati.Core.riccatiJetEvaluation
  have hv : (fun v => NlsGge.HierarchyRiccati.Core.riccatiJetFunction f v x) =
      fun v => NlsGge.HierarchyRiccati.Core.riccatiJetFunction g v x := by
    funext v
    unfold NlsGge.HierarchyRiccati.Core.riccatiJetFunction
    split
    · have hs : (fun y => star (f y)) =ᶠ[𝓝 x] fun y => star (g y) := by
        filter_upwards [h] with y hy
        rw [hy]
      exact hs.iteratedDeriv_eq v.2
    · exact h.iteratedDeriv_eq v.2
  rw [hv]

theorem realJet_eq_of_eventuallyEq {f g : ℝ → ℂ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) (j : ℕ) :
    realJet j f x = realJet j g x := by
  funext v
  simp only [realJet, h.iteratedDeriv_eq]

/-- A local smooth field agrees near each point of its domain with a whole-line smooth field. -/
theorem exists_smooth_eventuallyEq {U : TopologicalSpace.Opens ℝ}
    (u : NlsGge.InfiniteVolume.SmoothField U) {x : ℝ} (hx : x ∈ (U : Set ℝ)) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] u.toFun := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  let φ : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => (φ y : ℂ) * u.toFun y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ (U : Set ℝ)
    · have hφ : ContDiffAt ℝ ∞ (fun y => (φ y : ℂ)) y :=
        (Complex.ofRealCLM.contDiff.comp φ.contDiff).contDiffAt
      exact hφ.mul (u.contDiffOn.contDiffAt (U.isOpen.mem_nhds hy))
    · have hyball : y ∉ Metric.closedBall x (r / 2) := fun hy' =>
        hy (hball (Metric.closedBall_subset_ball (by linarith) hy'))
      have hopen : IsOpen (Metric.closedBall x (r / 2))ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hzero : (fun y => (φ y : ℂ) * u.toFun y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hyball] with z hz
        have : φ z = 0 := by
          apply Function.notMem_support.mp
          rw [φ.support_eq]
          exact fun hz' => hz (Metric.ball_subset_closedBall hz')
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · filter_upwards [Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < r / 4)] with y hy
    rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
    simp

/-! ### Continuity of finite jet evaluation in the local smooth topology -/

theorem continuous_jet_apply {U : TopologicalSpace.Opens ℝ} (n : ℕ) :
    Continuous (fun u : NlsGge.InfiniteVolume.SmoothField U => u.jet n) := by
  have h : Continuous (fun u : NlsGge.InfiniteVolume.SmoothField U => fun k : ℕ => u.jet k) :=
    continuous_induced_dom
  exact (continuous_apply n).comp h

theorem jet_apply_eq {U : TopologicalSpace.Opens ℝ} (u : NlsGge.InfiniteVolume.SmoothField U) (n : ℕ)
    (y : (U : Set ℝ)) : u.jet n y = iteratedDeriv n u.toFun y := rfl

/-- Re/Im jets of order `≤ N` as a real vector. -/
def reImJet (N : ℕ) (f : ℝ → ℂ) (x : ℝ) : Fin (N + 1) × Bool → ℝ := fun v =>
  if v.2 then (iteratedDeriv v.1 f x).im else (iteratedDeriv v.1 f x).re

theorem continuous_reImJet_point {U : TopologicalSpace.Opens ℝ} (N : ℕ) {x : ℝ}
    (hx : x ∈ (U : Set ℝ)) :
    Continuous (fun u : NlsGge.InfiniteVolume.SmoothField U => reImJet N u.toFun x) := by
  apply continuous_pi
  intro v
  have hc : Continuous (fun u : NlsGge.InfiniteVolume.SmoothField U => iteratedDeriv v.1 u.toFun x) :=
    (continuous_jet_apply (U := U) v.1).eval_const (⟨x, hx⟩ : (U : Set ℝ))
  unfold reImJet
  split
  · exact Complex.continuous_im.comp hc
  · exact Complex.continuous_re.comp hc

theorem continuous_reImJet_proj {U : TopologicalSpace.Opens ℝ} (N : ℕ) {a b : ℝ}
    (hab : Set.uIcc a b ⊆ (U : Set ℝ)) :
    Continuous (fun p : NlsGge.InfiniteVolume.SmoothField U × ℝ =>
      reImJet N p.1.toFun (Set.projIcc (min a b) (max a b) min_le_max p.2)) := by
  have : LocallyCompactSpace (U : Set ℝ) := U.isOpen.locallyCompactSpace
  apply continuous_pi
  intro v
  have hmem : ∀ t : ℝ, (Set.projIcc (min a b) (max a b) min_le_max t : ℝ) ∈ (U : Set ℝ) := fun t =>
    hab (Set.projIcc (min a b) (max a b) min_le_max t).2
  have hpt : Continuous (fun p : NlsGge.InfiniteVolume.SmoothField U × ℝ =>
      (⟨(Set.projIcc (min a b) (max a b) min_le_max p.2 : ℝ), hmem p.2⟩ : (U : Set ℝ))) :=
    Continuous.subtype_mk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)) _
  have hc : Continuous (fun p : NlsGge.InfiniteVolume.SmoothField U × ℝ =>
      iteratedDeriv v.1 p.1.toFun (Set.projIcc (min a b) (max a b) min_le_max p.2)) :=
    ((continuous_jet_apply (U := U) v.1).comp continuous_fst).eval hpt
  unfold reImJet
  split
  · exact Complex.continuous_im.comp hc
  · exact Complex.continuous_re.comp hc

theorem measurable_poly_point {U : TopologicalSpace.Opens ℝ} (N : ℕ)
    (P : MvPolynomial (Fin (N + 1) × Bool) ℝ) {x : ℝ} (hx : x ∈ (U : Set ℝ)) :
    Measurable (fun u : NlsGge.InfiniteVolume.SmoothField U =>
      MvPolynomial.eval (reImJet N u.toFun x) P) :=
  ((MvPolynomial.continuous_eval P).comp (continuous_reImJet_point N hx)).measurable

theorem measurable_poly_integral {U : TopologicalSpace.Opens ℝ} (N : ℕ)
    (P : MvPolynomial (Fin (N + 1) × Bool) ℝ) {a b : ℝ} (hab : Set.uIcc a b ⊆ (U : Set ℝ)) :
    Measurable (fun u : NlsGge.InfiniteVolume.SmoothField U =>
      ∫ x in a..b, MvPolynomial.eval (reImJet N u.toFun x) P) := by
  let F : NlsGge.InfiniteVolume.SmoothField U → ℝ → ℝ := fun u t =>
    MvPolynomial.eval (reImJet N u.toFun (Set.projIcc (min a b) (max a b) min_le_max t)) P
  have hF : Continuous (Function.uncurry F) :=
    (MvPolynomial.continuous_eval P).comp (continuous_reImJet_proj N hab)
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hF a b
  have heq : (fun u : NlsGge.InfiniteVolume.SmoothField U =>
      ∫ x in a..b, MvPolynomial.eval (reImJet N u.toFun x) P) = fun u => ∫ t in a..b, F u t := by
    funext u
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ Set.Icc (min a b) (max a b) := ht
    simp only [F, Set.projIcc_of_mem _ ht']
  rw [heq]
  exact hcont.measurable

/-- Formal statement. -/
theorem positive_density_charge_identity :
    -- (1) ρ_{2j} is a nonnegative real polynomial in Re/Im of u, u', …, u^{(j)}:
    --     variable (n, false) ↦ Re u^{(n)}(x), (n, true) ↦ Im u^{(n)}(x), n ≤ j
    (∀ j : ℕ, ∃ R : MvPolynomial (Fin (j + 1) × Bool) ℝ,
      (∀ y : Fin (j + 1) × Bool → ℝ, 0 ≤ MvPolynomial.eval y R) ∧
      ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
        density j u x = MvPolynomial.eval
          (fun v : Fin (j + 1) × Bool =>
            if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re) R) ∧
    -- (2) smooth periodic field: Q_{2j,L} = (-1)^{j+1} ∫₀ᴸ u p_{2j+1} = ∫₀ᴸ ρ_{2j}
    (∀ (j : ℕ) (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
      ((periodCharge j L u : ℝ) : ℂ) =
          (-1 : ℂ) ^ (j + 1) * ∫ x in (0 : ℝ)..L, u x * riccatiCoefficient u (2 * j + 1) x ∧
      periodCharge j L u = ∫ x in (0 : ℝ)..L, density j u x) ∧
    -- (3) every smooth field, pointwise: (-1)^{j+1} p_{j+1} = (-i)^j F_{j,1}, |p_{j+1}|² ≤ ρ_{2j}
    (∀ (j : ℕ) (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
      (-1 : ℂ) ^ (j + 1) * riccatiCoefficient u (j + 1) x =
          (-Complex.I) ^ j * gradedComponent j 1 u x ∧
      ‖riccatiCoefficient u (j + 1) x‖ ^ 2 ≤ density j u x) ∧
    -- (4) Borel on smooth fields (local smooth topology, DEF-SMOOTH): local densities and
    --     compact-interval integrals
    (∀ (j : ℕ) (x : ℝ),
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothLocal => density j u.toFun x)) ∧
    (∀ (j : ℕ) (a b : ℝ),
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothLocal =>
        ∫ x in a..b, density j u.toFun x)) ∧
    -- Local-domain versions (resubmission): fields in DEF-SMOOTH's `SmoothField U = C^∞(U; ℂ)` for
    -- every open `U ⊆ ℝ` (stored zero-extended; only points of `U` are used), points `x ∈ U`, and
    -- compact intervals contained in `U`.
    -- (1') the same polynomial representation of ρ_{2j} at every point of the domain
    (∀ j : ℕ, ∃ R : MvPolynomial (Fin (j + 1) × Bool) ℝ,
      (∀ y : Fin (j + 1) × Bool → ℝ, 0 ≤ MvPolynomial.eval y R) ∧
      ∀ (U : TopologicalSpace.Opens ℝ) (u : NlsGge.InfiniteVolume.SmoothField U) (x : ℝ),
        x ∈ (U : Set ℝ) →
        density j u.toFun x = MvPolynomial.eval
          (fun v : Fin (j + 1) × Bool =>
            if v.2 then (iteratedDeriv v.1 u.toFun x).im
            else (iteratedDeriv v.1 u.toFun x).re) R) ∧
    -- (3') pointwise identities on the domain of a local smooth field
    (∀ (j : ℕ) (U : TopologicalSpace.Opens ℝ) (u : NlsGge.InfiniteVolume.SmoothField U) (x : ℝ),
      x ∈ (U : Set ℝ) →
      (-1 : ℂ) ^ (j + 1) * riccatiCoefficient u.toFun (j + 1) x =
          (-Complex.I) ^ j * gradedComponent j 1 u.toFun x ∧
      ‖riccatiCoefficient u.toFun (j + 1) x‖ ^ 2 ≤ density j u.toFun x) ∧
    -- (4') Borel in the local smooth topology of `SmoothField U`: local densities at points of `U`
    (∀ (U : TopologicalSpace.Opens ℝ) (j : ℕ) (x : ℝ), x ∈ (U : Set ℝ) →
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothField U => density j u.toFun x)) ∧
    -- (5') ... and integrals over compact intervals contained in `U`
    (∀ (U : TopologicalSpace.Opens ℝ) (j : ℕ) (a b : ℝ), Set.uIcc a b ⊆ (U : Set ℝ) →
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothField U =>
        ∫ x in a..b, density j u.toFun x)) ∧
    -- (6) (second resubmission) every finite-order local density, i.e. every real polynomial `P` in the
    --     real and imaginary parts of the jets u, u', …, u^{(N)}, evaluated at a point of the domain,
    --     is Borel on `SmoothField U`
    (∀ (N : ℕ) (P : MvPolynomial (Fin (N + 1) × Bool) ℝ) (U : TopologicalSpace.Opens ℝ) (x : ℝ),
      x ∈ (U : Set ℝ) →
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothField U =>
        MvPolynomial.eval (fun v : Fin (N + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u.toFun x).im else (iteratedDeriv v.1 u.toFun x).re) P)) ∧
    -- (7) ... and so is its integral over every compact interval contained in `U`
    (∀ (N : ℕ) (P : MvPolynomial (Fin (N + 1) × Bool) ℝ) (U : TopologicalSpace.Opens ℝ) (a b : ℝ),
      Set.uIcc a b ⊆ (U : Set ℝ) →
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothField U =>
        ∫ x in a..b, MvPolynomial.eval (fun v : Fin (N + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u.toFun x).im else (iteratedDeriv v.1 u.toFun x).re) P)) := by
  have hdens_local : ∀ (j : ℕ) (U : TopologicalSpace.Opens ℝ) (u : NlsGge.InfiniteVolume.SmoothField U)
      (x : ℝ), x ∈ (U : Set ℝ) →
      density j u.toFun x = MvPolynomial.eval (realJet j u.toFun x) (rhoPoly j) := by
    intro j U u x hx
    obtain ⟨g, hg, hgx⟩ := exists_smooth_eventuallyEq u hx
    rw [← density_eq_of_eventuallyEq hgx j, ← realJet_eq_of_eventuallyEq hgx j]
    exact density_eq_eval_rhoPoly hg j x
  have hmeas_point : ∀ (U : TopologicalSpace.Opens ℝ) (j : ℕ) (x : ℝ), x ∈ (U : Set ℝ) →
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothField U => density j u.toFun x) := by
    intro U j x hx
    have heq : (fun u : NlsGge.InfiniteVolume.SmoothField U => density j u.toFun x) =
        fun u => MvPolynomial.eval (reImJet j u.toFun x) (rhoPoly j) := by
      funext u
      exact hdens_local j U u x hx
    rw [heq]
    exact measurable_poly_point j (rhoPoly j) hx
  have hmeas_int : ∀ (U : TopologicalSpace.Opens ℝ) (j : ℕ) (a b : ℝ), Set.uIcc a b ⊆ (U : Set ℝ) →
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothField U => ∫ x in a..b, density j u.toFun x) := by
    intro U j a b hab
    have heq : (fun u : NlsGge.InfiniteVolume.SmoothField U => ∫ x in a..b, density j u.toFun x) =
        fun u => ∫ x in a..b, MvPolynomial.eval (reImJet j u.toFun x) (rhoPoly j) := by
      funext u
      exact intervalIntegral.integral_congr fun x hx => hdens_local j U u x (hab hx)
    rw [heq]
    exact measurable_poly_integral j (rhoPoly j) hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1)
    intro j
    exact ⟨rhoPoly j, rhoPoly_nonneg j, fun u hu x => density_eq_eval_rhoPoly hu j x⟩
  · -- (2)
    intro j L u hL hu hp
    exact ⟨periodCharge_eq_riccati hL hu hp, rfl⟩
  · -- (3)
    intro j u hu x
    exact ⟨riccati_first_component hu j x, riccati_sq_le_density hu j x⟩
  · -- (4)
    intro j x
    exact hmeas_point ⊤ j x (by simp)
  · -- (5)
    intro j a b
    exact hmeas_int ⊤ j a b (by simp)
  · -- (1')
    intro j
    exact ⟨rhoPoly j, rhoPoly_nonneg j, fun U u x hx => hdens_local j U u x hx⟩
  · -- (3')
    intro j U u x hx
    obtain ⟨g, hg, hgx⟩ := exists_smooth_eventuallyEq u hx
    rw [← riccatiCoefficient_eq_of_eventuallyEq hgx, ← gradedComponent_eq_of_eventuallyEq hgx,
      ← density_eq_of_eventuallyEq hgx j]
    exact ⟨riccati_first_component hg j x, riccati_sq_le_density hg j x⟩
  · -- (4')
    intro U j x hx
    exact hmeas_point U j x hx
  · -- (5')
    intro U j a b hab
    exact hmeas_int U j a b hab
  · -- (6)
    intro N P U x hx
    exact measurable_poly_point N P hx
  · -- (7)
    intro N P U a b hab
    exact measurable_poly_integral N P hab

end

end NlsGge.Hierarchy.Positive
