import NlsGge.InfiniteVolume.Hierarchy.LocalizationJoint
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsJetPrincipal

/-! CP7 HI-14 (static): structural form of the linearization.  Chain rule for the evaluation of a polynomial along an
affine valuation, and the orders of the variables of `∂_v N` for the nonlinear part `N` of `P_j` (clause (2): every
monomial has odd degree `d ≥ 3` and derivative count `2j+1−d ≤ 2j−2`). -/
set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

theorem eval_affine_deriv {σ : Type*} [DecidableEq σ] (P : MvPolynomial σ ℂ) (val w : σ → ℂ) :
    HasDerivAt (fun ε : ℝ => eval (fun v => val v + (ε : ℂ) * w v) P)
      (∑ v ∈ P.vars, eval val (pderiv v P) * w v) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℝ) a
  | add P Q hP hQ =>
    have hsum : ∑ v ∈ (P + Q).vars, eval val (pderiv v (P + Q)) * w v =
        (∑ v ∈ P.vars, eval val (pderiv v P) * w v) + ∑ v ∈ Q.vars, eval val (pderiv v Q) * w v := by
      have hsub : (P + Q).vars ⊆ P.vars ∪ Q.vars := MvPolynomial.vars_add_subset P Q
      rw [Finset.sum_subset hsub (fun v _ hv => by rw [pderiv_eq_zero_of_notMem_vars hv]; simp)]
      simp only [map_add, eval_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · exact (Finset.sum_subset Finset.subset_union_left (fun v _ hv => by
          rw [pderiv_eq_zero_of_notMem_vars hv]; simp)).symm
      · exact (Finset.sum_subset Finset.subset_union_right (fun v _ hv => by
          rw [pderiv_eq_zero_of_notMem_vars hv]; simp)).symm
    rw [hsum]
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    have hx : HasDerivAt (fun ε : ℝ => val i + (ε : ℂ) * w i) (w i) 0 := by
      have h0 : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
      simpa using (h0.mul_const (w i)).const_add (val i)
    have hsub : (P * X i).vars ⊆ P.vars ∪ {i} := by
      refine (MvPolynomial.vars_mul P (X i)).trans ?_
      refine Finset.union_subset_union (subset_refl _) ?_
      simp [MvPolynomial.vars_X]
    have hsum : ∑ v ∈ (P * X i).vars, eval val (pderiv v (P * X i)) * w v =
        (∑ v ∈ P.vars, eval val (pderiv v P) * w v) * val i + eval val P * w i := by
      rw [Finset.sum_subset hsub (fun v _ hv => by rw [pderiv_eq_zero_of_notMem_vars hv]; simp)]
      have h1 : ∀ v, eval val (pderiv v (P * X i)) * w v =
          eval val (pderiv v P) * w v * val i + eval val P * (if v = i then w i else 0) := by
        intro v
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        simp only [map_add, map_mul, eval_X, pderiv_X]
        by_cases hv : v = i
        · subst hv; simp [Pi.single_apply]; ring
        · simp [hv, Pi.single_apply]; ring
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
      have hP' : ∑ v ∈ P.vars ∪ {i}, eval val (pderiv v P) * w v * val i =
          (∑ v ∈ P.vars, eval val (pderiv v P) * w v) * val i := by
        rw [← Finset.sum_mul]
        congr 1
        exact (Finset.sum_subset Finset.subset_union_left (fun v _ hv => by
          rw [pderiv_eq_zero_of_notMem_vars hv]; simp)).symm
      rw [hP']
      simp
    rw [hsum]
    simp only [map_mul, eval_X]
    convert hP.mul hx using 1
    simp [add_comm]

/-- support property of the nonlinear part `N_j` of `P_j` (clause (2)) -/
def NonlinSupport (j : ℕ) (N : MvPolynomial (ℕ × Bool) ℂ) : Prop :=
  ∀ m ∈ N.support, Odd m.degree ∧ 3 ≤ m.degree ∧ (∑ v ∈ m.support, v.1 * m v) + m.degree = 2 * j + 1

theorem nonlin_vars_order {j : ℕ} {N : MvPolynomial (ℕ × Bool) ℂ} (hN : NonlinSupport j N)
    {w : ℕ × Bool} (hw : w ∈ N.vars) : w.1 + 2 ≤ 2 * j := by
  rw [MvPolynomial.mem_vars] at hw
  obtain ⟨m, hm, hwm⟩ := hw
  obtain ⟨-, h3, hsum⟩ := hN m hm
  have hw1 : 1 ≤ m w := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hwm)
  have h1 : w.1 * m w ≤ ∑ v ∈ m.support, v.1 * m v :=
    Finset.single_le_sum (f := fun v => v.1 * m v) (fun v _ => Nat.zero_le _) hwm
  have h2 : w.1 ≤ w.1 * m w := Nat.le_mul_of_pos_right _ hw1
  omega

theorem jetVal_eq_jets {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (fun v : ℕ × Bool => if v.2 then conj (iteratedDeriv v.1 f x) else iteratedDeriv v.1 f x) =
      jets f (cf f) x := by
  funext v
  rcases v with ⟨k, b⟩
  cases b
  · simp [jets]
  · simp only [jets, cf, ↓reduceIte]
    rw [congrFun (iteratedDeriv_conj f hf k) x]

/-- the explicit generator formula of clause (2): `P_j(u) = (−1)^{j+1} i u^{(2j)} + eval(jetVal u)(N)` for every smooth `u` -/
def PjFormula (j : ℕ) (N : MvPolynomial (ℕ × Bool) ℂ) : Prop :=
  ∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → ∀ x : ℝ,
    hiGenerator j u x = (-1 : ℂ) ^ (j + 1) * Complex.I * iteratedDeriv (2 * j) u x +
      MvPolynomial.eval (fun v : ℕ × Bool => if v.2 then conj (iteratedDeriv v.1 u x) else iteratedDeriv v.1 u x) N

/-- **Structural form of the linearization of `𝓗 = iP_j`, for every `N` realizing the generator formula**: for smooth `u, g`,
`D𝓗(u)[g] = (−1)^j g^{(2j)} + ∑_{ν ≤ 2j−2} (a_ν g^{(ν)} + b_ν ḡ^{(ν)})`, `a_ν, b_ν = i ∂_{(ν,·)} N`. -/
theorem linearizedGenerator_structure_of (j : ℕ) (N : MvPolynomial (ℕ × Bool) ℂ) (hNs : NonlinSupport j N)
    (hP : PjFormula j N) :
    ∀ u g : ℝ → ℂ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ g → ∀ x : ℝ,
        linearizedGenerator j u g x = (((-1 : ℝ) ^ j : ℝ) : ℂ) * iteratedDeriv (2 * j) g x +
          ∑ ν ∈ Finset.range (2 * j - 1),
            (Complex.I * eval (jets u (cf u) x) (pderiv (ν, false) N) * iteratedDeriv ν g x +
             Complex.I * eval (jets u (cf u) x) (pderiv (ν, true) N) * conj (iteratedDeriv ν g x)) := by
  classical
  intro u g hu hg x
  set val := jets u (cf u) x with hval
  set w := jets g (cf g) x with hw
  set c : ℂ := (-1 : ℂ) ^ (j + 1) * Complex.I with hc
  have hfun : (fun ε : ℝ => Complex.I * hiGenerator j (fun y => u y + (ε : ℂ) * g y) x) =
      fun ε : ℝ => Complex.I * (c * (iteratedDeriv (2 * j) u x + (ε : ℂ) * iteratedDeriv (2 * j) g x) +
        eval (fun v => val v + (ε : ℂ) * w v) N) := by
    funext ε
    have hv : ContDiff ℝ ∞ (fun y => u y + (ε : ℂ) * g y) := hu.add (contDiff_const.mul hg)
    rw [hP _ hv x]
    have h1 : iteratedDeriv (2 * j) (fun y => u y + (ε : ℂ) * g y) x =
        iteratedDeriv (2 * j) u x + (ε : ℂ) * iteratedDeriv (2 * j) g x := by
      have h := jets_vary hu hg ε x (2 * j, false)
      have h' : iteratedDeriv (2 * j) (vary u g ε) x =
          iteratedDeriv (2 * j) u x + (ε : ℂ) * iteratedDeriv (2 * j) g x := by simpa [jets] using h
      exact h'
    have h2 : (fun v : ℕ × Bool => if v.2 then conj (iteratedDeriv v.1 (fun y => u y + (ε : ℂ) * g y) x)
        else iteratedDeriv v.1 (fun y => u y + (ε : ℂ) * g y) x) = fun v => val v + (ε : ℂ) * w v := by
      rw [jetVal_eq_jets hv x]
      funext v
      exact jets_vary hu hg ε x v
    rw [h1, h2]
  have h0 : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hA : HasDerivAt (fun ε : ℝ => iteratedDeriv (2 * j) u x + (ε : ℂ) * iteratedDeriv (2 * j) g x)
      (iteratedDeriv (2 * j) g x) 0 := by
    simpa using (h0.mul_const (iteratedDeriv (2 * j) g x)).const_add (iteratedDeriv (2 * j) u x)
  have hd : HasDerivAt (fun ε : ℝ => Complex.I * (c * (iteratedDeriv (2 * j) u x + (ε : ℂ) * iteratedDeriv (2 * j) g x) +
        eval (fun v => val v + (ε : ℂ) * w v) N))
      (Complex.I * (c * iteratedDeriv (2 * j) g x + ∑ v ∈ N.vars, eval val (pderiv v N) * w v)) 0 :=
    ((hA.const_mul c).add (eval_affine_deriv N val w)).const_mul Complex.I
  unfold linearizedGenerator
  rw [hfun, hd.deriv]
  have hsub : N.vars ⊆ Finset.range (2 * j - 1) ×ˢ (Finset.univ : Finset Bool) := by
    intro v hv
    have := nonlin_vars_order hNs hv
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    omega
  have hsum : ∑ v ∈ N.vars, eval val (pderiv v N) * w v =
      ∑ ν ∈ Finset.range (2 * j - 1), (eval val (pderiv (ν, false) N) * iteratedDeriv ν g x +
        eval val (pderiv (ν, true) N) * conj (iteratedDeriv ν g x)) := by
    rw [Finset.sum_subset hsub (fun v _ hv => by rw [pderiv_eq_zero_of_notMem_vars hv]; simp),
      Finset.sum_product]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Fintype.sum_bool]
    have e1 : w (ν, false) = iteratedDeriv ν g x := by simp [hw, jets]
    have e2 : w (ν, true) = conj (iteratedDeriv ν g x) := by
      simp only [hw, jets, cf, ↓reduceIte]
      rw [congrFun (iteratedDeriv_conj g hg ν) x]
    rw [e1, e2]; ring
  have hIc : Complex.I * c = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
    rw [hc]; push_cast
    have : Complex.I * ((-1 : ℂ) ^ (j + 1) * Complex.I) = ((-1 : ℂ) ^ (j + 1)) * (Complex.I ^ 2) := by ring
    rw [this, Complex.I_sq, pow_succ]; ring
  rw [hsum, mul_add, ← mul_assoc, hIc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- **Structural form of the linearization of `𝓗 = iP_j`**: existence of `N`. -/
theorem linearizedGenerator_structure (j : ℕ) :
    ∃ N : MvPolynomial (ℕ × Bool) ℂ, NonlinSupport j N ∧
      ∀ u g : ℝ → ℂ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ g → ∀ x : ℝ,
        linearizedGenerator j u g x = (((-1 : ℝ) ^ j : ℝ) : ℂ) * iteratedDeriv (2 * j) g x +
          ∑ ν ∈ Finset.range (2 * j - 1),
            (Complex.I * eval (jets u (cf u) x) (pderiv (ν, false) N) * iteratedDeriv ν g x +
             Complex.I * eval (jets u (cf u) x) (pderiv (ν, true) N) * conj (iteratedDeriv ν g x)) := by
  obtain ⟨N, hN, hP⟩ := principal_part j
  have hNs : NonlinSupport j N := fun m hm => by
    obtain ⟨h1, h2, h3⟩ := hN m hm
    exact ⟨h1, h2, h3⟩
  exact ⟨N, hNs, linearizedGenerator_structure_of j N hNs hP⟩

/-- the canonical `N_j` of clause (2), fixed once -/
def Nj (j : ℕ) : MvPolynomial (ℕ × Bool) ℂ := Classical.choose (principal_part j)

theorem Nj_spec (j : ℕ) : NonlinSupport j (Nj j) ∧ PjFormula j (Nj j) := by
  obtain ⟨hN, hP⟩ := Classical.choose_spec (principal_part j)
  exact ⟨fun m hm => by obtain ⟨h1, h2, h3⟩ := hN m hm; exact ⟨h1, h2, h3⟩, hP⟩

#print axioms linearizedGenerator_structure_of

theorem pderiv_vars_order {j : ℕ} {N : MvPolynomial (ℕ × Bool) ℂ} (hN : NonlinSupport j N)
    (v : ℕ × Bool) {w : ℕ × Bool} (hw : w ∈ (pderiv v N).vars) : v.1 + w.1 + 2 ≤ 2 * j := by
  classical
  rw [N.as_sum, map_sum] at hw
  obtain ⟨m, hm, hwm⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hw)
  rw [pderiv_monomial] at hwm
  have hr : N.coeff m * ((m v : ℕ) : ℂ) ≠ 0 := by
    intro h; rw [h] at hwm; simp at hwm
  have hmv : m v ≠ 0 := by
    intro h0; apply hr; rw [h0]; simp
  have hw1 : w ∈ (m - Finsupp.single v 1).support := by
    rw [MvPolynomial.vars_monomial hr] at hwm; exact hwm
  obtain ⟨-, h3, hsum⟩ := hN m hm
  have hmv1 : 1 ≤ m v := Nat.one_le_iff_ne_zero.mpr hmv
  have hwne : ((m - Finsupp.single v 1 : (ℕ × Bool) →₀ ℕ) w) ≠ 0 := Finsupp.mem_support_iff.mp hw1
  by_cases hwv : w = v
  · subst hwv
    have h2 : 2 ≤ m w := by
      have : ((m - Finsupp.single w 1 : (ℕ × Bool) →₀ ℕ) w) = m w - 1 := by simp
      omega
    have hmem : w ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
    have h1 : w.1 * m w ≤ ∑ x ∈ m.support, x.1 * m x :=
      Finset.single_le_sum (f := fun x => x.1 * m x) (fun x _ => Nat.zero_le _) hmem
    have : 2 * w.1 ≤ w.1 * m w := by nlinarith [Nat.zero_le w.1]
    omega
  · have hmw : m w ≠ 0 := by
      have : ((m - Finsupp.single v 1 : (ℕ × Bool) →₀ ℕ) w) = m w := by simp [Finsupp.single_apply, Ne.symm hwv]
      rw [this] at hwne; exact hwne
    have hv' : v ∈ m.support := Finsupp.mem_support_iff.mpr hmv
    have hw' : w ∈ m.support := Finsupp.mem_support_iff.mpr hmw
    have hpair : v.1 * m v + w.1 * m w ≤ ∑ x ∈ m.support, x.1 * m x := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ × Bool => x.1 * m x)
        (show ({v, w} : Finset (ℕ × Bool)) ⊆ m.support by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption) (fun x _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair (Ne.symm hwv)] at this
    have a1 : v.1 ≤ v.1 * m v := Nat.le_mul_of_pos_right _ (by omega)
    have a2 : w.1 ≤ w.1 * m w := Nat.le_mul_of_pos_right _ (by omega)
    omega

#print axioms pderiv_vars_order

end NlsGge.InfiniteVolume.Hierarchy
