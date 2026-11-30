import NlsGge.InfiniteVolume.Hierarchy.LocalizationBridge

/-! CP7 HI-14 (static): growth of jet polynomials.  (a) generic evaluation bound `‖eval val P‖ ≤ C R^d`;
(b) `jetDer P = ∑_{v ∈ vars P} ∂_vP · X(v.1+1, v.2)`, hence `jetDer` raises variable orders by at most one;
(c) the `b`-th spatial derivative of `x ↦ eval(jets u x) P` is `eval(jets u x)(jetDer^b P)`. -/
set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

theorem eval_bound {σ : Type*} (P : MvPolynomial σ ℂ) :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ (val : σ → ℂ) (R : ℝ), 1 ≤ R → (∀ v, ‖val v‖ ≤ R) →
      ‖eval val P‖ ≤ C * R ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, fun val R hR _ => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨C1, d1, hC1, h1⟩ := hP
    obtain ⟨C2, d2, hC2, h2⟩ := hQ
    refine ⟨C1 + C2, max d1 d2, by positivity, fun val R hR hv => ?_⟩
    rw [map_add]
    refine (norm_add_le _ _).trans ?_
    have a1 := h1 val R hR hv
    have a2 := h2 val R hR hv
    have b1 : R ^ d1 ≤ R ^ max d1 d2 := pow_le_pow_right₀ hR (le_max_left _ _)
    have b2 : R ^ d2 ≤ R ^ max d1 d2 := pow_le_pow_right₀ hR (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left b1 hC1, mul_le_mul_of_nonneg_left b2 hC2]
  | mul_X P i hP =>
    obtain ⟨C1, d1, hC1, h1⟩ := hP
    refine ⟨C1, d1 + 1, hC1, fun val R hR hv => ?_⟩
    rw [map_mul, eval_X, norm_mul]
    have a1 := h1 val R hR hv
    calc ‖eval val P‖ * ‖val i‖ ≤ (C1 * R ^ d1) * R :=
          mul_le_mul a1 (hv i) (norm_nonneg _) (by positivity)
      _ = C1 * R ^ (d1 + 1) := by ring

theorem jetDer_eq_sum (P : MvPolynomial (ℕ × Bool) ℂ) :
    jetDer P = ∑ v ∈ P.vars, pderiv v P * X (v.1 + 1, v.2) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : jetDer (C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]; exact jetDer.map_algebraMap a
    simp [this]
  | add P Q hP hQ =>
    have hsub : (P + Q).vars ⊆ P.vars ∪ Q.vars := MvPolynomial.vars_add_subset P Q
    rw [map_add, hP, hQ, Finset.sum_subset hsub (fun v _ hv => by rw [pderiv_eq_zero_of_notMem_vars hv]; simp)]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_subset Finset.subset_union_left (fun v _ hv => by
        rw [pderiv_eq_zero_of_notMem_vars hv]; simp)
    · exact Finset.sum_subset Finset.subset_union_right (fun v _ hv => by
        rw [pderiv_eq_zero_of_notMem_vars hv]; simp)
  | mul_X P i hP =>
    have hsub : (P * X i).vars ⊆ P.vars ∪ {i} := by
      refine (MvPolynomial.vars_mul P (X i)).trans ?_
      refine Finset.union_subset_union (subset_refl _) ?_
      simp [MvPolynomial.vars_X]
    rw [Finset.sum_subset hsub (fun v _ hv => by rw [pderiv_eq_zero_of_notMem_vars hv]; simp)]
    have h1 : ∀ v, pderiv v (P * X i) * X (v.1 + 1, v.2) =
        pderiv v P * X (v.1 + 1, v.2) * X i + P * (if v = i then X (i.1 + 1, i.2) else 0) := by
      intro v
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      simp only [pderiv_X]
      by_cases hv : v = i
      · subst hv; simp [Pi.single_apply]; ring
      · simp [hv, Pi.single_apply]; ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_ite_eq']
    have hP' : ∑ v ∈ P.vars ∪ {i}, pderiv v P * X (v.1 + 1, v.2) =
        ∑ v ∈ P.vars, pderiv v P * X (v.1 + 1, v.2) :=
      (Finset.sum_subset Finset.subset_union_left (fun v _ hv => by
        rw [pderiv_eq_zero_of_notMem_vars hv]; simp)).symm
    rw [hP', Derivation.leibniz, jetDer_X, hP]
    simp only [smul_eq_mul]
    simp
    ring

theorem vars_pderiv_subset (P : MvPolynomial (ℕ × Bool) ℂ) (v : ℕ × Bool) : (pderiv v P).vars ⊆ P.vars := by
  classical
  intro w hw
  rw [P.as_sum, map_sum] at hw
  obtain ⟨m, hm, hwm⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hw)
  rw [pderiv_monomial] at hwm
  have hr : P.coeff m * ((m v : ℕ) : ℂ) ≠ 0 := by
    intro h; rw [h] at hwm; simp at hwm
  rw [MvPolynomial.vars_monomial hr] at hwm
  rw [MvPolynomial.mem_vars]
  refine ⟨m, hm, ?_⟩
  have hne : ((m - Finsupp.single v 1 : (ℕ × Bool) →₀ ℕ) w) ≠ 0 := Finsupp.mem_support_iff.mp hwm
  rw [Finsupp.mem_support_iff]
  intro h0
  apply hne
  simp [h0]

theorem jetDer_vars_order {P : MvPolynomial (ℕ × Bool) ℂ} {k : ℕ} (h : ∀ w ∈ P.vars, w.1 ≤ k) :
    ∀ w ∈ (jetDer P).vars, w.1 ≤ k + 1 := by
  classical
  intro w hw
  rw [jetDer_eq_sum] at hw
  obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hw)
  have := (MvPolynomial.vars_mul _ _) hwv
  rcases Finset.mem_union.mp this with h1 | h1
  · exact (h w (vars_pderiv_subset P v h1)).trans (Nat.le_succ k)
  · have : w = (v.1 + 1, v.2) := by simpa [MvPolynomial.vars_X] using h1
    subst this
    exact Nat.succ_le_succ (h v hv)

theorem jetDer_iter_vars_order {P : MvPolynomial (ℕ × Bool) ℂ} {k : ℕ} (h : ∀ w ∈ P.vars, w.1 ≤ k) (b : ℕ) :
    ∀ w ∈ (jetDer^[b] P).vars, w.1 ≤ k + b := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    exact jetDer_vars_order ih

theorem iteratedDeriv_eval_jets {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (b : ℕ) :
    ∀ (P : MvPolynomial (ℕ × Bool) ℂ) (x : ℝ),
      iteratedDeriv b (fun y => eval (jets u (cf u) y) P) x = eval (jets u (cf u) x) (jetDer^[b] P) := by
  induction b with
  | zero => intro P x; simp
  | succ b ih =>
    intro P x
    have hd : deriv (fun y => eval (jets u (cf u) y) P) = fun y => eval (jets u (cf u) y) (jetDer P) :=
      funext fun y => (hasDerivAt_eval_jets u (cf u) hu (contDiff_cf hu) P y).deriv
    rw [iteratedDeriv_succ', hd, ih (jetDer P) x, Function.iterate_succ_apply]

theorem eval_bound_order (P : MvPolynomial (ℕ × Bool) ℂ) (k : ℕ) (hk : ∀ w ∈ P.vars, w.1 ≤ k) :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ (val : ℕ × Bool → ℂ) (R : ℝ), 1 ≤ R → (∀ v, v.1 ≤ k → ‖val v‖ ≤ R) →
      ‖eval val P‖ ≤ C * R ^ d := by
  classical
  obtain ⟨C, d, hC, h⟩ := eval_bound P
  refine ⟨C, d, hC, fun val R hR hv => ?_⟩
  set val' : ℕ × Bool → ℂ := fun v => if v.1 ≤ k then val v else 0 with hval'
  have hb : ∀ v, ‖val' v‖ ≤ R := by
    intro v
    by_cases hvk : v.1 ≤ k
    · simp only [hval', hvk, if_true]; exact hv v hvk
    · simp only [hval', hvk, if_false, norm_zero]; linarith
  have heq : eval val P = eval val' P := by
    show eval₂ (RingHom.id ℂ) val P = eval₂ (RingHom.id ℂ) val' P
    refine MvPolynomial.eval₂_congr _ _ _ ?_
    intro i c hi hc
    have hmem : i ∈ P.vars := (MvPolynomial.mem_vars i).mpr ⟨c, MvPolynomial.mem_support_iff.mpr hc, hi⟩
    simp [hval', hk i hmem]
  rw [heq]
  exact h val' R hR hb

#print axioms eval_bound_order
#print axioms iteratedDeriv_eval_jets

theorem coefCLM_eq (a b : ℂ) : coefCLM a b = a • coefCLM 1 0 + b • coefCLM 0 1 := by
  ext z
  simp [coefCLM_apply]

theorem coefCLM_norm_le (a b : ℂ) : ‖coefCLM a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [coefCLM_apply]
  calc ‖a * z + b * conj z‖ ≤ ‖a * z‖ + ‖b * conj z‖ := norm_add_le _ _
    _ = (‖a‖ + ‖b‖) * ‖z‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]; ring

theorem norm_coefCLM_unit : ‖coefCLM 1 0‖ ≤ 1 ∧ ‖coefCLM 0 1‖ ≤ 1 := by
  constructor
  · simpa using coefCLM_norm_le 1 0
  · simpa using coefCLM_norm_le 0 1

/-- **Derivative bound for the linearization coefficients**: `C_ν^{(b)} = O(R^d)` when all jets of order `≤ 3j−3` of
`u` are bounded by `R ≥ 1` (`ν ≤ 2j−2`, `b ≤ j−1`).  `C, d` depend only on `j` (through `N`). -/
theorem linCoef_deriv_bound (j : ℕ) {N : MvPolynomial (ℕ × Bool) ℂ} (hN : NonlinSupport j N) :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ R : ℝ, 1 ≤ R →
      (∀ x, ∀ v : ℕ × Bool, v.1 ≤ 3 * j - 3 → ‖jets u (cf u) x v‖ ≤ R) →
      ∀ ν, ν + 2 ≤ 2 * j → ∀ b, b ≤ j - 1 → ∀ x, ‖iteratedDeriv b (linCoef N u ν) x‖ ≤ C * R ^ d := by
  classical
  have hex : ∀ i : ℕ × ℕ × Bool, ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧
      (i.1 + 2 ≤ 2 * j → i.2.1 ≤ j - 1 → ∀ (val : ℕ × Bool → ℂ) (R : ℝ), 1 ≤ R →
        (∀ v : ℕ × Bool, v.1 ≤ 3 * j - 3 → ‖val v‖ ≤ R) →
        ‖eval val (jetDer^[i.2.1] (pderiv (i.1, i.2.2) N))‖ ≤ C * R ^ d) := by
    intro i
    by_cases h : i.1 + 2 ≤ 2 * j ∧ i.2.1 ≤ j - 1
    · have hv0 : ∀ w ∈ (pderiv (i.1, i.2.2) N).vars, w.1 ≤ 2 * j - 2 := fun w hw => by
        have := pderiv_vars_order hN (i.1, i.2.2) hw
        simp only at this
        omega
      have hv := jetDer_iter_vars_order hv0 i.2.1
      obtain ⟨C, d, hC, hb⟩ := eval_bound_order (jetDer^[i.2.1] (pderiv (i.1, i.2.2) N)) (3 * j - 3)
        (fun w hw => (hv w hw).trans (by omega))
      exact ⟨C, d, hC, fun _ _ => hb⟩
    · exact ⟨0, 0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose C d hC hbd using hex
  set T : Finset (ℕ × ℕ × Bool) := Finset.range (2 * j - 1) ×ˢ Finset.range j ×ˢ Finset.univ with hT
  set Ct : ℝ := ∑ i ∈ T, C i with hCt
  set dt : ℕ := T.sup d with hdt
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun i _ => hC i
  refine ⟨2 * Ct, dt, by positivity, fun u hu R hR hjets ν hν b hb x => ?_⟩
  have hpoly : ∀ fl : Bool, ‖eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, fl) N))‖ ≤ Ct * R ^ dt := by
    intro fl
    have hi : (ν, b, fl) ∈ T := by
      simp only [hT, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
      omega
    have h1 := hbd (ν, b, fl) hν hb (jets u (cf u) x) R hR (fun v hv => hjets x v hv)
    have h2 : C (ν, b, fl) ≤ Ct := Finset.single_le_sum (f := C) (fun i _ => hC i) hi
    have h3 : R ^ d (ν, b, fl) ≤ R ^ dt := pow_le_pow_right₀ hR (Finset.le_sup hi)
    calc _ ≤ C (ν, b, fl) * R ^ d (ν, b, fl) := h1
      _ ≤ Ct * R ^ dt := mul_le_mul h2 h3 (by positivity) hCt0
  have hsm : ∀ fl : Bool, ContDiff ℝ ∞ (fun y => eval (jets u (cf u) y) (pderiv (ν, fl) N)) :=
    fun fl => contDiff_eval_jets hu _
  have hcoef : linCoef N u ν = fun y =>
      (Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) • coefCLM 1 0 +
      (Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) • coefCLM 0 1 := by
    funext y; rw [linCoef, coefCLM_eq]
  have hA : ContDiff ℝ ∞ (fun y => Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) :=
    contDiff_const.mul (hsm false)
  have hB : ContDiff ℝ ∞ (fun y => Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) :=
    contDiff_const.mul (hsm true)
  have hdA : iteratedDeriv b (fun y => Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) x =
      Complex.I * eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, false) N)) := by
    rw [iteratedDeriv_const_mul _ ((hsm false).contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedDeriv_eval_jets hu]
  have hdB : iteratedDeriv b (fun y => Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) x =
      Complex.I * eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, true) N)) := by
    rw [iteratedDeriv_const_mul _ ((hsm true).contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedDeriv_eval_jets hu]
  rw [hcoef]
  have hsplit : iteratedDeriv b (fun y =>
      (Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) • coefCLM 1 0 +
      (Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) • coefCLM 0 1) x =
      (iteratedDeriv b (fun y => Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) x) • coefCLM 1 0 +
      (iteratedDeriv b (fun y => Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) x) • coefCLM 0 1 := by
    rw [show (fun y => (Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) • coefCLM 1 0 +
        (Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) • coefCLM 0 1) =
        (fun y => (Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) • coefCLM 1 0) +
        (fun y => (Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) • coefCLM 0 1) from rfl]
    rw [iteratedDeriv_add
      ((hA.smul_const (coefCLM 1 0)).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hB.smul_const (coefCLM 0 1)).contDiffAt.of_le (by exact_mod_cast le_top))]
    rw [iteratedDeriv_smul_const (hA.contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedDeriv_smul_const (hB.contDiffAt.of_le (by exact_mod_cast le_top))]
  rw [hsplit, hdA, hdB]
  obtain ⟨n1, n2⟩ := norm_coefCLM_unit
  have e1 : ‖(Complex.I * eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, false) N))) • coefCLM 1 0‖ ≤ Ct * R ^ dt := by
    calc _ ≤ ‖Complex.I * eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, false) N))‖ * ‖coefCLM 1 0‖ :=
          norm_smul_le _ _
      _ ≤ ‖eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, false) N))‖ * 1 := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact mul_le_mul_of_nonneg_left n1 (norm_nonneg _)
      _ ≤ Ct * R ^ dt := by rw [mul_one]; exact hpoly false
  have e2 : ‖(Complex.I * eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, true) N))) • coefCLM 0 1‖ ≤ Ct * R ^ dt := by
    calc _ ≤ ‖Complex.I * eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, true) N))‖ * ‖coefCLM 0 1‖ :=
          norm_smul_le _ _
      _ ≤ ‖eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, true) N))‖ * 1 := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact mul_le_mul_of_nonneg_left n2 (norm_nonneg _)
      _ ≤ Ct * R ^ dt := by rw [mul_one]; exact hpoly true
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * Ct * R ^ dt := by linarith

#print axioms linCoef_deriv_bound

end NlsGge.InfiniteVolume.Hierarchy
