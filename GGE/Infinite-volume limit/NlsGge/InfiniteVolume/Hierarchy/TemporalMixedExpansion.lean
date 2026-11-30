import NlsGge.InfiniteVolume.Hierarchy.TemporalSeriesIdentity
import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergyEstimates
import NlsGge.InfiniteVolume.Hierarchy.TemporalJetBounds
import NlsGge.InfiniteVolume.Hierarchy.TemporalMixedRegularity

/-! ===== Round 92 (hard-chain): the HI-09 mixed expansion and the exact `mixedTemporalEstimateStatement`.
Source proof:HI-09 (finite expression under successive coordinate derivatives): every mixed time derivative of the
coefficient function is a finite sum `Σ C(u,ū,…) p(m) F_{n+ℓ, m+s}` with `ℓ ≤ Σ 2jα_j` and `deg p ≤ |α|`, the
coefficients being fixed jet polynomials (independent of `n, m, u`).  A derivative hitting a coefficient is the
polynomial time derivation `timeJetDer`; a derivative hitting `F` is the first HI-09 assertion (proved, all integer
grades).  Then the frozen `finite_family_jet_grade_bound` and `finite_shift_estimate` give the estimate. -/

set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy.HI09Series
open NlsGge.InfiniteVolume.Hierarchy NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
open NlsGge.InfiniteVolume.Hierarchy.CP7HI09Probe

/-! ### smoothness of jet evaluations along joint solutions -/

theorem contDiff_eval_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ × Bool → E → ℂ) (hg : ∀ v, ContDiff ℝ ∞ (g v)) (P : MvPolynomial (ℕ × Bool) ℂ) :
    ContDiff ℝ ∞ (fun z => MvPolynomial.eval (fun v => g v z) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P v hP => simp only [map_mul, MvPolynomial.eval_X]; exact hP.mul (hg v)

theorem contDiff_evalJets {S : Finset ℕ} {u : (S → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (S → ℝ) × ℝ => u z.1 z.2)) (x : ℝ) (P : JetPoly) :
    ContDiff ℝ ∞ (fun τ => MvPolynomial.eval (jets (u τ) (cf (u τ)) x) P) := by
  have hsl : ∀ τ, ContDiff ℝ ∞ (u τ) := fun τ => hu.comp (contDiff_const.prodMk contDiff_id)
  have hjet : ∀ a, ContDiff ℝ ∞ (fun τ => iteratedDeriv a (u τ) x) := fun a =>
    (contDiff_spatial_jet hu a).comp (contDiff_id.prodMk contDiff_const)
  refine contDiff_eval_family (fun v τ => jets (u τ) (cf (u τ)) x v) (fun v => ?_) P
  rcases v with ⟨a, b⟩
  cases b
  · simpa only [jets, Bool.false_eq_true, if_false] using hjet a
  · have e : (fun τ => jets (u τ) (cf (u τ)) x (a, true)) = fun τ => conj (iteratedDeriv a (u τ) x) := by
      funext τ
      simp only [jets, if_true]
      exact congrFun (iteratedDeriv_conj _ (hsl τ) a) x
    rw [e]
    exact Complex.conjCLE.contDiff.comp (hjet a)

/-- the zero-extended coefficient as a jet polynomial -/
def coefPoly (N : ℕ) (M : ℤ) : JetPoly :=
  if 0 ≤ M then C (((-Complex.I) ^ N)⁻¹) * PowerSeries.coeff (N + 1) (ricS false (-1) ^ M.toNat) else 0

theorem coefficient_eq_eval {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (N : ℕ) (M : ℤ) (x : ℝ) :
    coefficient N M v x = MvPolynomial.eval (jets v (cf v) x) (coefPoly N M) := by
  unfold coefPoly
  split_ifs with hM
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, M = (p : ℤ) := ⟨M.toNat, (Int.toNat_of_nonneg hM).symm⟩
    rw [map_mul, MvPolynomial.eval_C, Int.toNat_natCast, eval_coeff_ricS_pow, coeff_evaluatedRiccati_pow_nat hv,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)), one_mul]
  · rw [map_zero]
    exact coefficient_of_nonpos N M (by omega) v x

theorem isSolution_line {S : Finset ℕ} {u : (S → ℝ) → ℝ → ℂ} (hu : IsJointSolution S u) (j : S)
    (τ : S → ℝ) : IsSolution j.val (fun s => u (Function.update τ j s)) := by
  refine ⟨?_, fun s y => ?_⟩
  · exact hu.1.comp (((contDiff_update ∞ τ j).comp contDiff_fst).prodMk contDiff_snd)
  · have h := hu.2 j (Function.update τ j s) y
    simpa only [Function.update_idem, Function.update_self] using h

/-- the first HI-09 assertion along a coordinate-update curve, as a genuine derivative -/
theorem hasDerivAt_coefficient_update {S : Finset ℕ} {u : (S → ℝ) → ℝ → ℂ} (hu : IsJointSolution S u)
    (j : S) (τ : S → ℝ) (N : ℕ) (M : ℤ) (x : ℝ) :
    HasDerivAt (fun s => coefficient N M (u (Function.update τ j s)) x)
      ((M : ℂ) * ∑ ℓ ∈ Finset.range (2 * j.val + 1),
          (-Complex.I) ^ ℓ *
            (matrixCoefficient j.val ℓ (u τ) x 1 0 * coefficient (N + ℓ) (M - 1) (u τ) x -
              2 * matrixCoefficient j.val ℓ (u τ) x 0 0 * coefficient (N + ℓ) M (u τ) x -
              matrixCoefficient j.val ℓ (u τ) x 0 1 * coefficient (N + ℓ) (M + 1) (u τ) x)) (τ j) := by
  have hid := temporalIdentity_of_positiveGrades positiveGradeTemporalIdentity_holds j.val _
    (isSolution_line hu j τ) N M (τ j) x
  simp only [Function.update_eq_self] at hid
  have hsl : ∀ σ, ContDiff ℝ ∞ (u σ) := fun σ => hu.1.comp (contDiff_const.prodMk contDiff_id)
  have hfun : (fun s => coefficient N M (u (Function.update τ j s)) x) =
      fun s => MvPolynomial.eval (jets (u (Function.update τ j s)) (cf (u (Function.update τ j s))) x)
        (coefPoly N M) := funext fun s => coefficient_eq_eval (hsl _) N M x
  have hdiff : DifferentiableAt ℝ (fun s => coefficient N M (u (Function.update τ j s)) x) (τ j) := by
    rw [hfun]
    exact ((contDiff_evalJets hu.1 x (coefPoly N M)).comp (contDiff_update ∞ τ j)).differentiable
      (by simp) (τ j)
  rw [← hid]
  exact hdiff.hasDerivAt

/-! ### finite expansions -/

/-- a term `eval(P) · p(m) · F_{n+o, m+sh}` -/
abbrev Term := JetPoly × Polynomial ℂ × ℕ × ℤ

def termVal {S : Finset ℕ} (u : (S → ℝ) → ℝ → ℂ) (n : ℕ) (m : ℤ) (x : ℝ) (τ : S → ℝ) (T : Term) : ℂ :=
  MvPolynomial.eval (jets (u τ) (cf (u τ)) x) T.1 * T.2.1.eval (m : ℂ) *
    coefficient (n + T.2.2.1) (m + T.2.2.2) (u τ) x

def expVal {S : Finset ℕ} (L : List Term) (u : (S → ℝ) → ℝ → ℂ) (n : ℕ) (m : ℤ) (x : ℝ) (τ : S → ℝ) : ℂ :=
  (L.map (termVal u n m x τ)).sum

/-- the three terms produced when a `t_j`-derivative hits `F` (one `ζ`-power `ℓ`) -/
def stepL (j ℓ : ℕ) (T : Term) : List Term :=
  [(T.1 * C ((-Complex.I) ^ ℓ * kapT j (2 * j - ℓ)) * (pABC (2 * j - ℓ)).2.2,
      T.2.1 * (Polynomial.X + Polynomial.C ((T.2.2.2 : ℤ) : ℂ)), T.2.2.1 + ℓ, T.2.2.2 - 1),
    (T.1 * C (-2 * ((-Complex.I) ^ ℓ * kapT j (2 * j - ℓ))) * (pABC (2 * j - ℓ)).1,
      T.2.1 * (Polynomial.X + Polynomial.C ((T.2.2.2 : ℤ) : ℂ)), T.2.2.1 + ℓ, T.2.2.2),
    (T.1 * C (-((-Complex.I) ^ ℓ * kapT j (2 * j - ℓ))) * (pABC (2 * j - ℓ)).2.1,
      T.2.1 * (Polynomial.X + Polynomial.C ((T.2.2.2 : ℤ) : ℂ)), T.2.2.1 + ℓ, T.2.2.2 + 1)]

/-- one `t_j`-derivative of one term -/
def step (j : ℕ) (T : Term) : List Term :=
  (timeJetDer j T.1, T.2.1, T.2.2.1, T.2.2.2) :: (List.range (2 * j + 1)).flatMap (fun ℓ => stepL j ℓ T)

theorem sum_flatMap_range {β : Type*} (N : ℕ) (f : ℕ → List β) (φ : β → ℂ) :
    (((List.range N).flatMap f).map φ).sum = ∑ ℓ ∈ Finset.range N, ((f ℓ).map φ).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem hasDerivAt_termVal {S : Finset ℕ} {u : (S → ℝ) → ℝ → ℂ} (hu : IsJointSolution S u)
    (j : S) (τ : S → ℝ) (n : ℕ) (m : ℤ) (x : ℝ) (T : Term) :
    HasDerivAt (fun s => termVal u n m x (Function.update τ j s) T)
      (((step j.val T).map (termVal u n m x τ)).sum) (τ j) := by
  have hsl : ContDiff ℝ ∞ (u τ) := hu.1.comp (contDiff_const.prodMk contDiff_id)
  have hE := hasDerivAt_update_eval_jetPoly hu j T.1 τ x
  have hC := hasDerivAt_coefficient_update hu j τ (n + T.2.2.1) (m + T.2.2.2) x
  have h0 := (hE.mul_const (T.2.1.eval (m : ℂ))).mul hC
  simp only [Function.update_eq_self] at h0
  have h : HasDerivAt (fun s => termVal u n m x (Function.update τ j s) T)
      (MvPolynomial.eval (jets (u τ) (cf (u τ)) x) (timeJetDer j.val T.1) * T.2.1.eval (m : ℂ) *
          coefficient (n + T.2.2.1) (m + T.2.2.2) (u τ) x +
        MvPolynomial.eval (jets (u τ) (cf (u τ)) x) T.1 * T.2.1.eval (m : ℂ) *
          (((m + T.2.2.2 : ℤ) : ℂ) * ∑ ℓ ∈ Finset.range (2 * j.val + 1),
            (-Complex.I) ^ ℓ *
              (matrixCoefficient j.val ℓ (u τ) x 1 0 * coefficient (n + T.2.2.1 + ℓ) (m + T.2.2.2 - 1) (u τ) x -
                2 * matrixCoefficient j.val ℓ (u τ) x 0 0 * coefficient (n + T.2.2.1 + ℓ) (m + T.2.2.2) (u τ) x -
                matrixCoefficient j.val ℓ (u τ) x 0 1 *
                  coefficient (n + T.2.2.1 + ℓ) (m + T.2.2.2 + 1) (u τ) x))) (τ j) :=
    h0
  convert h using 1
  rw [step, List.map_cons, List.sum_cons, sum_flatMap_range, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓ' : ℓ ≤ 2 * j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  obtain ⟨h10, h00, h01⟩ := matrixCoefficient_entries hℓ' hsl x
  rw [h10, h00, h01]
  have i1 : n + (T.2.2.1 + ℓ) = n + T.2.2.1 + ℓ := (Nat.add_assoc _ _ _).symm
  have i2 : m + (T.2.2.2 - 1) = m + T.2.2.2 - 1 := by ring
  have i3 : m + (T.2.2.2 + 1) = m + T.2.2.2 + 1 := by ring
  simp only [stepL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal, i1, i2, i3,
    map_mul, map_neg, MvPolynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  push_cast
  ring

theorem differentiable_termVal {S : Finset ℕ} {u : (S → ℝ) → ℝ → ℂ} (hu : IsJointSolution S u)
    (n : ℕ) (m : ℤ) (x : ℝ) (T : Term) : Differentiable ℝ (fun τ => termVal u n m x τ T) := by
  have hsl : ∀ σ, ContDiff ℝ ∞ (u σ) := fun σ => hu.1.comp (contDiff_const.prodMk contDiff_id)
  have e : (fun τ => termVal u n m x τ T) = fun τ => MvPolynomial.eval (jets (u τ) (cf (u τ)) x)
      (T.1 * C (T.2.1.eval (m : ℂ)) * coefPoly (n + T.2.2.1) (m + T.2.2.2)) := by
    funext τ
    rw [termVal, coefficient_eq_eval (hsl τ), map_mul, map_mul, MvPolynomial.eval_C]
  rw [e]
  exact (contDiff_evalJets hu.1 x _).differentiable (by simp)

theorem differentiable_expVal {S : Finset ℕ} {u : (S → ℝ) → ℝ → ℂ} (hu : IsJointSolution S u)
    (L : List Term) (n : ℕ) (m : ℤ) (x : ℝ) : Differentiable ℝ (fun τ => expVal L u n m x τ) := by
  induction L with
  | nil => simp only [expVal, List.map_nil, List.sum_nil]; exact differentiable_const 0
  | cons T L ih =>
    simp only [expVal, List.map_cons, List.sum_cons] at ih ⊢
    exact (differentiable_termVal hu n m x T).add ih

theorem hasDerivAt_expVal_update {S : Finset ℕ} {u : (S → ℝ) → ℝ → ℂ} (hu : IsJointSolution S u)
    (j : S) (τ : S → ℝ) (L : List Term) (n : ℕ) (m : ℤ) (x : ℝ) :
    HasDerivAt (fun s => expVal L u n m x (Function.update τ j s))
      (expVal (L.flatMap (step j.val)) u n m x τ) (τ j) := by
  induction L with
  | nil => simp only [expVal, List.map_nil, List.sum_nil, List.flatMap_nil]; exact hasDerivAt_const _ _
  | cons T L ih =>
    simp only [expVal, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢
    exact (hasDerivAt_termVal hu j τ n m x T).add ih

theorem timeDerivative_expVal {S : Finset ℕ} {u : (S → ℝ) → ℝ → ℂ} (hu : IsJointSolution S u)
    (j : S) (L : List Term) (n : ℕ) (m : ℤ) (x : ℝ) :
    timeDerivative j (fun τ => expVal L u n m x τ) = fun τ => expVal (L.flatMap (step j.val)) u n m x τ := by
  funext τ
  rw [timeDerivative_eq_deriv_update (differentiable_expVal hu L n m x) j τ]
  exact (hasDerivAt_expVal_update hu j τ L n m x).deriv

/-! ### bounds on the shifts and grade degrees -/

def Bnd (B D : ℕ) (L : List Term) : Prop := ∀ T ∈ L, T.2.2.1 ≤ B ∧ T.2.1.natDegree ≤ D

theorem Bnd_step (j B D : ℕ) (L : List Term) (h : Bnd B D L) :
    Bnd (B + 2 * j) (D + 1) (L.flatMap (step j)) := by
  intro T' hT'
  obtain ⟨T, hT, hmem⟩ := List.mem_flatMap.mp hT'
  obtain ⟨hB, hD⟩ := h T hT
  rcases List.mem_cons.mp hmem with h0 | h1
  · subst h0
    exact ⟨by simp only; omega, by simp only; omega⟩
  · obtain ⟨ℓ, hℓ, hmem2⟩ := List.mem_flatMap.mp h1
    have hℓ' : ℓ ≤ 2 * j := Nat.lt_succ_iff.mp (List.mem_range.mp hℓ)
    have hdeg := grade_polynomial_step_degree T.2.1 T.2.2.2 D hD
    simp only [stepL, List.mem_cons, List.not_mem_nil, or_false] at hmem2
    rcases hmem2 with e | e | e <;> subst e <;> exact ⟨by simp only; omega, by simp only; omega⟩

/-- iterating one coordinate derivative -/
theorem iterate_timeDerivative_expVal {S : Finset ℕ} {u : (S → ℝ) → ℝ → ℂ} (hu : IsJointSolution S u)
    (j : S) (r : ℕ) (L : List Term) (n : ℕ) (m : ℤ) (x : ℝ) :
    ((timeDerivative j)^[r]) (fun τ => expVal L u n m x τ) =
      fun τ => expVal ((fun L' => L'.flatMap (step j.val))^[r] L) u n m x τ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, timeDerivative_expVal hu, Function.iterate_succ_apply']

theorem Bnd_iterate (j r B D : ℕ) (L : List Term) (h : Bnd B D L) :
    Bnd (B + 2 * j * r) (D + r) ((fun L' => L'.flatMap (step j))^[r] L) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have := Bnd_step j _ _ _ ih
    have e1 : B + 2 * j * r + 2 * j = B + 2 * j * (r + 1) := by ring
    have e2 : D + r + 1 = D + (r + 1) := by ring
    rw [e1, e2] at this
    exact this

/-- the order-zero expansion -/
def baseL : List Term := [(1, 1, 0, 0)]

theorem expVal_baseL {S : Finset ℕ} (u : (S → ℝ) → ℝ → ℂ) (n : ℕ) (m : ℤ) (x : ℝ) (τ : S → ℝ) :
    expVal baseL u n m x τ = coefficient n m (u τ) x := by
  simp [expVal, baseL, termVal]

theorem fold_expansion {S : Finset ℕ} (α : S → ℕ) (l : List S) :
    ∃ L : List Term, Bnd ((l.map fun j => 2 * j.val * α j).sum) ((l.map α).sum) L ∧
      ∀ (u : (S → ℝ) → ℝ → ℂ), IsJointSolution S u → ∀ (n : ℕ) (m : ℤ) (x : ℝ),
        l.foldr (fun j h => ((timeDerivative j)^[α j]) h) (fun τ => coefficient n m (u τ) x) =
          fun τ => expVal L u n m x τ := by
  induction l with
  | nil =>
    refine ⟨baseL, ?_, fun u _ n m x => ?_⟩
    · intro T hT
      simp only [baseL, List.mem_singleton] at hT
      subst hT
      simp
    · funext τ
      simp only [List.foldr_nil, expVal_baseL]
  | cons j l ih =>
    obtain ⟨L, hB, hL⟩ := ih
    refine ⟨(fun L' => L'.flatMap (step j.val))^[α j] L, ?_, fun u hu n m x => ?_⟩
    · have h := Bnd_iterate j.val (α j) _ _ L hB
      have e1 : (l.map fun j => 2 * j.val * α j).sum + 2 * j.val * α j =
          ((j :: l).map fun j => 2 * j.val * α j).sum := by
        simp only [List.map_cons, List.sum_cons]; ring
      have e2 : (l.map α).sum + α j = ((j :: l).map α).sum := by
        simp only [List.map_cons, List.sum_cons]; ring
      rw [e1, e2] at h
      exact h
    · rw [List.foldr_cons, hL u hu n m x, iterate_timeDerivative_expVal hu]

/-- **the mixed expansion** -/
theorem mixed_expansion (S : Finset ℕ) (α : S → ℕ) :
    ∃ L : List Term, Bnd (∑ j : S, 2 * (j : ℕ) * α j) (∑ j : S, α j) L ∧
      ∀ (u : (S → ℝ) → ℝ → ℂ), IsJointSolution S u → ∀ (n : ℕ) (m : ℤ) (x : ℝ),
        mixedTimeDerivative α (fun τ => coefficient n m (u τ) x) = fun τ => expVal L u n m x τ := by
  classical
  set l := (Finset.univ : Finset S).sort (fun a b => (a : ℕ) ≤ (b : ℕ)) with hl
  obtain ⟨L, hB, hL⟩ := fold_expansion α l
  have hnd : l.Nodup := Finset.sort_nodup _ _
  have hsum : ∀ f : S → ℕ, (l.map f).sum = ∑ j : S, f j := by
    intro f
    rw [← List.sum_toFinset f hnd, hl, Finset.sort_toFinset]
  refine ⟨L, ?_, fun u hu n m x => ?_⟩
  · rw [← hsum, ← hsum]; exact hB
  · exact hL u hu n m x

/-! ### the estimate -/

theorem list_sum_eq_range {β : Type*} (L : List β) (d : β) (φ : β → ℂ) :
    (L.map φ).sum = ∑ i ∈ Finset.range L.length, φ (L.getD i d) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- **the second HI-09 assertion** (exact approved `mixedTemporalEstimateStatement`) -/
theorem mixedTemporalEstimate_holds : mixedTemporalEstimateStatement := by
  intro S α
  classical
  obtain ⟨L, hB, hL⟩ := mixed_expansion S α
  set J := ∑ j : S, 2 * (j : ℕ) * α j with hJ
  set r := ∑ j : S, α j with hr
  let s := Finset.range L.length
  let T0 : Term := (0, 0, 0, 0)
  let P : ℕ → JetPoly := fun i => (L.getD i T0).1
  let p : ℕ → Polynomial ℂ := fun i => (L.getD i T0).2.1
  let o : ℕ → ℕ := fun i => (L.getD i T0).2.2.1
  let sh : ℕ → ℤ := fun i => (L.getD i T0).2.2.2
  have hmemL : ∀ i ∈ s, L.getD i T0 ∈ L := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hi)]
    exact List.getElem_mem _
  have hp : ∀ i ∈ s, (p i).natDegree ≤ r := fun i hi => (hB _ (hmemL i hi)).2
  have ho : ∀ i ∈ s, o i ≤ J := fun i hi => (hB _ (hmemL i hi)).1
  obtain ⟨A, M, C, hC, hbound⟩ := finite_family_jet_grade_bound s P p r hp
  refine ⟨A, 2 * M, ((s.card : ℝ) * C) ^ 2, by positivity, fun u hu n t x => ?_⟩
  have hsl : ContDiff ℝ ∞ (u t) := hu.1.comp (contDiff_const.prodMk contDiff_id)
  set Jt : ℝ := 1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a (u t) x‖ with hJt
  have hval : ∀ m : ℤ, mixedTimeDerivative α (fun τ => coefficient n m (u τ) x) t =
      ∑ i ∈ s, (MvPolynomial.eval (jets (u t) (cf (u t)) x) (P i) * (p i).eval (m : ℂ)) *
        coefficient (n + o i) (m + sh i) (u t) x := by
    intro m
    rw [hL u hu n m x]
    simp only [expVal]
    rw [list_sum_eq_range L T0]
    rfl
  have hest := finite_shift_estimate s sh o
    (fun i m => MvPolynomial.eval (jets (u t) (cf (u t)) x) (P i) * (p i).eval (m : ℂ)) n J r
    (C * Jt ^ M) ho (fun i hi m hm => by
      have hm' := Finset.mem_Icc.mp hm
      have h := hbound (u t) hsl n m.toNat (by omega) x i hi
      have e : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by
        have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [e] at h
      exact h) (u t) x
  have hlhs : (∑ m ∈ Finset.Icc 1 (n + 1),
      ‖mixedTimeDerivative α (fun s => coefficient n (m : ℤ) (u s) x) t‖ ^ 2) =
      ∑ m ∈ Finset.Icc (1 : ℤ) ((n : ℤ) + 1),
        ‖∑ i ∈ s, (MvPolynomial.eval (jets (u t) (cf (u t)) x) (P i) * (p i).eval (m : ℂ)) *
          coefficient (n + o i) (m + sh i) (u t) x‖ ^ 2 := by
    refine Finset.sum_nbij' (fun m : ℕ => (m : ℤ)) (fun m : ℤ => m.toNat) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      omega
    · intro m _
      simp
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact Int.toNat_of_nonneg (by omega)
    · intro m _
      rw [hval]
  rw [hlhs]
  refine hest.trans (le_of_eq ?_)
  ring

end NlsGge.InfiniteVolume.Hierarchy.HI09Series
