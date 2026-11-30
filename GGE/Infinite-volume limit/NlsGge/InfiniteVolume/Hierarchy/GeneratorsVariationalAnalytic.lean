import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalLocal
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalDelta
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalReal
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsJetPrincipal

/-!
# IN-HIERARCHY-GENERATOR clause (1), step V6: evaluation, differentiation under the integral,
# integration by parts, and the variational normalization

Evaluates the polynomial identity `var_identity_coeff` on the jets of `u + εφ` (`δq ↦ φ`,
`δr ↦ \bar φ`), differentiates under `∫_a^b` (dominated, joint continuity on a compact set), and
removes the total derivative by the fundamental theorem of calculus, using that every jet of `φ`
vanishes at `a, b ∉ tsupport φ`.  With V1 (`localCharge_eq_riccati_add_const`) this is clause (1).
-/

set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

open NlsGge.Hierarchy.Positive

/-- the conjugate field -/
abbrev cf (f : ℝ → ℂ) : ℝ → ℂ := fun y => conj (f y)

theorem contDiff_cf {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (cf f) :=
  Complex.conjCLE.contDiff.comp hf

theorem contDiffAt_nat {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) : ContDiffAt ℝ k f x :=
  (hf.of_le (by exact_mod_cast le_top)).contDiffAt

theorem continuous_jets {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (w : ℕ × Bool) :
    Continuous (fun x => jets f (cf f) x w) := by
  rcases w with ⟨k, b⟩
  cases b
  · simp only [jets, Bool.false_eq_true, ↓reduceIte]
    exact hf.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  · simp only [jets, ↓reduceIte]
    exact (contDiff_cf hf).continuous_iteratedDeriv k (by exact_mod_cast le_top)

theorem jets_swap {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (x : ℝ) (v : ℕ × Bool) :
    jets f (cf f) x (v.1, !v.2) = conj (jets f (cf f) x v) := by
  rcases v with ⟨k, b⟩
  have h := congrFun (iteratedDeriv_conj f hf k) x
  cases b
  · simp only [jets, Bool.not_false, ↓reduceIte, Bool.false_eq_true]; exact h
  · simp only [jets, Bool.not_true, ↓reduceIte, Bool.false_eq_true]; rw [h, Complex.conj_conj]

/-! ## the Riccati density as a jet polynomial -/

theorem eval_kap_false (f : ℝ → ℂ) (x : ℝ) (P : NlsGge.HierarchyRiccati.Core.Poly) :
    eval (jets f (cf f) x) (kap false P) =
      NlsGge.HierarchyRiccati.Core.riccatiJetEvaluation f x P := by
  unfold NlsGge.HierarchyRiccati.Core.riccatiJetEvaluation
  induction P using MvPolynomial.induction_on with
  | C a => simp [kap]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | mul_X P v hP =>
    rw [map_mul, map_mul, hP, map_mul, kap_X, eval_X, NlsGge.HierarchyRiccati.Core.polynomialEvaluation_X]
    rcases v with ⟨b, n⟩
    cases b
    · simp [jets, NlsGge.HierarchyRiccati.Core.riccatiJetFunction]
    · simp [jets, NlsGge.HierarchyRiccati.Core.riccatiJetFunction, cf]

theorem kap_p_eq (n : ℕ) :
    kap false (NlsGge.HierarchyRiccati.Core.p n) = C ((2 * Complex.I) ^ n) * PowerSeries.coeff n Ys := by
  rw [Ys, coeff_ricS, ← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ two_I_ne, one_pow, map_one,
    one_mul]

/-- the Riccati charge integrand `(-1)^{j+1} q p_{2j+1} = κ q Y_{2j+1}` -/
def Fc (j : ℕ) : JetPoly :=
  C ((-1 : ℂ) ^ (j + 1) * (2 * Complex.I) ^ (2 * j + 1)) * (X (0, false) * PowerSeries.coeff (2 * j + 1) Ys)

theorem riccatiDensity_eq_eval (j : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    riccatiDensity j f x = (eval (jets f (cf f) x) (Fc j)).re := by
  rw [riccatiDensity, riccatiCoefficient, ← eval_kap_false, kap_p_eq, Fc]
  congr 1
  simp only [map_mul, eval_C, eval_X, jets, iteratedDeriv_zero, Bool.false_eq_true, ↓reduceIte]
  ring

/-! ## the varied valuation -/

/-- jets of `u + εφ` (`(k,b,false)`) and of the variation `φ` (`(k,b,true)`) -/
def Vv (u φ : ℝ → ℂ) (ε x : ℝ) : ℕ × Bool × Bool → ℂ := fun v =>
  if v.2.2 then jets φ (cf φ) x (v.1, v.2.1)
  else jets u (cf u) x (v.1, v.2.1) + (ε : ℂ) * jets φ (cf φ) x (v.1, v.2.1)

theorem jets_vary {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (ε x : ℝ)
    (w : ℕ × Bool) :
    jets (vary u φ ε) (cf (vary u φ ε)) x w = jets u (cf u) x w + (ε : ℂ) * jets φ (cf φ) x w := by
  have hv : ContDiff ℝ ∞ (vary u φ ε) := hu.add (contDiff_const.mul hφ)
  have hlin : ∀ k : ℕ, iteratedDeriv k (vary u φ ε) x =
      iteratedDeriv k u x + (ε : ℂ) * iteratedDeriv k φ x := by
    intro k
    have h1 : vary u φ ε = u + fun y => (ε : ℂ) * φ y := rfl
    rw [h1, iteratedDeriv_add (contDiffAt_nat hu k x) (contDiffAt_nat (contDiff_const.mul hφ) k x),
      iteratedDeriv_const_mul _ (contDiffAt_nat hφ k x)]
  rcases w with ⟨k, b⟩
  cases b
  · simp only [jets, Bool.false_eq_true, ↓reduceIte]; exact hlin k
  · simp only [jets, ↓reduceIte]
    rw [congrFun (iteratedDeriv_conj _ hv k) x, congrFun (iteratedDeriv_conj _ hu k) x,
      congrFun (iteratedDeriv_conj _ hφ k) x, hlin k, map_add, map_mul, Complex.conj_ofReal]

theorem eval_vary {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (ε x : ℝ)
    (P : JetPoly) : eval (jets (vary u φ ε) (cf (vary u φ ε)) x) P = eval (Vv u φ ε x) (ιR P) := by
  rw [show ιR P = rename (fun v : ℕ × Bool => (v.1, v.2, false)) P from rfl, eval_rename]
  have h : (Vv u φ ε x ∘ fun v : ℕ × Bool => (v.1, v.2, false)) = jets (vary u φ ε) (cf (vary u φ ε)) x := by
    funext w
    simp only [Function.comp, Vv, Bool.false_eq_true, ↓reduceIte]
    exact (jets_vary hu hφ ε x w).symm
  rw [h]

theorem eval_Vv_zero_ιR (u φ : ℝ → ℂ) (x : ℝ) (P : JetPoly) :
    eval (Vv u φ 0 x) (ιR P) = eval (jets u (cf u) x) P := by
  rw [show ιR P = rename (fun v : ℕ × Bool => (v.1, v.2, false)) P from rfl, eval_rename]
  have h : (Vv u φ 0 x ∘ fun v : ℕ × Bool => (v.1, v.2, false)) = jets u (cf u) x := by
    funext w
    simp [Function.comp, Vv]
  rw [h]

theorem hasDerivAt_eps {u φ : ℝ → ℂ} (x ε0 : ℝ) (P : VarPoly) :
    HasDerivAt (fun ε : ℝ => eval (Vv u φ ε x) P) (eval (Vv u φ ε0 x) (δv P)) ε0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, δv_C, map_zero]
    exact hasDerivAt_const ε0 a
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P v hP =>
    have hv : HasDerivAt (fun ε : ℝ => Vv u φ ε x v) (eval (Vv u φ ε0 x) (δv (X v))) ε0 := by
      rcases v with ⟨k, b, c⟩
      cases c
      · simp only [Vv, δv_X, Bool.false_eq_true, ↓reduceIte, eval_X]
        have h0 : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 ε0 := by
          simpa using (hasDerivAt_id ε0).ofReal_comp
        convert (h0.mul_const (jets φ (cf φ) x (k, b))).const_add (jets u (cf u) x (k, b)) using 1
        ring
      · simp only [Vv, δv_X, ↓reduceIte, map_zero]
        exact hasDerivAt_const ε0 _
    simp only [map_mul, eval_X, Derivation.leibniz, smul_eq_mul, map_add]
    convert hP.mul hv using 1
    ring

theorem continuous_Vv_eval {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (P : VarPoly) :
    Continuous (fun p : ℝ × ℝ => eval (Vv u φ p.1 p.2) P) := by
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun v => ?_)
  rcases v with ⟨k, b, c⟩
  cases c
  · simp only [Vv, Bool.false_eq_true, ↓reduceIte]
    exact ((continuous_jets hu (k, b)).comp continuous_snd).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul ((continuous_jets hφ (k, b)).comp continuous_snd))
  · simp only [Vv, ↓reduceIte]
    exact (continuous_jets hφ (k, b)).comp continuous_snd

theorem hasDerivAt_x {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (ε x : ℝ)
    (P : VarPoly) :
    HasDerivAt (fun y => eval (Vv u φ ε y) P) (eval (Vv u φ ε x) (D2 P)) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, D2_C, map_zero]
    exact hasDerivAt_const x a
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P v hP =>
    have hv : HasDerivAt (fun y => Vv u φ ε y v) (eval (Vv u φ ε x) (D2 (X v))) x := by
      rcases v with ⟨k, b, c⟩
      have hJu := hasDerivAt_jets u (cf u) hu (contDiff_cf hu) (k, b) x
      have hJφ := hasDerivAt_jets φ (cf φ) hφ (contDiff_cf hφ) (k, b) x
      cases c
      · simp only [Vv, D2_X, Bool.false_eq_true, ↓reduceIte, eval_X]
        exact hJu.add (hJφ.const_mul _)
      · simp only [Vv, D2_X, ↓reduceIte, eval_X]
        exact hJφ
    simp only [map_mul, eval_X, Derivation.leibniz, smul_eq_mul, map_add]
    convert hP.mul hv using 1
    ring

theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y).re) f'.re x := by
  have C : HasFDerivAt Complex.re Complex.reCLM (f x) := Complex.reCLM.hasFDerivAt
  simpa using! C.comp_hasDerivAt x h

theorem exists_bound_Vv {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (a b : ℝ)
    (P : VarPoly) : ∃ M : ℝ, ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ∀ t ∈ Set.uIcc a b,
      ‖eval (Vv u φ ε t) P‖ ≤ M := by
  have hK : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall (0 : ℝ) 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_Vv_eval hu hφ P).continuousOn
  exact ⟨M, fun ε hε t ht => hM (ε, t) ⟨hε, ht⟩⟩

theorem continuous_Vv_slice {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ)
    (P : VarPoly) (ε : ℝ) : Continuous (fun t => eval (Vv u φ ε t) P) := by
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun v => ?_)
  rcases v with ⟨k, b, c⟩
  cases c
  · simp only [Vv, Bool.false_eq_true, ↓reduceIte]
    exact (continuous_jets hu (k, b)).add (continuous_const.mul (continuous_jets hφ (k, b)))
  · simp only [Vv, ↓reduceIte]
    exact continuous_jets hφ (k, b)

theorem continuous_Vv_re {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (P : VarPoly)
    (ε : ℝ) : Continuous (fun t => (eval (Vv u φ ε t) P).re) :=
  Complex.continuous_re.comp (continuous_Vv_slice hu hφ P ε)

/-- differentiation under `∫_a^b` -/
theorem hasDerivAt_integral_eval {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (a b : ℝ)
    (Q : VarPoly) :
    HasDerivAt (fun ε : ℝ => ∫ t in a..b, (eval (Vv u φ ε t) Q).re)
      (∫ t in a..b, (eval (Vv u φ 0 t) (δv Q)).re) 0 := by
  obtain ⟨M, hM⟩ := exists_bound_Vv hu hφ a b (δv Q)
  have hb : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc a b → ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      ‖(fun ε t => (eval (Vv u φ ε t) (δv Q)).re) ε t‖ ≤ (fun _ => M) t := by
    refine Eventually.of_forall fun t ht ε hε => ?_
    have h := hM ε (Metric.ball_subset_closedBall hε) t (Set.uIoc_subset_uIcc ht)
    show ‖(eval (Vv u φ ε t) (δv Q)).re‖ ≤ M
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans h
  have hd : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc a b → ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun ε => (fun ε t => (eval (Vv u φ ε t) Q).re) ε t)
        ((fun ε t => (eval (Vv u φ ε t) (δv Q)).re) ε t) ε :=
    Eventually.of_forall fun t _ ε _ => hasDerivAt_re (hasDerivAt_eps t ε Q)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun ε t => (eval (Vv u φ ε t) Q).re) (F' := fun ε t => (eval (Vv u φ ε t) (δv Q)).re)
    (x₀ := 0) (bound := fun _ => M) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun ε => (continuous_Vv_re hu hφ Q ε).aestronglyMeasurable)
    ((continuous_Vv_re hu hφ Q 0).intervalIntegrable _ _)
    (continuous_Vv_re hu hφ (δv Q) 0).aestronglyMeasurable hb intervalIntegrable_const hd).2

/-! ## jets of the variation vanish outside its support -/

theorem iteratedDeriv_eq_zero_of_notMem (φ : ℝ → ℂ) (k : ℕ) :
    ∀ y ∉ tsupport φ, iteratedDeriv k φ y = 0 := by
  induction k with
  | zero =>
    intro y hy
    rw [iteratedDeriv_zero]
    by_contra h
    exact hy (subset_tsupport φ (Function.mem_support.mpr h))
  | succ k ih =>
    intro y hy
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k φ =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
      Filter.mem_of_superset ((isClosed_tsupport φ).isOpen_compl.mem_nhds hy) fun z hz => ih z hz
    rw [hev.deriv_eq]
    simp

theorem Vv_var_eq_zero {u φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (ε : ℝ) {y : ℝ} (hy : y ∉ tsupport φ)
    (k : ℕ) (b : Bool) : Vv u φ ε y (k, b, true) = 0 := by
  simp only [Vv, ↓reduceIte]
  cases b
  · simp only [jets, Bool.false_eq_true, ↓reduceIte]; exact iteratedDeriv_eq_zero_of_notMem φ k y hy
  · simp only [jets, ↓reduceIte]
    rw [congrFun (iteratedDeriv_conj _ hφ k) y, iteratedDeriv_eq_zero_of_notMem φ k y hy, map_zero]

end NlsGge.InfiniteVolume.Hierarchy
