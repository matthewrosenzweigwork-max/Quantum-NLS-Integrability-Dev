import NlsGge.InfiniteVolume.Fields.Smooth
import NlsGge.InfiniteVolume.Fields.SmoothTopology

/-! PROBE (definitions + companion claims) for DEF-LOCAL-POLYNOMIAL-TEST: production module would be
NlsGge/InfiniteVolume/Fields/LocalObservables.lean.  Spec: sections/06_moments.tex, def DEF-LOCAL-POLYNOMIAL-TEST.
(DEF-GRADED-CHARGES is listed as a prerequisite in the crosswalk but this definition does not use it.) -/

open scoped ContDiff
open NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume

/-- one factor: the `order`-th spatial derivative of u, conjugated iff `conj`. -/
structure JetFactor where
  order : ℕ
  conj : Bool

noncomputable def JetFactor.eval (f : JetFactor) (u : SmoothLocal) (x : ℝ) : ℂ :=
  if f.conj then star (iteratedDeriv f.order u.toFun x) else iteratedDeriv f.order u.toFun x

/-- product of finitely many jet factors at the point x -/
noncomputable def monomialEval (fs : List JetFactor) (u : SmoothLocal) (x : ℝ) : ℂ :=
  (fs.map fun f => f.eval u x).prod

/-- a term is a point evaluation or an integral against a fixed compactly supported continuous test. -/
inductive TestKind
  | point (x₀ : ℝ)
  | integral (φ : ℝ → ℂ) (hφc : Continuous φ) (hφs : HasCompactSupport φ)

/-- one summand: coefficient · (monomial evaluated at a point, or integrated against a test). -/
structure LocalPolynomialTerm where
  coeff : ℂ
  factors : List JetFactor
  kind : TestKind

noncomputable def LocalPolynomialTerm.eval (t : LocalPolynomialTerm) (u : SmoothLocal) : ℂ :=
  t.coeff *
    match t.kind with
    | .point x₀ => monomialEval t.factors u x₀
    | .integral φ _ _ => ∫ x : ℝ, φ x * monomialEval t.factors u x

/-- a fixed local differential-polynomial test: a finite list of terms (a finite complex linear
combination).  All orders, coefficients, points, supports are data fixed in the term. -/
abbrev LocalPolynomialObservable := List LocalPolynomialTerm

noncomputable def LocalPolynomialObservable.eval (O : LocalPolynomialObservable) (u : SmoothLocal) : ℂ :=
  (O.map fun t => t.eval u).sum

end NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume

/-! ## Ruling 1 theorems of the DEF-LOCAL-POLYNOMIAL-TEST review (gsupp-found, 2026-11-20):
integrability of integral tests, continuity in the DEF-SMOOTH topology, Borel measurability, polynomial bound.
Everything above this line is the approved definition text verbatim (statement.lean b93b94ea, minus the two
companion `sorry` claims). -/

set_option autoImplicit false

open Filter Topology MeasureTheory

/-- local seminorm `max_{k ≤ m} sup_{|x| ≤ R} ‖u^{(k)}(x)‖` (auxiliary; used only to state the polynomial bound). -/
noncomputable def localJetSup (m : ℕ) (R : ℝ) (u : SmoothLocal) : ℝ :=
  sSup ((fun p : ℕ × ℝ => ‖iteratedDeriv p.1 u.toFun p.2‖) '' {p : ℕ × ℝ | p.1 ≤ m ∧ |p.2| ≤ R})

theorem continuous_toFun_iteratedDeriv (u : SmoothLocal) (k : ℕ) : Continuous (iteratedDeriv k u.toFun) := by
  have hu : ContDiff ℝ ∞ u.toFun := contDiffOn_univ.mp (by simpa using u.contDiffOn)
  exact hu.continuous_iteratedDeriv k (by exact_mod_cast le_top)

/-- every jet evaluation `u ↦ u^{(k)}(x₀)` is continuous (verbatim from the review's `continuous_jetEval`). -/
theorem continuous_jetEval (k : ℕ) (x₀ : ℝ) :
    Continuous (fun u : SmoothLocal => iteratedDeriv k u.toFun x₀) := by
  have h : Continuous (fun u : SmoothLocal => (u.jet k : C(((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ), ℂ))) :=
    (continuous_apply k).comp
      (continuous_induced_dom (f := fun (u : SmoothLocal) (k : ℕ) => u.jet k)
        (t := (inferInstance : TopologicalSpace (ℕ → C(((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ), ℂ)))))
  exact (continuous_eval_const (⟨x₀, trivial⟩ : ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))).comp h

theorem continuous_monomialEval (fs : List JetFactor) (x₀ : ℝ) :
    Continuous (fun u : SmoothLocal => monomialEval fs u x₀) := by
  unfold monomialEval
  induction fs with
  | nil => simp; exact continuous_const
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons]
    refine Continuous.mul ?_ ih
    unfold JetFactor.eval
    split_ifs
    · exact Complex.continuous_conj.comp (continuous_jetEval f.order x₀)
    · exact continuous_jetEval f.order x₀

/-- the jets on a compact set are uniformly close to those of `u₀`, for `u` near `u₀`. -/
theorem eventually_jet_close (u₀ : SmoothLocal) (k : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ u in 𝓝 u₀, ∀ x ∈ K, ‖iteratedDeriv k u.toFun x - iteratedDeriv k u₀.toFun x‖ < 1 := by
  have hcont : Continuous (fun u : SmoothLocal => u.jet k) := SmoothField.continuous_jet k
  have hK' : IsCompact {x : (((⊤ : TopologicalSpace.Opens ℝ)) : Set ℝ) | (x : ℝ) ∈ K} := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have : Subtype.val '' {x : (((⊤ : TopologicalSpace.Opens ℝ)) : Set ℝ) | (x : ℝ) ∈ K} = K := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; exact ⟨⟨y, trivial⟩, hy, rfl⟩
    rw [this]; exact hK
  have h1 := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (hcont.tendsto u₀)) _ hK'
  rw [Metric.tendstoUniformlyOn_iff] at h1
  filter_upwards [h1 1 one_pos] with u hu x hx
  have := hu ⟨x, trivial⟩ hx
  simpa [SmoothField.jet, dist_eq_norm, norm_sub_rev] using this

theorem bounded_jet_on_Icc (u : SmoothLocal) (k : ℕ) (R : ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ y : ℝ, |y| ≤ R → ‖iteratedDeriv k u.toFun y‖ ≤ s := by
  have hc : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  obtain ⟨s, hs⟩ := hc.exists_bound_of_continuousOn ((continuous_toFun_iteratedDeriv u k).continuousOn)
  refine ⟨max s 0, le_max_right _ _, fun y hy => ?_⟩
  exact le_trans (hs y (abs_le.mp hy)) (le_max_left _ _)

/-- monomial bound: `‖∏ factors‖ ≤ s^{length}` when each used jet is bounded by `s` on `|x| ≤ R`. -/
theorem norm_monomialEval_le (fs : List JetFactor) (u : SmoothLocal) (m : ℕ) (R s : ℝ) (hs0 : 0 ≤ s)
    (hm : ∀ f ∈ fs, f.order ≤ m)
    (hb : ∀ k ≤ m, ∀ y : ℝ, |y| ≤ R → ‖iteratedDeriv k u.toFun y‖ ≤ s) (x : ℝ) (hx : |x| ≤ R) :
    ‖monomialEval fs u x‖ ≤ s ^ fs.length := by
  unfold monomialEval
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    have hf : ‖f.eval u x‖ ≤ s := by
      unfold JetFactor.eval
      split_ifs
      · rw [norm_star]; exact hb _ (hm f (by simp)) x hx
      · exact hb _ (hm f (by simp)) x hx
    have hrest := ih (fun g hg => hm g (by simp [hg]))
    calc ‖f.eval u x * (fs.map fun f => f.eval u x).prod‖
        = ‖f.eval u x‖ * ‖(fs.map fun f => f.eval u x).prod‖ := norm_mul _ _
      _ ≤ s * s ^ fs.length := mul_le_mul hf hrest (norm_nonneg _) hs0
      _ = s ^ fs.length * s := mul_comm _ _

theorem norm_monomialEval_le' (fs : List JetFactor) (u : SmoothLocal) (m : ℕ) (R s : ℝ) (hs0 : 0 ≤ s)
    (hm : ∀ f ∈ fs, f.order ≤ m)
    (hb : ∀ k ≤ m, ∀ y : ℝ, |y| ≤ R → ‖iteratedDeriv k u.toFun y‖ ≤ s) (x : ℝ) (hx : |x| ≤ R) :
    ‖monomialEval fs u x‖ ≤ (1 + s) ^ fs.length :=
  (norm_monomialEval_le fs u m R s hs0 hm hb x hx).trans
    (pow_le_pow_left₀ hs0 (by linarith) _)

theorem continuous_monomialEval_fun (fs : List JetFactor) (u : SmoothLocal) :
    Continuous (fun x : ℝ => monomialEval fs u x) := by
  unfold monomialEval
  induction fs with
  | nil => simp; exact continuous_const
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons]
    refine Continuous.mul ?_ ih
    unfold JetFactor.eval
    split_ifs
    · exact Complex.continuous_conj.comp (continuous_toFun_iteratedDeriv u f.order)
    · exact continuous_toFun_iteratedDeriv u f.order

/-- (ruling 1, integrability) each integral test is integrable: continuous integrand with compact support. -/
theorem integrable_integralTest (φ : ℝ → ℂ) (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    (fs : List JetFactor) (u : SmoothLocal) :
    Integrable (fun x : ℝ => φ x * monomialEval fs u x) := by
  refine Continuous.integrable_of_hasCompactSupport (hφc.mul (continuous_monomialEval_fun fs u)) ?_
  exact hφs.mul_right

/-- support of a compactly supported function lies in some `|x| ≤ R`. -/
theorem exists_radius (φ : ℝ → ℂ) (hφs : HasCompactSupport φ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, R < |x| → φ x = 0 := by
  obtain ⟨R, hR0, hRb⟩ := hφs.isCompact.isBounded.exists_pos_norm_le
  refine ⟨R, hR0.le, fun x hx => ?_⟩
  by_contra hne
  have := hRb x (subset_tsupport φ hne)
  rw [Real.norm_eq_abs] at this
  linarith

/-- continuity of an integral test. -/
theorem continuous_integralTest (φ : ℝ → ℂ) (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    (fs : List JetFactor) :
    Continuous (fun u : SmoothLocal => ∫ x : ℝ, φ x * monomialEval fs u x) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  obtain ⟨R, hR0, hRφ⟩ := exists_radius φ hφs
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ f ∈ fs, f.order ≤ m := by
    induction fs with
    | nil => exact ⟨0, by simp⟩
    | cons f fs ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨max f.order m, fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact le_max_left _ _
        · exact (hm g hg).trans (le_max_right _ _)⟩
  -- a bound for the jets of u₀
  have hs0 : ∃ s0 : ℝ, 0 ≤ s0 ∧ ∀ k ≤ m, ∀ y : ℝ, |y| ≤ R → ‖iteratedDeriv k u₀.toFun y‖ ≤ s0 := by
    have : ∀ k : ℕ, ∃ s : ℝ, 0 ≤ s ∧ ∀ y : ℝ, |y| ≤ R → ‖iteratedDeriv k u₀.toFun y‖ ≤ s :=
      fun k => bounded_jet_on_Icc u₀ k R
    choose s hs using this
    refine ⟨∑ k ∈ Finset.range (m + 1), s k, Finset.sum_nonneg fun k _ => (hs k).1, fun k hk y hy => ?_⟩
    exact (hs k).2 y hy |>.trans (Finset.single_le_sum (f := s) (fun j _ => (hs j).1)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  obtain ⟨s0, hs00, hs0b⟩ := hs0
  have hKc : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ k ∈ Finset.range (m + 1), ∀ x ∈ Set.Icc (-R) R,
      ‖iteratedDeriv k u.toFun x - iteratedDeriv k u₀.toFun x‖ < 1 :=
    (Filter.eventually_all_finset _).2 fun k _ => eventually_jet_close u₀ k hKc
  set B : ℝ := (1 + (s0 + 1)) ^ fs.length with hB
  refine MeasureTheory.continuousAt_of_dominated (bound := fun x => ‖φ x‖ * B) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun u =>
      (hφc.mul (continuous_monomialEval_fun fs u)).aestronglyMeasurable
  · filter_upwards [hev] with u hu
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : |x| ≤ R
    · have hbu : ∀ k ≤ m, ∀ y : ℝ, |y| ≤ R → ‖iteratedDeriv k u.toFun y‖ ≤ s0 + 1 := by
        intro k hk y hy
        have h1 := hu k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) y (abs_le.mp hy)
        have h2 := hs0b k hk y hy
        calc ‖iteratedDeriv k u.toFun y‖
            ≤ ‖iteratedDeriv k u.toFun y - iteratedDeriv k u₀.toFun y‖ + ‖iteratedDeriv k u₀.toFun y‖ :=
              by simpa [sub_add_cancel] using norm_add_le (iteratedDeriv k u.toFun y - iteratedDeriv k u₀.toFun y) (iteratedDeriv k u₀.toFun y)
          _ ≤ s0 + 1 := by linarith
      calc ‖φ x * monomialEval fs u x‖ = ‖φ x‖ * ‖monomialEval fs u x‖ := norm_mul _ _
        _ ≤ ‖φ x‖ * B := mul_le_mul_of_nonneg_left
            (norm_monomialEval_le' fs u m R (s0 + 1) (by linarith) hm hbu x hx) (norm_nonneg _)
    · have : φ x = 0 := hRφ x (not_le.mp hx)
      simp [this]
  · exact (hφc.norm.integrable_of_hasCompactSupport hφs.norm).mul_const B
  · exact Filter.Eventually.of_forall fun x =>
      ((continuous_const.mul (continuous_monomialEval fs x)).continuousAt)

theorem LocalPolynomialTerm.continuous_eval (t : LocalPolynomialTerm) : Continuous t.eval := by
  obtain ⟨c, fs, kind⟩ := t
  cases kind with
  | point x₀ =>
    show Continuous fun u : SmoothLocal => c * monomialEval fs u x₀
    exact continuous_const.mul (continuous_monomialEval fs x₀)
  | integral φ hφc hφs =>
    show Continuous fun u : SmoothLocal => c * ∫ x : ℝ, φ x * monomialEval fs u x
    exact continuous_const.mul (continuous_integralTest φ hφc hφs fs)

theorem continuous_sum_terms (O : List LocalPolynomialTerm) :
    Continuous (fun u : SmoothLocal => (O.map fun t => t.eval u).sum) := by
  induction O with
  | nil => simp only [List.map_nil, List.sum_nil]; exact continuous_const
  | cons t O ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (t.continuous_eval).add ih

/-- (ruling 1, continuity) every local polynomial observable is continuous on `SmoothLocal` (DEF-SMOOTH topology). -/
theorem LocalPolynomialObservable.continuous_eval (O : LocalPolynomialObservable) : Continuous O.eval :=
  continuous_sum_terms O

/-- (ruling 1, measurability) Borel measurability of `O.eval` for the Borel structure of `SmoothLocal`. -/
theorem LocalPolynomialObservable.measurable_eval (O : LocalPolynomialObservable) : Measurable O.eval :=
  O.continuous_eval.measurable

/-- polynomial bound, sup-free form: for `m R d C` and EVERY `u` and every `s ≥ 0` bounding all jets of order `≤ m`
on `|x| ≤ R`, `‖O.eval u‖ ≤ C (1+s)^d`. -/
theorem LocalPolynomialTerm.polynomial_bound (t : LocalPolynomialTerm) :
    ∃ (m : ℕ) (R : ℝ) (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (u : SmoothLocal) (s : ℝ), 0 ≤ s →
      (∀ k ≤ m, ∀ y : ℝ, |y| ≤ R → ‖iteratedDeriv k u.toFun y‖ ≤ s) →
      ‖t.eval u‖ ≤ C * (1 + s) ^ d := by
  obtain ⟨c, fs, kind⟩ := t
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ f ∈ fs, f.order ≤ m := by
    induction fs with
    | nil => exact ⟨0, by simp⟩
    | cons f fs ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨max f.order m, fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact le_max_left _ _
        · exact (hm g hg).trans (le_max_right _ _)⟩
  cases kind with
  | point x₀ =>
    refine ⟨m, |x₀|, fs.length, ‖c‖, norm_nonneg _, fun u s hs hb => ?_⟩
    show ‖c * monomialEval fs u x₀‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_monomialEval_le' fs u m |x₀| s hs hm hb x₀ le_rfl) (norm_nonneg _)
  | integral φ hφc hφs =>
    obtain ⟨R, hR0, hRφ⟩ := exists_radius φ hφs
    refine ⟨m, R, fs.length, ‖c‖ * ∫ x, ‖φ x‖, mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _),
      fun u s hs hb => ?_⟩
    show ‖c * ∫ x : ℝ, φ x * monomialEval fs u x‖ ≤ _
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hint : Integrable (fun x : ℝ => ‖φ x‖ * (1 + s) ^ fs.length) :=
      (hφc.norm.integrable_of_hasCompactSupport hφs.norm).mul_const _
    calc ‖∫ x, φ x * monomialEval fs u x‖
        ≤ ∫ x, ‖φ x‖ * (1 + s) ^ fs.length := by
          refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun x => ?_)
          by_cases hx : |x| ≤ R
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_monomialEval_le' fs u m R s hs hm hb x hx) (norm_nonneg _)
          · have : φ x = 0 := hRφ x (not_le.mp hx)
            simp [this]
      _ = (∫ x, ‖φ x‖) * (1 + s) ^ fs.length := integral_mul_const _ _

/-- (ruling 1, polynomial bound, sup-free form) for observables. -/
theorem LocalPolynomialObservable.polynomial_bound (O : LocalPolynomialObservable) :
    ∃ (m : ℕ) (R : ℝ) (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (u : SmoothLocal) (s : ℝ), 0 ≤ s →
      (∀ k ≤ m, ∀ y : ℝ, |y| ≤ R → ‖iteratedDeriv k u.toFun y‖ ≤ s) →
      ‖O.eval u‖ ≤ C * (1 + s) ^ d := by
  induction O with
  | nil => exact ⟨0, 0, 0, 0, le_rfl, fun u s hs hb => by simp [LocalPolynomialObservable.eval]⟩
  | cons t O ih =>
    obtain ⟨m₁, R₁, d₁, C₁, hC₁, h₁⟩ := t.polynomial_bound
    obtain ⟨m₂, R₂, d₂, C₂, hC₂, h₂⟩ := ih
    refine ⟨max m₁ m₂, max R₁ R₂, max d₁ d₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun u s hs hb => ?_⟩
    have hb₁ : ∀ k ≤ m₁, ∀ y : ℝ, |y| ≤ R₁ → ‖iteratedDeriv k u.toFun y‖ ≤ s :=
      fun k hk y hy => hb k (hk.trans (le_max_left _ _)) y (hy.trans (le_max_left _ _))
    have hb₂ : ∀ k ≤ m₂, ∀ y : ℝ, |y| ≤ R₂ → ‖iteratedDeriv k u.toFun y‖ ≤ s :=
      fun k hk y hy => hb k (hk.trans (le_max_right _ _)) y (hy.trans (le_max_right _ _))
    have h1s : (1 : ℝ) ≤ 1 + s := by linarith
    have e₁ := h₁ u s hs hb₁
    have e₂ := h₂ u s hs hb₂
    have p₁ : (1 + s) ^ d₁ ≤ (1 + s) ^ max d₁ d₂ := pow_le_pow_right₀ h1s (le_max_left _ _)
    have p₂ : (1 + s) ^ d₂ ≤ (1 + s) ^ max d₁ d₂ := pow_le_pow_right₀ h1s (le_max_right _ _)
    simp only [LocalPolynomialObservable.eval, List.map_cons, List.sum_cons] at e₂ ⊢
    calc ‖t.eval u + (O.map fun t => t.eval u).sum‖
        ≤ ‖t.eval u‖ + ‖(O.map fun t => t.eval u).sum‖ := norm_add_le _ _
      _ ≤ C₁ * (1 + s) ^ d₁ + C₂ * (1 + s) ^ d₂ := add_le_add e₁ e₂
      _ ≤ C₁ * (1 + s) ^ max d₁ d₂ + C₂ * (1 + s) ^ max d₁ d₂ :=
          add_le_add (mul_le_mul_of_nonneg_left p₁ hC₁) (mul_le_mul_of_nonneg_left p₂ hC₂)
      _ = (C₁ + C₂) * (1 + s) ^ max d₁ d₂ := by ring

theorem localJetSup_nonneg_bound (m : ℕ) (R : ℝ) (u : SmoothLocal) :
    BddAbove ((fun p : ℕ × ℝ => ‖iteratedDeriv p.1 u.toFun p.2‖) '' {p : ℕ × ℝ | p.1 ≤ m ∧ |p.2| ≤ R}) := by
  have : ∀ k : ℕ, ∃ s : ℝ, 0 ≤ s ∧ ∀ y : ℝ, |y| ≤ R → ‖iteratedDeriv k u.toFun y‖ ≤ s :=
    fun k => bounded_jet_on_Icc u k R
  choose s hs using this
  refine ⟨∑ k ∈ Finset.range (m + 1), s k, ?_⟩
  rintro _ ⟨⟨k, y⟩, ⟨hk, hy⟩, rfl⟩
  exact (hs k).2 y hy |>.trans (Finset.single_le_sum (f := s) (fun j _ => (hs j).1)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

theorem le_localJetSup (m : ℕ) (R : ℝ) (u : SmoothLocal) {k : ℕ} (hk : k ≤ m) {y : ℝ} (hy : |y| ≤ R) :
    ‖iteratedDeriv k u.toFun y‖ ≤ localJetSup m R u :=
  le_csSup (localJetSup_nonneg_bound m R u) ⟨(k, y), ⟨hk, hy⟩, rfl⟩

theorem localJetSup_nonneg (m : ℕ) (R : ℝ) (hR : 0 ≤ R) (u : SmoothLocal) : 0 ≤ localJetSup m R u :=
  (norm_nonneg _).trans (le_localJetSup m R u (Nat.zero_le m) (y := 0) (by simpa using hR))

/-- (ruling 1, polynomial bound) with the explicit seminorm `max_{k ≤ m} sup_{|x| ≤ R} ‖u^{(k)}‖`
(`localJetSup m R u`): `‖O.eval u‖ ≤ C (1 + localJetSup m R u)^d` for all `u`. -/
theorem LocalPolynomialObservable.polynomial_bound_seminorm (O : LocalPolynomialObservable) :
    ∃ (m : ℕ) (R : ℝ) (d : ℕ) (C : ℝ), 0 ≤ R ∧ 0 ≤ C ∧ ∀ u : SmoothLocal,
      ‖O.eval u‖ ≤ C * (1 + localJetSup m R u) ^ d := by
  obtain ⟨m, R, d, C, hC, h⟩ := O.polynomial_bound
  refine ⟨m, max R 0, d, C, le_max_right _ _, hC, fun u => ?_⟩
  exact h u (localJetSup m (max R 0) u) (localJetSup_nonneg m _ (le_max_right _ _) u)
    (fun k hk y hy => le_localJetSup m (max R 0) u hk (hy.trans (le_max_left _ _)))

end NlsGge.InfiniteVolume

#print axioms NlsGge.InfiniteVolume.LocalPolynomialObservable.continuous_eval
#print axioms NlsGge.InfiniteVolume.LocalPolynomialObservable.measurable_eval
#print axioms NlsGge.InfiniteVolume.LocalPolynomialObservable.polynomial_bound
#print axioms NlsGge.InfiniteVolume.LocalPolynomialObservable.polynomial_bound_seminorm
#print axioms NlsGge.InfiniteVolume.integrable_integralTest
#print axioms NlsGge.InfiniteVolume.continuous_integralTest


/-! ### r2 (Terra review of 71c4b501, ruling 1): the polynomial bound with the DEF-SMOOTH seminorm `SmoothField.derivSupDist`.
`derivSupDist n u v = sSup {‖u^{(k)}(x) - v^{(k)}(x)‖ : k ≤ n, |x| ≤ n}` is the UNNORMALIZED local jet distance of the specification
(the `min 1 ·` only enters in `smoothMetric`), so at the actual zero field it is exactly `localJetSup n n u`.
Everything below is appended; the zero field is `SmoothField.ofContDiff 0 contDiff_const`. -/
namespace NlsGge.InfiniteVolume
open Filter Topology MeasureTheory

/-- the jets of the zero field vanish -/
theorem iteratedDeriv_zeroField (k : ℕ) (x : ℝ) :
    iteratedDeriv k (SmoothField.ofContDiff (0 : ℝ → ℂ) contDiff_const).toFun x = 0 := by
  change iteratedDeriv k (0 : ℝ → ℂ) x = 0
  simp

/-- at the actual smooth zero field, `derivSupDist n u 0` is exactly the local jet supremum `localJetSup n n u`. -/
theorem derivSupDist_zero_eq_localJetSup (n : ℕ) (u : SmoothLocal) :
    SmoothField.derivSupDist n u (SmoothField.ofContDiff (0 : ℝ → ℂ) contDiff_const) =
      localJetSup n (n : ℝ) u := by
  unfold SmoothField.derivSupDist localJetSup
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, by simp [iteratedDeriv_zeroField]⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, by simp [iteratedDeriv_zeroField]⟩

/-- comparison (i): for `m ≤ n` and `R ≤ n`, `localJetSup m R u ≤ derivSupDist n u 0`. -/
theorem localJetSup_le_derivSupDist (m n : ℕ) (R : ℝ) (hm : m ≤ n) (hR : R ≤ (n : ℝ)) (u : SmoothLocal) :
    localJetSup m R u ≤
      SmoothField.derivSupDist n u (SmoothField.ofContDiff (0 : ℝ → ℂ) contDiff_const) := by
  rw [derivSupDist_zero_eq_localJetSup]
  unfold localJetSup
  by_cases hne : ((fun p : ℕ × ℝ => ‖iteratedDeriv p.1 u.toFun p.2‖) ''
      {p : ℕ × ℝ | p.1 ≤ m ∧ |p.2| ≤ R}).Nonempty
  · apply csSup_le_csSup (localJetSup_nonneg_bound n (n : ℝ) u) hne
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨p, ⟨hp1.trans hm, hp2.trans hR⟩, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]
    exact localJetSup_nonneg n (n : ℝ) (Nat.cast_nonneg n) u

/-- (ii) the polynomial bound with the DEF-SMOOTH seminorm: for each fixed `O` there are `n d C` with
`‖O.eval u‖ ≤ C (1 + derivSupDist n u 0)^d` for all `u`. -/
theorem LocalPolynomialObservable.polynomial_bound_derivSupDist (O : LocalPolynomialObservable) :
    ∃ (n d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ u : SmoothLocal,
      ‖O.eval u‖ ≤ C * (1 + SmoothField.derivSupDist n u
        (SmoothField.ofContDiff (0 : ℝ → ℂ) contDiff_const)) ^ d := by
  obtain ⟨m, R, d, C, hR, hC, h⟩ := O.polynomial_bound_seminorm
  refine ⟨max m ⌈R⌉₊, d, C, hC, fun u => ?_⟩
  have hle : localJetSup m R u ≤ SmoothField.derivSupDist (max m ⌈R⌉₊) u
      (SmoothField.ofContDiff (0 : ℝ → ℂ) contDiff_const) :=
    localJetSup_le_derivSupDist m (max m ⌈R⌉₊) R (le_max_left _ _)
      ((Nat.le_ceil R).trans (by exact_mod_cast le_max_right m ⌈R⌉₊)) u
  have h0 : 0 ≤ 1 + localJetSup m R u := by linarith [localJetSup_nonneg m R hR u]
  calc ‖O.eval u‖ ≤ C * (1 + localJetSup m R u) ^ d := h u
    _ ≤ C * (1 + SmoothField.derivSupDist (max m ⌈R⌉₊) u
          (SmoothField.ofContDiff (0 : ℝ → ℂ) contDiff_const)) ^ d := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact pow_le_pow_left₀ h0 (by linarith) d

end NlsGge.InfiniteVolume

#print axioms NlsGge.InfiniteVolume.derivSupDist_zero_eq_localJetSup
#print axioms NlsGge.InfiniteVolume.localJetSup_le_derivSupDist
#print axioms NlsGge.InfiniteVolume.LocalPolynomialObservable.polynomial_bound_derivSupDist
