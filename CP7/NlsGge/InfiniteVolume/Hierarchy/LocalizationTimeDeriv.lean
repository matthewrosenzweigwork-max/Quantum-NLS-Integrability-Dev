import NlsGge.InfiniteVolume.Hierarchy.LocalizationDirectional
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBounds
import NlsGge.InfiniteVolume.Hierarchy.LocalizationCommute

/-! CP7 HI-14 (static): the time derivative of a linearization coefficient along the flow.
(1) chain rule `d/ds eval(val s) P = ∑_{v ∈ vars P} eval(val)(∂_vP) · val'_v`;
(2) the jets of the truncated backgrounds `ϑ_L u(s)` are differentiable in `s` with derivative the jets of `ϑ_L P_j(u(t))`
    (Leibniz + `time_spatial_commute`);
(3) hence `∂_s eval(jets(base_θ(s)))(P) = dirE P (base_θ(t)) ḃ`, `ḃ = base_θ(ϑ_L P_j(u), ϑ_L P_j(v))`. -/
set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

theorem eval_param_deriv {σ : Type*} [DecidableEq σ] (P : MvPolynomial σ ℂ) (val : ℝ → σ → ℂ) (w : σ → ℂ)
    (t0 : ℝ) (h : ∀ v, HasDerivAt (fun s => val s v) (w v) t0) :
    HasDerivAt (fun s => eval (val s) P) (∑ v ∈ P.vars, eval (val t0) (pderiv v P) * w v) t0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t0 a
  | add P Q hP hQ =>
    have hsum : ∑ v ∈ (P + Q).vars, eval (val t0) (pderiv v (P + Q)) * w v =
        (∑ v ∈ P.vars, eval (val t0) (pderiv v P) * w v) + ∑ v ∈ Q.vars, eval (val t0) (pderiv v Q) * w v := by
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
    have hsub : (P * X i).vars ⊆ P.vars ∪ {i} := by
      refine (MvPolynomial.vars_mul P (X i)).trans ?_
      refine Finset.union_subset_union (subset_refl _) ?_
      simp [MvPolynomial.vars_X]
    have hsum : ∑ v ∈ (P * X i).vars, eval (val t0) (pderiv v (P * X i)) * w v =
        (∑ v ∈ P.vars, eval (val t0) (pderiv v P) * w v) * val t0 i + eval (val t0) P * w i := by
      rw [Finset.sum_subset hsub (fun v _ hv => by rw [pderiv_eq_zero_of_notMem_vars hv]; simp)]
      have h1 : ∀ v, eval (val t0) (pderiv v (P * X i)) * w v =
          eval (val t0) (pderiv v P) * w v * val t0 i + eval (val t0) P * (if v = i then w i else 0) := by
        intro v
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        simp only [map_add, map_mul, eval_X, pderiv_X]
        by_cases hv : v = i
        · subst hv; simp; ring
        · simp [hv]; ring
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
      have hP' : ∑ v ∈ P.vars ∪ {i}, eval (val t0) (pderiv v P) * w v * val t0 i =
          (∑ v ∈ P.vars, eval (val t0) (pderiv v P) * w v) * val t0 i := by
        rw [← Finset.sum_mul]
        congr 1
        exact (Finset.sum_subset Finset.subset_union_left (fun v _ hv => by
          rw [pderiv_eq_zero_of_notMem_vars hv]; simp)).symm
      rw [hP']
      simp
    rw [hsum]
    simp only [map_mul, eval_X]
    convert hP.mul (h i) using 1

#print axioms eval_param_deriv

/-- time derivative of `∂_x^k (ϑ_L u(s))`: Leibniz, with `∂_s ∂_x^i u = ∂_x^i P` -/
theorem truncL_time_deriv (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ) (u : ℝ → ℝ → ℂ) (t c d : ℝ)
    (ht : t ∈ Set.Ioo c d) (hsm : ∀ s ∈ Set.Ioo c d, ContDiff ℝ ∞ (u s)) (Pu : ℝ → ℂ) (hPu : ContDiff ℝ ∞ Pu)
    (hder : ∀ k x, HasDerivAt (fun s => iteratedDeriv k (u s) x) (iteratedDeriv k Pu x) t) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun s => iteratedDeriv k (truncL ϑ L (u s)) x) (iteratedDeriv k (truncL ϑ L Pu) x) t := by
  have hθ : ContDiff ℝ ∞ (fun y => ((ϑ (y / L) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hϑ.comp (contDiff_id.div_const L))
  have hleib : ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → iteratedDeriv k (truncL ϑ L g) x =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i (fun y => ((ϑ (y / L) : ℝ) : ℂ)) x *
        iteratedDeriv (k - i) g x := fun g hg =>
    iteratedDeriv_mul (n := k) (x := x) (f := fun y => ((ϑ (y / L) : ℝ) : ℂ)) (g := g)
      (hθ.contDiffAt.of_le (by exact_mod_cast le_top)) (hg.contDiffAt.of_le (by exact_mod_cast le_top))
  have hsum : HasDerivAt (fun s => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
      iteratedDeriv i (fun y => ((ϑ (y / L) : ℝ) : ℂ)) x * iteratedDeriv (k - i) (u s) x)
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i (fun y => ((ϑ (y / L) : ℝ) : ℂ)) x *
        iteratedDeriv (k - i) Pu x) t :=
    HasDerivAt.fun_sum fun i _ => (hder (k - i) x).const_mul _
  rw [hleib Pu hPu]
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact hleib (u s) (hsm s hs)

theorem jets_truncL_time_deriv (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ) (u : ℝ → ℝ → ℂ) (t c d : ℝ)
    (ht : t ∈ Set.Ioo c d) (hsm : ∀ s ∈ Set.Ioo c d, ContDiff ℝ ∞ (u s)) (Pu : ℝ → ℂ) (hPu : ContDiff ℝ ∞ Pu)
    (hder : ∀ k x, HasDerivAt (fun s => iteratedDeriv k (u s) x) (iteratedDeriv k Pu x) t) (x : ℝ) (v : ℕ × Bool) :
    HasDerivAt (fun s => jets (truncL ϑ L (u s)) (cf (truncL ϑ L (u s))) x v)
      (jets (truncL ϑ L Pu) (cf (truncL ϑ L Pu)) x v) t := by
  rcases v with ⟨k, b⟩
  have h0 := truncL_time_deriv ϑ hϑ L u t c d ht hsm Pu hPu hder k x
  cases b
  · simpa [jets] using h0
  · have h1 := h0.star
    have hev : (fun s => jets (truncL ϑ L (u s)) (cf (truncL ϑ L (u s))) x (k, true)) =ᶠ[nhds t]
        fun s => star (iteratedDeriv k (truncL ϑ L (u s)) x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simp only [jets, cf, ↓reduceIte]
      rw [congrFun (iteratedDeriv_conj _ (truncL_smooth hϑ L (hsm s hs)) k) x]
      rfl
    simp only [jets, cf, ↓reduceIte]
    rw [congrFun (iteratedDeriv_conj _ (truncL_smooth hϑ L hPu) k) x]
    exact h1.congr_of_eventuallyEq hev

/-- **Chain rule along the flow**: `∂_s eval(jets(base_θ(s)))(P) = dirE P (base_θ(t)) ḃ`, `ḃ = base_θ(ϑ_L P_j(u), ϑ_L P_j(v))`. -/
theorem time_deriv_eval_base (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ) (u v : ℝ → ℝ → ℂ) (t c d : ℝ)
    (ht : t ∈ Set.Ioo c d) (hsu : ∀ s ∈ Set.Ioo c d, ContDiff ℝ ∞ (u s)) (hsv : ∀ s ∈ Set.Ioo c d, ContDiff ℝ ∞ (v s))
    (Pu Pv : ℝ → ℂ) (hPu : ContDiff ℝ ∞ Pu) (hPv : ContDiff ℝ ∞ Pv)
    (hdu : ∀ k x, HasDerivAt (fun s => iteratedDeriv k (u s) x) (iteratedDeriv k Pu x) t)
    (hdv : ∀ k x, HasDerivAt (fun s => iteratedDeriv k (v s) x) (iteratedDeriv k Pv x) t)
    (θ : ℝ) (P : MvPolynomial (ℕ × Bool) ℂ) (x : ℝ) :
    HasDerivAt (fun s => eval (jets (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ)
        (cf (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ)) x) P)
      (dirE P (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ) (baseθ (truncL ϑ L Pu) (truncL ϑ L Pv) θ) x) t := by
  classical
  have hq := fun s hs => truncL_smooth hϑ L (hsu s hs)
  have hr := fun s hs => truncL_smooth hϑ L (hsv s hs)
  have hvj : ∀ w : ℕ × Bool, HasDerivAt
      (fun s => jets (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ)
        (cf (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ)) x w)
      (jets (baseθ (truncL ϑ L Pu) (truncL ϑ L Pv) θ) (cf (baseθ (truncL ϑ L Pu) (truncL ϑ L Pv) θ)) x w) t := by
    intro w
    have hqd := jets_truncL_time_deriv ϑ hϑ L u t c d ht hsu Pu hPu hdu x w
    have hrd := jets_truncL_time_deriv ϑ hϑ L v t c d ht hsv Pv hPv hdv x w
    have h0 : HasDerivAt (fun _ : ℝ => (θ : ℂ)) 0 t := hasDerivAt_const t _
    have hcomb := hrd.add (h0.mul (hqd.sub hrd))
    have hev : (fun s => jets (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ)
        (cf (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ)) x w) =ᶠ[nhds t]
        fun s => jets (truncL ϑ L (v s)) (cf (truncL ϑ L (v s))) x w + (θ : ℂ) *
          (jets (truncL ϑ L (u s)) (cf (truncL ϑ L (u s))) x w - jets (truncL ϑ L (v s)) (cf (truncL ϑ L (v s))) x w) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact jets_baseθ (hq s hs) (hr s hs) θ x w
    have hval : jets (baseθ (truncL ϑ L Pu) (truncL ϑ L Pv) θ) (cf (baseθ (truncL ϑ L Pu) (truncL ϑ L Pv) θ)) x w =
        jets (truncL ϑ L Pv) (cf (truncL ϑ L Pv)) x w + (θ : ℂ) *
          (jets (truncL ϑ L Pu) (cf (truncL ϑ L Pu)) x w - jets (truncL ϑ L Pv) (cf (truncL ϑ L Pv)) x w) :=
      jets_baseθ (truncL_smooth hϑ L hPu) (truncL_smooth hϑ L hPv) θ x w
    rw [hval]
    refine hcomb.congr_deriv ?_ |>.congr_of_eventuallyEq hev
    simp
  have := eval_param_deriv P (fun s w => jets (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ)
    (cf (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ)) x w)
    (jets (baseθ (truncL ϑ L Pu) (truncL ϑ L Pv) θ) (cf (baseθ (truncL ϑ L Pu) (truncL ϑ L Pv) θ)) x) t hvj
  unfold dirE
  exact this

#print axioms time_deriv_eval_base

/-- derivative of `x ↦ coefCLM (a x) (b x)` is bounded by those of `a, b` -/
theorem iteratedDeriv_coefCLM_norm (a b : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (fun y => coefCLM (a y) (b y)) x‖ ≤ ‖iteratedDeriv n a x‖ + ‖iteratedDeriv n b x‖ := by
  have hcoef : (fun y => coefCLM (a y) (b y)) = fun y => (a y) • coefCLM 1 0 + (b y) • coefCLM 0 1 := by
    funext y; rw [coefCLM_eq]
  rw [hcoef]
  rw [show (fun y => (a y) • coefCLM 1 0 + (b y) • coefCLM 0 1) =
      (fun y => (a y) • coefCLM 1 0) + (fun y => (b y) • coefCLM 0 1) from rfl]
  rw [iteratedDeriv_add ((ha.smul_const (coefCLM 1 0)).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hb.smul_const (coefCLM 0 1)).contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedDeriv_smul_const (ha.contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedDeriv_smul_const (hb.contDiffAt.of_le (by exact_mod_cast le_top))]
  obtain ⟨n1, n2⟩ := norm_coefCLM_unit
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ‖iteratedDeriv n a x‖ * ‖coefCLM 1 0‖ + ‖iteratedDeriv n b x‖ * ‖coefCLM 0 1‖ :=
        add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
    _ ≤ ‖iteratedDeriv n a x‖ + ‖iteratedDeriv n b x‖ := by
        nlinarith [norm_nonneg (iteratedDeriv n a x), norm_nonneg (iteratedDeriv n b x)]

/-- the directional derivative of the linearization coefficient `C_ν` along `w` -/
def dirCoef (N : MvPolynomial (ℕ × Bool) ℂ) (q w : ℝ → ℂ) (ν : ℕ) (x : ℝ) : ℂ →L[ℝ] ℂ :=
  coefCLM (Complex.I * dirE (pderiv (ν, false) N) q w x) (Complex.I * dirE (pderiv (ν, true) N) q w x)

theorem contDiff_dirE (P : MvPolynomial (ℕ × Bool) ℂ) {q w : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (dirE P q w) := by
  unfold dirE
  refine ContDiff.sum fun v _ => (contDiff_eval_jets hq _).mul (contDiff_jets_x hw v)

/-- **`x`-derivatives of the time-derivative coefficient**: `‖∂_x^b dirCoef‖ ≤ C R^d` when the jets of `q, w` of order `≤ 3j−3`
are `≤ R` (`ν ≤ 2j−2`, `b ≤ j−1`). `C, d` depend only on `j, N`. -/
theorem dirCoef_deriv_bound (j : ℕ) {N : MvPolynomial (ℕ × Bool) ℂ} (hN : NonlinSupport j N) :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ q w : ℝ → ℂ, ContDiff ℝ ∞ q → ContDiff ℝ ∞ w → ∀ R : ℝ, 1 ≤ R →
      (∀ x, ∀ v : ℕ × Bool, v.1 ≤ 3 * j - 3 → ‖jets q (cf q) x v‖ ≤ R ∧ ‖jets w (cf w) x v‖ ≤ R) →
      ∀ ν, ν + 2 ≤ 2 * j → ∀ b, b ≤ j - 1 → ∀ x, ‖iteratedDeriv b (dirCoef N q w ν) x‖ ≤ C * R ^ d := by
  classical
  have hex : ∀ p : ℕ × ℕ × Bool, ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧
      (p.1 + 2 ≤ 2 * j → p.2.1 ≤ j - 1 → ∀ q w : ℝ → ℂ, ContDiff ℝ ∞ q → ContDiff ℝ ∞ w → ∀ R : ℝ, 1 ≤ R →
        (∀ x, ∀ v : ℕ × Bool, v.1 ≤ 3 * j - 3 → ‖jets q (cf q) x v‖ ≤ R ∧ ‖jets w (cf w) x v‖ ≤ R) →
        ∀ x, ‖iteratedDeriv p.2.1 (dirE (pderiv (p.1, p.2.2) N) q w) x‖ ≤ C * R ^ d) := by
    intro p
    by_cases h : p.1 + 2 ≤ 2 * j ∧ p.2.1 ≤ j - 1
    · have hv0 : ∀ w ∈ (pderiv (p.1, p.2.2) N).vars, w.1 ≤ 2 * j - 2 := fun w hw => by
        have := pderiv_vars_order hN (p.1, p.2.2) hw
        simp only at this
        omega
      obtain ⟨C, d, hC, hb⟩ := dirE_deriv_bound (pderiv (p.1, p.2.2) N) (2 * j - 2) p.2.1 hv0
      exact ⟨C, d, hC, fun _ _ q w hq hw R hR hj x =>
        hb q w hq hw R hR (fun x' v hv => hj x' v (by omega)) x⟩
    · exact ⟨0, 0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose C d hC hbd using hex
  set T : Finset (ℕ × ℕ × Bool) := Finset.range (2 * j - 1) ×ˢ Finset.range j ×ˢ Finset.univ with hT
  set Ct : ℝ := ∑ i ∈ T, C i with hCt
  set dt : ℕ := T.sup d with hdt
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun i _ => hC i
  refine ⟨2 * Ct, dt, by positivity, fun q w hq hw R hR hj ν hν b hb x => ?_⟩
  have hpoly : ∀ fl : Bool, ‖iteratedDeriv b (dirE (pderiv (ν, fl) N) q w) x‖ ≤ Ct * R ^ dt := by
    intro fl
    have hi : (ν, b, fl) ∈ T := by
      simp only [hT, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
      omega
    have h1 := hbd (ν, b, fl) hν hb q w hq hw R hR hj x
    have h2 : C (ν, b, fl) ≤ Ct := Finset.single_le_sum (f := C) (fun i _ => hC i) hi
    have h3 : R ^ d (ν, b, fl) ≤ R ^ dt := pow_le_pow_right₀ hR (Finset.le_sup hi)
    calc _ ≤ C (ν, b, fl) * R ^ d (ν, b, fl) := h1
      _ ≤ Ct * R ^ dt := mul_le_mul h2 h3 (by positivity) hCt0
  have hA := contDiff_const.mul (contDiff_dirE (pderiv (ν, false) N) hq hw) (f := fun _ => Complex.I)
  have hB := contDiff_const.mul (contDiff_dirE (pderiv (ν, true) N) hq hw) (f := fun _ => Complex.I)
  unfold dirCoef
  refine (iteratedDeriv_coefCLM_norm _ _ hA hB b x).trans ?_
  rw [iteratedDeriv_const_mul _ ((contDiff_dirE (pderiv (ν, false) N) hq hw).contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedDeriv_const_mul _ ((contDiff_dirE (pderiv (ν, true) N) hq hw).contDiffAt.of_le (by exact_mod_cast le_top))]
  simp only [norm_mul, Complex.norm_I, one_mul]
  linarith [hpoly false, hpoly true]

#print axioms dirCoef_deriv_bound

/-- **`∂_t C_ν = dirCoef`**: the linearization coefficient along the truncated segment is differentiable in time with
derivative the directional coefficient along `ḃ = base_θ(ϑ_L P_j(u), ϑ_L P_j(v))`. -/
theorem time_deriv_linCoef (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ) (u v : ℝ → ℝ → ℂ) (t c d : ℝ)
    (ht : t ∈ Set.Ioo c d) (hsu : ∀ s ∈ Set.Ioo c d, ContDiff ℝ ∞ (u s)) (hsv : ∀ s ∈ Set.Ioo c d, ContDiff ℝ ∞ (v s))
    (Pu Pv : ℝ → ℂ) (hPu : ContDiff ℝ ∞ Pu) (hPv : ContDiff ℝ ∞ Pv)
    (hdu : ∀ k x, HasDerivAt (fun s => iteratedDeriv k (u s) x) (iteratedDeriv k Pu x) t)
    (hdv : ∀ k x, HasDerivAt (fun s => iteratedDeriv k (v s) x) (iteratedDeriv k Pv x) t)
    (θ : ℝ) (N : MvPolynomial (ℕ × Bool) ℂ) (ν : ℕ) (x : ℝ) :
    HasDerivAt (fun s => linCoef N (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ) ν x)
      (dirCoef N (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ) (baseθ (truncL ϑ L Pu) (truncL ϑ L Pv) θ) ν x) t := by
  have h0 := time_deriv_eval_base ϑ hϑ L u v t c d ht hsu hsv Pu Pv hPu hPv hdu hdv θ (pderiv (ν, false) N) x
  have h1 := time_deriv_eval_base ϑ hϑ L u v t c d ht hsu hsv Pu Pv hPu hPv hdu hdv θ (pderiv (ν, true) N) x
  have hsm := (h0.const_mul Complex.I).smul_const (coefCLM 1 0)
  have hsm' := (h1.const_mul Complex.I).smul_const (coefCLM 0 1)
  have hall := hsm.add hsm'
  unfold dirCoef
  rw [coefCLM_eq]
  have e : (fun s => linCoef N (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ) ν x) = fun s =>
      (Complex.I * eval (jets (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ)
        (cf (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ)) x) (pderiv (ν, false) N)) • coefCLM 1 0 +
      (Complex.I * eval (jets (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ)
        (cf (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ)) x) (pderiv (ν, true) N)) • coefCLM 0 1 := by
    funext s; rw [linCoef, coefCLM_eq]
  rw [e]
  exact hall

#print axioms time_deriv_linCoef

end NlsGge.InfiniteVolume.Hierarchy
