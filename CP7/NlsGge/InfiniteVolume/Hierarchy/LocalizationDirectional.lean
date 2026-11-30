import NlsGge.InfiniteVolume.Hierarchy.LocalizationEvalBound

/-! CP7 HI-14 (static): the directional derivative of a jet polynomial along a field `w`,
`dirE P q w (x) = ∑_{v ∈ vars P} eval(jets q x)(∂_vP) · jets(w)(x)_v` (`= d/dε|₀ eval(jets(q+εw)(x)) P`, `eval_affine_deriv`),
and the growth of its `x`-derivatives: they are `O(R^d)` when the jets of `q` and `w` of order `≤ k₀ + b` are `≤ R`
(`k₀` = maximal variable order of `P`).  With `w = ϑ_L P_j(u)` this is the size of the time derivative of a linearization
coefficient (the chain rule from `∂_t` to this directional derivative is a separate step). -/
set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

/-- the directional derivative of `x ↦ eval(jets q x) P` along `w` -/
def dirE (P : MvPolynomial (ℕ × Bool) ℂ) (q w : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ v ∈ P.vars, eval (jets q (cf q) x) (pderiv v P) * jets w (cf w) x v

theorem iteratedDeriv_iter_add (u : ℝ → ℂ) (m n : ℕ) :
    iteratedDeriv m (iteratedDeriv n u) = iteratedDeriv (n + m) u := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', ← iteratedDeriv_succ, ih (n + 1)]
    congr 1; ring

theorem dirE_deriv_bound (P : MvPolynomial (ℕ × Bool) ℂ) (k0 b : ℕ) (hk0 : ∀ w ∈ P.vars, w.1 ≤ k0) :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ q w : ℝ → ℂ, ContDiff ℝ ∞ q → ContDiff ℝ ∞ w → ∀ R : ℝ, 1 ≤ R →
      (∀ x : ℝ, ∀ v : ℕ × Bool, v.1 ≤ k0 + b → ‖jets q (cf q) x v‖ ≤ R ∧ ‖jets w (cf w) x v‖ ≤ R) →
      ∀ x : ℝ, ‖iteratedDeriv b (dirE P q w) x‖ ≤ C * R ^ d := by
  classical
  have hex : ∀ p : (ℕ × Bool) × ℕ, ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧
      (p.1 ∈ P.vars → p.2 ≤ b → ∀ (val : ℕ × Bool → ℂ) (R : ℝ), 1 ≤ R →
        (∀ v : ℕ × Bool, v.1 ≤ k0 + b → ‖val v‖ ≤ R) →
        ‖eval val (jetDer^[p.2] (pderiv p.1 P))‖ ≤ C * R ^ d) := by
    intro p
    by_cases h : p.1 ∈ P.vars ∧ p.2 ≤ b
    · have hv0 : ∀ w ∈ (pderiv p.1 P).vars, w.1 ≤ k0 := fun w hw => hk0 w (vars_pderiv_subset P p.1 hw)
      have hv := jetDer_iter_vars_order hv0 p.2
      obtain ⟨C, d, hC, hb⟩ := eval_bound_order (jetDer^[p.2] (pderiv p.1 P)) (k0 + b)
        (fun w hw => (hv w hw).trans (by omega))
      exact ⟨C, d, hC, fun _ _ => hb⟩
    · exact ⟨0, 0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose C d hC hbd using hex
  set T : Finset ((ℕ × Bool) × ℕ) := P.vars ×ˢ Finset.range (b + 1) with hT
  set Ct : ℝ := ∑ p ∈ T, (b.choose p.2 : ℝ) * C p with hCt
  set dt : ℕ := T.sup d + 1 with hdt
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (hC p)
  refine ⟨Ct, dt, hCt0, fun q w hq hw R hR hjets x => ?_⟩
  have hA : ∀ v : ℕ × Bool, ContDiff ℝ ∞ (fun y => eval (jets q (cf q) y) (pderiv v P)) := fun v =>
    contDiff_eval_jets hq _
  have hB : ∀ v : ℕ × Bool, ContDiff ℝ ∞ (fun y => jets w (cf w) y v) := fun v => contDiff_jets_x hw v
  have hfun : dirE P q w = fun y => ∑ v ∈ P.vars,
      (fun y => eval (jets q (cf q) y) (pderiv v P)) y * (fun y => jets w (cf w) y v) y := rfl
  rw [hfun, iteratedDeriv_fun_sum (fun v _ => ((hA v).mul (hB v)).contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ v ∈ P.vars, ‖iteratedDeriv b (fun y => eval (jets q (cf q) y) (pderiv v P) * jets w (cf w) y v) x‖ ≤
      ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) * C (v, i) * R ^ (T.sup d + 1) := by
    intro v hv
    rw [show (fun y => eval (jets q (cf q) y) (pderiv v P) * jets w (cf w) y v) =
      (fun y => eval (jets q (cf q) y) (pderiv v P)) * (fun y => jets w (cf w) y v) from rfl,
      iteratedDeriv_mul ((hA v).contDiffAt.of_le (by exact_mod_cast le_top))
        ((hB v).contDiffAt.of_le (by exact_mod_cast le_top))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hi' : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul, norm_mul]
    have h1 : ‖(b.choose i : ℂ)‖ = (b.choose i : ℝ) := by simp
    have h2 : ‖iteratedDeriv i (fun y => eval (jets q (cf q) y) (pderiv v P)) x‖ ≤ C (v, i) * R ^ d (v, i) := by
      rw [iteratedDeriv_eval_jets hq i]
      exact hbd (v, i) hv hi' _ R hR (fun u hu => (hjets x u hu).1)
    have h3 : ‖iteratedDeriv (b - i) (fun y => jets w (cf w) y v) x‖ ≤ R := by
      have : (fun y => jets w (cf w) y v) = iteratedDeriv v.1 (if v.2 then cf w else w) := by
        funext y; rcases v with ⟨k, bb⟩; cases bb <;> simp [jets]
      rw [this, iteratedDeriv_iter_add]
      have hk : v.1 ≤ k0 := hk0 v hv
      have := (hjets x (v.1 + (b - i), v.2) (by omega)).2
      rcases v with ⟨k, bb⟩
      cases bb
      · simpa [jets] using this
      · simpa [jets] using this
    have hdi : d (v, i) ≤ T.sup d := Finset.le_sup (f := d) (by simp [hT, hv, Finset.mem_range]; omega)
    have h4 : R ^ d (v, i) ≤ R ^ (T.sup d) := pow_le_pow_right₀ hR hdi
    rw [h1]
    calc (b.choose i : ℝ) * ‖iteratedDeriv i (fun y => eval (jets q (cf q) y) (pderiv v P)) x‖ *
          ‖iteratedDeriv (b - i) (fun y => jets w (cf w) y v) x‖
        ≤ (b.choose i : ℝ) * (C (v, i) * R ^ (T.sup d)) * R :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h4 (hC _))) (by positivity))
            h3 (norm_nonneg _) (by have := hC (v, i); positivity)
      _ = (b.choose i : ℝ) * C (v, i) * R ^ (T.sup d + 1) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_product']
  have : ∑ p ∈ P.vars ×ˢ Finset.range (b + 1), (b.choose p.2 : ℝ) * C p * R ^ (T.sup d + 1) =
      Ct * R ^ dt := by
    rw [hCt, Finset.sum_mul]
  exact this.le

#print axioms dirE_deriv_bound

end NlsGge.InfiniteVolume.Hierarchy
