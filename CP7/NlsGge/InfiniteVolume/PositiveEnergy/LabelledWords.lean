import NlsGge.InfiniteVolume.PositiveEnergy.FourierWords

/-!
# MO-15 adapters (A2, E0): power of the finite-plane operator as a sum over labelled letter words

Proof-internal helper of `thm:MO-15`.  `𝒜_u^m h = ∑_{w : Fin m → Letter ι} (fold of the letters of w) h`
for `u = ∑_n c_n e^{iξ_n x}` and smooth `h`.
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement

noncomputable section

/-- Letters of the finite-plane expansion: `none` is the diagonal derivative, `some (n, true)` the
up multiplication by `c_n e^{iξ_n x}`, `some (n, false)` the down multiplication by
`\bar c_n e^{-iξ_n x}`. -/
abbrev Letter (ι : Type*) := Option (ι × Bool)

def letterOp {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) : Letter ι → GradedField → GradedField
  | none, h => diagOp h
  | some (n, true), h => fun k x => c n * upOp (ξ n) h k x
  | some (n, false), h => fun k x => conj (c n) * downOp (-ξ n) h k x

/-- all grades smooth -/
def GoodField (h : GradedField) : Prop := ∀ k, ContDiff ℝ ∞ (h k)

theorem contDiff_planeWave (q : ℝ) : ContDiff ℝ ∞ (planeWave q) := by
  unfold planeWave
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

theorem GoodField.lowerGrade {h : GradedField} (hh : GoodField h) (k : ℕ) :
    ContDiff ℝ ∞ (lowerGrade h k) := by
  cases k with
  | zero => exact contDiff_const
  | succ k => exact hh k

theorem GoodField.of_letterOp {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (a : Letter ι) {h : GradedField}
    (hh : GoodField h) : GoodField (letterOp c ξ a h) := by
  intro k
  rcases a with _ | ⟨n, _ | _⟩
  · exact contDiff_const.mul (contDiff_deriv_of_contDiff (hh k))
  · exact contDiff_const.mul ((contDiff_planeWave _).mul (hh (k + 1)))
  · exact contDiff_const.mul ((contDiff_planeWave _).mul (hh.lowerGrade k))

theorem GoodField.of_foldl {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (l : List (Letter ι)) {h : GradedField}
    (hh : GoodField h) : GoodField (l.foldl (fun g a => letterOp c ξ a g) h) := by
  induction l generalizing h with
  | nil => exact hh
  | cons a l ih => exact ih (hh.of_letterOp c ξ a)

/-- `𝒜_u` is additive over finite families of smooth fields. -/
theorem zeroBasedOperator_sum {α : Type*} (u : ℝ → ℂ) (s : Finset α) (h : α → GradedField)
    (hh : ∀ a ∈ s, GoodField (h a)) (k : ℕ) (x : ℝ) :
    zeroBasedOperator u (fun k x => ∑ a ∈ s, h a k x) k x =
      ∑ a ∈ s, zeroBasedOperator u (h a) k x := by
  have hd : deriv (fun y => ∑ a ∈ s, h a k y) x = ∑ a ∈ s, deriv (h a k) x :=
    deriv_fun_sum fun a ha => ((hh a ha k).differentiable (by simp)) x
  have hl : lowerGrade (fun k x => ∑ a ∈ s, h a k x) k x = ∑ a ∈ s, lowerGrade (h a) k x := by
    cases k <;> simp [Hierarchy.Positive.lowerGrade]
  simp only [Hierarchy.Positive.zeroBasedOperator]
  rw [hd, hl]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- Sum over words of the letter folds. -/
def wordSum {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) [Fintype ι] (m : ℕ) (h : GradedField) : GradedField :=
  fun k x => ∑ w : Fin m → Letter ι,
    ((List.ofFn w).foldl (fun g a => letterOp c ξ a g) h) k x

theorem GoodField.of_wordSum {ι : Type*} [Fintype ι] (c : ι → ℂ) (ξ : ι → ℝ) (m : ℕ) {h : GradedField}
    (hh : GoodField h) : GoodField (wordSum c ξ m h) := by
  intro k
  have : (fun x => ∑ w : Fin m → Letter ι,
      ((List.ofFn w).foldl (fun g a => letterOp c ξ a g) h) k x) =
      ∑ w : Fin m → Letter ι, ((List.ofFn w).foldl (fun g a => letterOp c ξ a g) h) k := by
    funext x; simp [Finset.sum_apply]
  show ContDiff ℝ ∞ (fun x => ∑ w : Fin m → Letter ι,
      ((List.ofFn w).foldl (fun g a => letterOp c ξ a g) h) k x)
  exact ContDiff.sum fun w _ => (hh.of_foldl c ξ _) k

theorem zeroBasedOperator_fourier_letters {ι : Type*} [Fintype ι] (c : ι → ℂ) (ξ : ι → ℝ)
    (g : GradedField) (k : ℕ) (x : ℝ) :
    zeroBasedOperator (fourierSeries c ξ) g k x = ∑ a : Letter ι, letterOp c ξ a g k x := by
  rw [zeroBasedOperator_fourier, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, letterOp]
  rw [Finset.sum_add_distrib]
  ring

/-- E0: `𝒜_u^m h` is the sum over all `m`-letter words. -/
theorem iterate_zeroBasedOperator_fourier {ι : Type*} [Fintype ι] (c : ι → ℂ) (ξ : ι → ℝ)
    (m : ℕ) {h : GradedField} (hh : GoodField h) :
    (zeroBasedOperator (fourierSeries c ξ))^[m] h = wordSum c ξ m h := by
  induction m with
  | zero =>
      funext k x
      simp [wordSum]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      funext k x
      change zeroBasedOperator (fourierSeries c ξ) (fun k x => ∑ w : Fin m → Letter ι,
        ((List.ofFn w).foldl (fun g a => letterOp c ξ a g) h) k x) k x = _
      rw [zeroBasedOperator_sum _ _ _ (fun w _ => hh.of_foldl c ξ _)]
      simp_rw [zeroBasedOperator_fourier_letters]
      unfold wordSum
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Letter ι))) _ _ ?_
      rintro ⟨w, a⟩
      simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
      have hs : List.ofFn ((Fin.snocEquiv fun _ => Letter ι) (a, w)) = (List.ofFn w).concat a := by
        rw [List.ofFn_succ']
        simp [Fin.snocEquiv]
      rw [hs, List.concat_eq_append, List.foldl_append]
      rfl

/-! ### Pure-wave state machine -/

/-- complex-coefficient pure wave at grade `g`: `a e^{iqx}` -/
def cpw (g : ℕ) (a : ℂ) (q : ℝ) : GradedField := fun m x => if m = g then a * planeWave q x else 0

/-- `(grade, coefficient, frequency)` -/
abbrev WState := ℕ × ℂ × ℝ

/-- the state after a letter; `none` is the zero field (a down step at grade zero). -/
def stepL {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) : Letter ι → WState → Option WState
  | none, (g, a, q) => some (g, ((-(q / ((g : ℝ) + 1)) : ℝ) : ℂ) * a, q)
  | some (n, true), (g, a, q) => some (g + 1, c n * a, q + ξ n)
  | some (n, false), (g, a, q) => if g = 0 then none else some (g - 1, conj (c n) * a, q + -ξ n)

/-- field of an optional state -/
def stWave : Option WState → GradedField
  | none => fun _ _ => 0
  | some (g, a, q) => cpw g a q

theorem letterOp_zero {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (a : Letter ι) :
    letterOp c ξ a (fun _ _ => 0) = fun _ _ => 0 := by
  rcases a with _ | ⟨n, _ | _⟩ <;> funext k x <;>
    simp [letterOp, diagOp, upOp, downOp, Hierarchy.Positive.lowerGrade]
  cases k <;> simp [Hierarchy.Positive.lowerGrade]

theorem foldl_letterOp_zero {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (l : List (Letter ι)) :
    l.foldl (fun g a => letterOp c ξ a g) (fun _ _ => 0) = fun _ _ => 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, letterOp_zero, ih]

theorem diagOp_cpw (g : ℕ) (a : ℂ) (q : ℝ) :
    diagOp (cpw g a q) = cpw g (((-(q / ((g : ℝ) + 1)) : ℝ) : ℂ) * a) q := by
  funext m x
  by_cases hm : m = g
  · subst hm
    have hp : cpw m a q m = fun y => a * planeWave q y := by funext y; simp [cpw]
    simp only [diagOp, hp, cpw, if_true]
    rw [((hasDerivAt_planeWave _ x).const_mul a).deriv]
    push_cast
    have hn : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp
    linear_combination a * (q : ℂ) * planeWave q x * Complex.I_sq
  · have he : cpw g a q m = fun _ => 0 := by funext y; simp [cpw, hm]
    simp [diagOp, he, cpw, hm]

theorem upOp_cpw (ν : ℝ) (g : ℕ) (a : ℂ) (q : ℝ) :
    upOp ν (cpw g a q) = cpw (g + 1) a (q + ν) := by
  funext m x
  cases m with
  | zero => simp [upOp, Hierarchy.Positive.lowerGrade, cpw]
  | succ m =>
      simp only [upOp, Hierarchy.Positive.lowerGrade, cpw, Nat.add_right_cancel_iff,
        planeWave_add]
      split_ifs <;> ring

theorem downOp_cpw (ν : ℝ) (g : ℕ) (a : ℂ) (q : ℝ) :
    downOp ν (cpw g a q) = if g = 0 then (fun _ _ => 0) else cpw (g - 1) a (q + ν) := by
  funext m x
  by_cases hg : g = 0
  · subst hg
    simp [downOp, cpw]
  · simp only [hg, if_false, downOp, cpw]
    have : m + 1 = g ↔ m = g - 1 := by omega
    simp only [this, planeWave_add]
    split_ifs <;> ring

theorem letterOp_cpw {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (a : Letter ι) (s : WState) :
    letterOp c ξ a (cpw s.1 s.2.1 s.2.2) = stWave (stepL c ξ a s) := by
  obtain ⟨g, b, q⟩ := s
  rcases a with _ | ⟨n, _ | _⟩
  · simp only [letterOp, stepL, stWave, diagOp_cpw]
  · funext k x
    simp only [letterOp, stepL, stWave, downOp_cpw]
    by_cases hg : g = 0
    · simp [hg]
    · simp only [hg, if_false, cpw]
      split_ifs <;> ring
  · funext k x
    simp only [letterOp, stepL, stWave, upOp_cpw, cpw]
    split_ifs <;> ring

/-- the state after a word -/
def evalL {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (l : List (Letter ι)) (s : Option WState) :
    Option WState :=
  l.foldl (fun s a => s.bind (stepL c ξ a)) s

theorem evalL_none {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (l : List (Letter ι)) :
    evalL c ξ l none = none := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem evalL_cons {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (a : Letter ι) (l : List (Letter ι))
    (s : Option WState) : evalL c ξ (a :: l) s = evalL c ξ l (s.bind (stepL c ξ a)) := rfl

theorem foldl_letterOp_stWave {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (l : List (Letter ι))
    (s : Option WState) :
    l.foldl (fun g a => letterOp c ξ a g) (stWave s) = stWave (evalL c ξ l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
      rw [List.foldl_cons, evalL_cons]
      cases s with
      | none =>
          rw [show (none : Option WState).bind (stepL c ξ a) = none from rfl, evalL_none]
          simp only [stWave, letterOp_zero, foldl_letterOp_zero]
      | some s =>
          obtain ⟨g, b, q⟩ := s
          have h1 := letterOp_cpw c ξ a (g, b, q)
          have h2 : stWave (some (g, b, q)) = cpw g b q := rfl
          rw [h2, h1]
          exact ih (stepL c ξ a (g, b, q))

end

end FourierWords
end NlsGge.Hierarchy.Positive
