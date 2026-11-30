import NlsGge.Hierarchy.Positive.Definitions

set_option autoImplicit false
open scoped ComplexConjugate

namespace NlsGge.Hierarchy.Positive
namespace DerivativePlacement

open Finset.HasAntidiagonal

-- A Fourier assignment labels the seed and all 2k multiplication factors.
-- Frequencies are already signed: barred factors carry the negative frequency.
noncomputable def planeWave (xi : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (xi : ℂ) * (x : ℂ))

noncomputable def suffixFrequency (xi : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (s + 1), xi t

-- Every letter is an actual diagonal differential operator or one of the
-- two multiplication/grade-shift summands of zeroBasedOperator. A `some r`
-- labels the r-th off-diagonal operation, in application order from the seed.
noncomputable def letterAction {k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ)
    (letter : Option (Fin (2 * k))) (h : GradedField) : GradedField :=
  match letter with
  | none => fun m x => Complex.I / ((m : ℂ) + 1) * deriv (h m) x
  | some r =>
      if grade (r.val + 1) = grade r.val + 1 then
        fun m x => planeWave (xi (r.val + 1)) x * lowerGrade h m x
      else
        fun m x => planeWave (xi (r.val + 1)) x * h (m + 1) x

-- Finite raw operator words; diagonal letters have NOT been deleted or
-- replaced by numerical weights in this carrier.
def words (n k : ℕ) : Finset (Fin (2 * n) → Option (Fin (2 * k))) :=
  Finset.univ.filter fun w => (List.ofFn w).filterMap id = List.finRange (2 * k)

noncomputable def wordAction {n k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ)
    (w : Fin (2 * n) → Option (Fin (2 * k))) : GradedField :=
  (List.ofFn w).foldl (fun h letter => letterAction grade xi letter h)
    (fun m x => if m = 0 then planeWave (xi 0) x else 0)

-- This numerical recurrence is asserted to equal the actual differential
-- word's multiplier in the theorem below; that identity is a proof obligation.
noncomputable def multiplier {n k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ)
    (w : Fin (2 * n) → Option (Fin (2 * k))) : ℝ :=
  ((List.ofFn w).foldl (fun state letter =>
    match letter with
    | none => (state.1,
        -(suffixFrequency xi state.1 / ((grade state.1 : ℝ) + 1)) * state.2)
    | some _ => (state.1 + 1, state.2)) (0, (1 : ℝ))).2


/-! Concrete plane-wave calculations used to evaluate raw operator words. -/

noncomputable def pureWave (g : ℕ) (c q : ℝ) : GradedField :=
  fun m x => if m = g then (c : ℂ) * planeWave q x else 0

noncomputable def scalarStep (grade : ℕ → ℕ) (xi : ℕ → ℝ) {k : ℕ}
    (state : ℕ × ℝ) (letter : Option (Fin (2 * k))) : ℕ × ℝ :=
  match letter with
  | none => (state.1,
      -(suffixFrequency xi state.1 / ((grade state.1 : ℝ) + 1)) * state.2)
  | some _ => (state.1 + 1, state.2)

theorem hasDerivAt_planeWave (q x : ℝ) :
    HasDerivAt (planeWave q) (Complex.I * (q : ℂ) * planeWave q x) x := by
  have h := ((hasDerivAt_id (x : ℂ)).const_mul (Complex.I * (q : ℂ))).cexp
  change HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)))
    (Complex.I * (q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) x
  convert h.comp_ofReal using 1 <;> simp only [id_eq] <;> ring

theorem planeWave_add (p q x : ℝ) :
    planeWave (p + q) x = planeWave p x * planeWave q x := by
  simp only [planeWave, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

theorem suffixFrequency_zero (xi : ℕ → ℝ) : suffixFrequency xi 0 = xi 0 := by
  simp only [suffixFrequency, zero_add, Finset.sum_range_one]

theorem suffixFrequency_succ (xi : ℕ → ℝ) (s : ℕ) :
    suffixFrequency xi (s + 1) = suffixFrequency xi s + xi (s + 1) := by
  exact Finset.sum_range_succ _ _

theorem letterAction_none_pureWave {k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ)
    (s : ℕ) (c : ℝ) :
    letterAction (k := k) grade xi none (pureWave (grade s) c (suffixFrequency xi s)) =
      pureWave (grade s) (-(suffixFrequency xi s / ((grade s : ℝ) + 1)) * c)
        (suffixFrequency xi s) := by
  funext m x
  by_cases hm : m = grade s
  · subst m
    simp only [letterAction]
    have hp : pureWave (grade s) c (suffixFrequency xi s) (grade s) =
        (fun y => (c : ℂ) * planeWave (suffixFrequency xi s) y) := by
      funext y
      simp [pureWave]
    rw [hp]
    simp only [pureWave, ite_true, eq_self]
    change Complex.I / ((grade s : ℂ) + 1) *
      deriv (fun y => (c : ℂ) * planeWave (suffixFrequency xi s) y) x =
      ((-(suffixFrequency xi s / ((grade s : ℝ) + 1)) * c : ℝ) : ℂ) *
        planeWave (suffixFrequency xi s) x
    rw [((hasDerivAt_planeWave _ x).const_mul (c : ℂ)).deriv]
    push_cast
    have hn : (grade s : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show (grade s : ℝ) + 1 ≠ 0 by positivity)
    field_simp
    linear_combination (c : ℂ) * (suffixFrequency xi s : ℂ) *
      planeWave (suffixFrequency xi s) x * Complex.I_sq
  · have he : pureWave (grade s) c (suffixFrequency xi s) m = 0 := by
      funext y
      exact ite_eq_right_iff.mpr (fun h => (hm h).elim)
    change Complex.I / ((m : ℂ) + 1) *
      deriv (pureWave (grade s) c (suffixFrequency xi s) m) x =
      pureWave (grade s) _ _ m x
    rw [he]
    simp [pureWave, hm]

theorem letterAction_some_pureWave {k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ)
    (r : Fin (2 * k)) (c : ℝ)
    (hstep : grade (r.val + 1) = grade r.val + 1 ∨
      grade r.val = grade (r.val + 1) + 1) :
    letterAction grade xi (some r) (pureWave (grade r.val) c (suffixFrequency xi r.val)) =
      pureWave (grade (r.val + 1)) c (suffixFrequency xi (r.val + 1)) := by
  funext m x
  have hw := planeWave_add (suffixFrequency xi r.val) (xi (r.val + 1)) x
  rw [← suffixFrequency_succ] at hw
  rcases hstep with hu | hd
  · simp only [letterAction, if_pos hu, pureWave]
    cases m with
    | zero => simp only [lowerGrade, pureWave, hu, Nat.succ_ne_zero, Ne.symm (Nat.succ_ne_zero _),
        if_false, mul_zero]
    | succ m =>
      simp only [lowerGrade, pureWave, hu, Nat.add_right_cancel_iff, hw]
      split_ifs <;> ring
  · have hnu : ¬grade (r.val + 1) = grade r.val + 1 := by omega
    simp only [letterAction, if_neg hnu, pureWave, hw]
    have he : m + 1 = grade r.val ↔ m = grade (r.val + 1) := by omega
    simp only [he]
    split_ifs <;> ring

/-- Evaluate a list whose off-diagonal labels occur consecutively from `s`.
The proof retains the real differential operations at every letter. -/
theorem foldl_action_pureWave {k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ)
    (hstep : ∀ r : ℕ, r < 2 * k →
      grade (r + 1) = grade r + 1 ∨ grade r = grade (r + 1) + 1)
    (l : List (Option (Fin (2 * k)))) (s t : ℕ) (c : ℝ)
    (horder : (l.filterMap id).map Fin.val = List.range' s t) :
    ∃ c' : ℝ,
      l.foldl (scalarStep grade xi) (s, c) = (s + t, c') ∧
      l.foldl (fun h letter => letterAction grade xi letter h)
          (pureWave (grade s) c (suffixFrequency xi s)) =
        pureWave (grade (s + t)) c' (suffixFrequency xi (s + t)) := by
  induction l generalizing s t c with
  | nil =>
      have ht : t = 0 := by simpa using (congrArg List.length horder).symm
      subst t
      exact ⟨c, rfl, rfl⟩
  | cons letter l ih =>
      cases letter with
      | none =>
          have ho : (l.filterMap id).map Fin.val = List.range' s t := horder
          obtain ⟨c', hc', ha⟩ := ih s t
            (-(suffixFrequency xi s / ((grade s : ℝ) + 1)) * c) ho
          refine ⟨c', ?_, ?_⟩
          · exact hc'
          · simpa only [List.foldl_cons, letterAction_none_pureWave] using ha
      | some r =>
          cases t with
          | zero => simp at horder
          | succ t =>
              have ho : r.val = s ∧ (l.filterMap id).map Fin.val =
                  List.range' (s + 1) t := by
                simpa only [List.filterMap_cons, id_eq, List.map_cons,
                  List.range'_succ, List.cons.injEq] using horder
              obtain ⟨c', hc', ha⟩ := ih (s + 1) t c ho.2
              refine ⟨c', ?_, ?_⟩
              · simpa only [List.foldl_cons, scalarStep, Nat.add_assoc,
                  Nat.add_left_comm, Nat.add_comm] using hc'
              · rw [List.foldl_cons]
                have hs := letterAction_some_pureWave grade xi r c (hstep r.val r.isLt)
                rw [ho.1] at hs
                rw [hs]
                simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ha

/-- The actual differential-word identity, for each raw finite word. -/
theorem wordAction_eq_multiplier (n k : ℕ) (grade : ℕ → ℕ)
    (xi : ℕ → ℝ) (hstart : grade 0 = 0) (hend : grade (2 * k) = 0)
    (hstep : ∀ r : ℕ, r < 2 * k →
      grade (r + 1) = grade r + 1 ∨ grade r = grade (r + 1) + 1)
    (v : Fin (2 * n) → Option (Fin (2 * k))) (hv : v ∈ words n k) (x : ℝ) :
    wordAction grade xi v 0 x =
      (multiplier grade xi v : ℂ) * planeWave (suffixFrequency xi (2 * k)) x := by
  have hv' : (List.ofFn v).filterMap id = List.finRange (2 * k) :=
    (Finset.mem_filter.mp hv).2
  have ho : (((List.ofFn v).filterMap id).map Fin.val) = List.range' 0 (2 * k) := by
    rw [hv']
    apply List.ext_getElem <;> simp
  obtain ⟨c', hc', ha⟩ := foldl_action_pureWave grade xi hstep (List.ofFn v) 0 (2 * k) 1 ho
  have hm : multiplier grade xi v = c' := congrArg Prod.snd hc'
  have hs : pureWave (grade 0) 1 (suffixFrequency xi 0) =
      (fun m x => if m = 0 then planeWave (xi 0) x else 0) := by
    funext m x
    simp [pureWave, hstart, suffixFrequency_zero]
  rw [hs] at ha
  change (List.ofFn v).foldl (fun h letter => letterAction grade xi letter h)
      (fun m x => if m = 0 then planeWave (xi 0) x else 0) 0 x = _
  rw [ha, hm]
  simp [pureWave, hend]

/-- Coefficients of one formal geometric factor. This is a formal identity;
no analytic summability or division by a possibly divergent sum is used. -/
theorem coeff_inv_one_sub_C_mul_X (a : ℝ) (d : ℕ) :
    PowerSeries.coeff d (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℝ)⁻¹ = a ^ d := by
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one ℝ)
  have hp : PowerSeries.mk (fun n => a ^ n) *
      (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℝ) = 1 := by
    simpa only [map_mul, map_sub, map_one, PowerSeries.rescale_X,
      PowerSeries.rescale_mk, Pi.one_apply, mul_one] using h
  have hc : PowerSeries.constantCoeff
      (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℝ) ≠ 0 := by simp
  rw [← (PowerSeries.eq_inv_iff_mul_eq_one hc).mpr hp, PowerSeries.coeff_mk]

/-- The weak-composition sum is exactly the coefficient of the product
of formal geometric series. -/
theorem composition_sum_eq_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (d : ℕ) :
    (∑ a ∈ Finset.piAntidiag (Finset.univ : Finset ι) d,
      ∏ r : ι, w r ^ a r) =
    PowerSeries.coeff d
      (∏ r : ι, (1 - PowerSeries.C (w r) * PowerSeries.X : PowerSeries ℝ)⁻¹) := by
  rw [PowerSeries.coeff_prod]
  simp only [coeff_inv_one_sub_C_mul_X, Finset.finsuppAntidiag, Finset.sum_map]
  change (∑ a ∈ Finset.piAntidiag (Finset.univ : Finset ι) d, ∏ r, w r ^ a r) =
    ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset ι) d).attach, ∏ r, w r ^ a.val r
  exact (Finset.sum_attach _ (fun a : ι → ℕ => ∏ r, w r ^ a r)).symm

/-- The exact binomial comparison in the second source bound. -/
theorem choose_double_sub_le (n k : ℕ) (hkn : k ≤ n) :
    ((2 * n - k).choose k : ℝ) ≤ (2 : ℝ) ^ k * (n.choose k : ℝ) := by
  have hd : (2 * n - k).descFactorial k ≤ 2 ^ k * n.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    have he : 2 ^ k * ∏ i ∈ Finset.range k, (n - i) =
        ∏ i ∈ Finset.range k, (2 * (n - i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [he]
    apply Finset.prod_le_prod'
    intro i hi
    have hi' : i < k := Finset.mem_range.mp hi
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose] at hd
  have hdc : (k.factorial : ℝ) * ((2 * n - k).choose k : ℝ) ≤
      (2 : ℝ) ^ k * ((k.factorial : ℝ) * (n.choose k : ℝ)) := by exact_mod_cast hd
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  exact (mul_le_mul_iff_right₀ hf).mp (by simpa only [mul_left_comm] using hdc)

theorem second_uniform_bound (n k : ℕ) (hkn : k ≤ n) (R : ℝ) (hR : 0 ≤ R) :
    (4 : ℝ) ^ k * ((2 * n - 2 * k + k).choose k : ℝ) * R ^ (2 * n - 2 * k) ≤
      (8 : ℝ) ^ k * (n.choose k : ℝ) * R ^ (2 * n - 2 * k) := by
  have he : 2 * n - 2 * k + k = 2 * n - k := by omega
  rw [he]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (choose_double_sub_le n k hkn) (by positivity : 0 ≤ (4 : ℝ) ^ k))
    (pow_nonneg hR (2 * n - 2 * k))
  have hp : (8 : ℝ) ^ k = 4 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  simpa only [hp, mul_assoc] using h

/-- A pair of geometric factors with one divisor at least two has
coefficients at most `2 R^d`. -/
theorem geometric_pair_sum_bound (a b R : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hR : 0 ≤ R) (haR : a ≤ R) (hbR : b ≤ R / 2) (d : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, a ^ p.1 * b ^ p.2) ≤ 2 * R ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      calc
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (d + 1), a ^ p.1 * b ^ p.2) =
            a ^ (d + 1) + b * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, a ^ p.1 * b ^ p.2 := by
          rw [Finset.Nat.sum_antidiagonal_succ']
          simp only [pow_zero, mul_one, pow_succ, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro p hp
          ring
        _ ≤ R ^ (d + 1) + (R / 2) * (2 * R ^ d) := by
          exact add_le_add (pow_le_pow_left₀ ha haR _)
            (mul_le_mul hbR ih (by positivity) (by positivity))
        _ = 2 * R ^ (d + 1) := by ring

theorem coeff_geometric_pair_bound (a b R : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hR : 0 ≤ R) (haR : a ≤ R) (hbR : b ≤ R)
    (hsmall : a ≤ R / 2 ∨ b ≤ R / 2) (d : ℕ) :
    PowerSeries.coeff d
      ((1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℝ)⁻¹ *
       (1 - PowerSeries.C b * PowerSeries.X : PowerSeries ℝ)⁻¹) ≤ 2 * R ^ d := by
  rw [PowerSeries.coeff_mul]
  simp only [coeff_inv_one_sub_C_mul_X]
  rcases hsmall with h | h
  · rw [← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap, mul_comm]
    simpa only [mul_comm] using geometric_pair_sum_bound b a R hb ha hR hbR h d
  · exact geometric_pair_sum_bound a b R ha hb hR haR h d

theorem coeff_geometric_product_nonneg (a : ℕ → ℝ) (M : ℕ)
    (ha : ∀ r < M, 0 ≤ a r) (d : ℕ) :
    0 ≤ PowerSeries.coeff d
      (∏ r ∈ Finset.range M, (1 - PowerSeries.C (a r) * PowerSeries.X : PowerSeries ℝ)⁻¹) := by
  induction M generalizing d with
  | zero => simp only [Finset.prod_range_zero, PowerSeries.coeff_one]; split_ifs <;> positivity
  | succ M ih =>
      rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
      apply Finset.sum_nonneg
      intro p hp
      rw [coeff_inv_one_sub_C_mul_X]
      exact mul_nonneg (ih (fun r hr => ha r (by omega)) p.1) (pow_nonneg (ha M (by omega)) _)

/-- Pairing consecutive slots proves a slightly stronger `2^k` estimate.
Each pair contains a positive grade because the path has unit steps. -/
theorem coeff_geometric_product_bound (a : ℕ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (k : ℕ) (ha : ∀ r < 2 * k + 1, 0 ≤ a r ∧ a r ≤ R)
    (hp : ∀ r < k, a (2 * r + 1) ≤ R / 2 ∨ a (2 * r + 2) ≤ R / 2)
    (d : ℕ) :
    PowerSeries.coeff d
      (∏ r ∈ Finset.range (2 * k + 1),
        (1 - PowerSeries.C (a r) * PowerSeries.X : PowerSeries ℝ)⁻¹) ≤
      (2 : ℝ) ^ k * ((d + k).choose k : ℝ) * R ^ d := by
  induction k generalizing d with
  | zero =>
      simp only [mul_zero, zero_add, Finset.prod_range_one, coeff_inv_one_sub_C_mul_X,
        pow_zero, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      exact pow_le_pow_left₀ (ha 0 (by omega)).1 (ha 0 (by omega)).2 d
  | succ k ih =>
      have he : 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 := by omega
      rw [he, Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc,
        PowerSeries.coeff_mul]
      have hsmall := hp k (by omega)
      calc
        _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            ((2 : ℝ) ^ (k + 1) * R ^ d) * ((p.1 + k).choose k : ℝ) := by
          apply Finset.sum_le_sum
          intro p hpd
          have hpd' := Finset.HasAntidiagonal.mem_antidiagonal.mp hpd
          have hi := ih (fun r hr => ha r (by omega)) (fun r hr => hp r (by omega)) p.1
          have hj := coeff_geometric_pair_bound (a (2 * k + 1)) (a (2 * k + 2)) R
            (ha _ (by omega)).1 (ha _ (by omega)).1 hR
            (ha _ (by omega)).2 (ha _ (by omega)).2 hsmall p.2
          have hn : 0 ≤ PowerSeries.coeff p.2
              ((1 - PowerSeries.C (a (2 * k + 1)) * PowerSeries.X : PowerSeries ℝ)⁻¹ *
               (1 - PowerSeries.C (a (2 * k + 2)) * PowerSeries.X : PowerSeries ℝ)⁻¹) := by
            rw [PowerSeries.coeff_mul]
            apply Finset.sum_nonneg
            intro v hv
            simp only [coeff_inv_one_sub_C_mul_X]
            exact mul_nonneg (pow_nonneg (ha _ (by omega)).1 _) (pow_nonneg (ha _ (by omega)).1 _)
          have hh := mul_le_mul hi hj hn (by positivity)
          convert hh using 1
          rw [pow_succ, ← hpd', pow_add]
          ring
        _ = (2 : ℝ) ^ (k + 1) * ((d + (k + 1)).choose (k + 1) : ℝ) * R ^ d := by
          rw [← Finset.mul_sum]
          have hs : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, ((p.1 + k).choose k : ℝ)) =
              ((d + k + 1).choose (k + 1) : ℝ) := by
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
            exact_mod_cast Nat.sum_range_add_choose d k
          rw [hs]
          simp only [Nat.add_assoc]
          ring

/-- Insert exactly the specified number of diagonal letters in every gap. -/
def insertNones {α : Type*} : (l : List α) → (Fin (l.length + 1) → ℕ) → List (Option α)
  | [], a => List.replicate (a 0) none
  | x :: l, a => List.replicate (a 0) none ++ some x :: insertNones l (fun i => a i.succ)

theorem filterMap_insertNones {α : Type*} (l : List α) (a : Fin (l.length + 1) → ℕ) :
    (insertNones l a).filterMap id = l := by
  induction l with
  | nil => simp [insertNones]
  | cons x l ih =>
      simp only [insertNones, List.filterMap_append]
      have hn : (List.replicate (a 0) (none : Option α)).filterMap id = [] := by simp
      rw [hn]
      change x :: (insertNones l (fun i => a i.succ)).filterMap id = x :: l
      rw [ih]

theorem length_insertNones {α : Type*} (l : List α) (a : Fin (l.length + 1) → ℕ) :
    (insertNones l a).length = l.length + ∑ i, a i := by
  induction l with
  | nil => simp [insertNones, Fin.sum_univ_succ]
  | cons x l ih =>
      simp only [insertNones, List.length_append, List.length_replicate, List.length_cons,
        ih, Fin.sum_univ_succ]
      omega

theorem replicate_none_some_inj {α : Type*} (i j : ℕ) (x y : α)
    (l m : List (Option α))
    (h : List.replicate i none ++ some x :: l = List.replicate j none ++ some y :: m) :
    i = j ∧ x = y ∧ l = m := by
  induction i generalizing j with
  | zero =>
      cases j with
      | zero => simpa using h
      | succ j => simp only [List.replicate_zero, List.replicate_succ, List.cons_append, List.nil_append, List.cons.injEq, reduceCtorEq, false_and] at h
  | succ i ih =>
      cases j with
      | zero => simp only [List.replicate_zero, List.replicate_succ, List.cons_append, List.nil_append, List.cons.injEq, reduceCtorEq, false_and] at h
      | succ j =>
          have hh := ih j (by simpa only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] using h)
          exact ⟨congrArg Nat.succ hh.1, hh.2⟩

theorem insertNones_injective {α : Type*} (l : List α) :
    Function.Injective (insertNones l) := by
  induction l with
  | nil =>
      intro a b h
      have he : a 0 = b 0 := by simpa [insertNones] using congrArg List.length h
      funext i
      exact Fin.cases he (fun j => Fin.elim0 j) i
  | cons x l ih =>
      intro a b h
      obtain ⟨h0, _, ht⟩ := replicate_none_some_inj (a 0) (b 0) x x _ _ h
      have he := ih ht
      funext i
      exact Fin.cases h0 (fun j => congrFun he j) i

theorem exists_insertNones {α : Type*} (l : List α) (v : List (Option α))
    (hv : v.filterMap id = l) : ∃ a, insertNones l a = v := by
  induction l generalizing v with
  | nil =>
      have hn : v.reduceOption = [] := hv
      obtain ⟨i, rfl⟩ := (List.reduceOption_eq_nil_iff v).mp hn
      exact ⟨fun _ => i, rfl⟩
  | cons x l ih =>
      rw [List.filterMap_eq_cons_iff] at hv
      obtain ⟨v₁, z, v₂, rfl, hnil, hz, ht⟩ := hv
      have hz' : z = some x := hz
      subst z
      have hrep : v₁ = List.replicate v₁.length none := List.eq_replicate_of_mem hnil
      obtain ⟨a, ha⟩ := ih v₂ ht
      refine ⟨Fin.cons v₁.length a, ?_⟩
      simp only [insertNones, Fin.cons_zero, Fin.cons_succ, ha, ← hrep]

noncomputable def diagonalWeight (grade : ℕ → ℕ) (xi : ℕ → ℝ) (s : ℕ) : ℝ :=
  -(suffixFrequency xi s / ((grade s : ℝ) + 1))

theorem foldl_replicate_none {k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ)
    (a s : ℕ) (c : ℝ) :
    (List.replicate a (none : Option (Fin (2 * k)))).foldl (scalarStep grade xi) (s, c) =
      (s, diagonalWeight grade xi s ^ a * c) := by
  induction a generalizing c with
  | zero => simp
  | succ a ih =>
      rw [List.replicate_succ, List.foldl_cons]
      change (List.replicate a none).foldl (scalarStep grade xi)
        (s, diagonalWeight grade xi s * c) = _
      rw [ih, pow_succ]
      congr 1
      ring

theorem foldl_insertNones {k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ)
    (l : List (Fin (2 * k))) (a : Fin (l.length + 1) → ℕ) (s : ℕ) (c : ℝ) :
    (insertNones l a).foldl (scalarStep grade xi) (s, c) =
      (s + l.length, (∏ r : Fin (l.length + 1),
        diagonalWeight grade xi (s + r.val) ^ a r) * c) := by
  induction l generalizing s c with
  | nil => simp [insertNones, foldl_replicate_none]
  | cons x l ih =>
      rw [insertNones, List.foldl_append, foldl_replicate_none, List.foldl_cons]
      change (insertNones l (fun i => a i.succ)).foldl (scalarStep grade xi)
        (s + 1, diagonalWeight grade xi s ^ a 0 * c) = _
      rw [ih]
      apply Prod.ext
      · simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 l.length]
      · change (∏ r : Fin (l.length + 1),
            diagonalWeight grade xi (s + 1 + r.val) ^ a r.succ) *
            (diagonalWeight grade xi s ^ a 0 * c) =
          (∏ r : Fin (l.length + 1 + 1), diagonalWeight grade xi (s + r.val) ^ a r) * c
        conv_rhs => rw [Fin.prod_univ_succ]
        simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, ← Nat.add_assoc, Nat.add_right_comm s 1]
        ring

def vectorOfList {α : Type*} {N : ℕ} (l : List α) (h : l.length = N) : Fin N → α :=
  fun i => l.get ⟨i.val, by omega⟩

theorem ofFn_vectorOfList {α : Type*} {N : ℕ} (l : List α) (h : l.length = N) :
    List.ofFn (vectorOfList l h) = l := by
  subst N
  exact List.ofFn_get l

/-- The exact raw-word enumeration. Every weak composition is used once. -/
theorem sum_abs_foldl_eq_composition {k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ)
    (l : List (Fin (2 * k))) (M N d : ℕ) (hlen : l.length = M) (hN : N = M + d) :
    (∑ v ∈ (Finset.univ : Finset (Fin N → Option (Fin (2 * k)))).filter
        (fun v => (List.ofFn v).filterMap id = l),
      |((List.ofFn v).foldl (scalarStep grade xi) (0, (1 : ℝ))).2|) =
    ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (M + 1))) d,
      ∏ r : Fin (M + 1), |diagonalWeight grade xi r.val| ^ a r := by
  classical
  subst M
  let s := Finset.piAntidiag (Finset.univ : Finset (Fin (l.length + 1))) d
  have hl (a : Fin (l.length + 1) → ℕ) (ha : a ∈ s) :
      (insertNones l a).length = N := by
    rw [length_insertNones, (Finset.mem_piAntidiag.mp ha).1, ← hN]
  let enc (a : Fin (l.length + 1) → ℕ) (ha : a ∈ s) : Fin N → Option (Fin (2 * k)) :=
    vectorOfList (insertNones l a) (hl a ha)
  have he (a : Fin (l.length + 1) → ℕ) (ha : a ∈ s) :
      List.ofFn (enc a ha) = insertNones l a := ofFn_vectorOfList _ _
  symm
  refine Finset.sum_bij enc ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he a ha, filterMap_insertNones]⟩
  · intro a ha b hb hab
    apply insertNones_injective l
    have hh := congrArg List.ofFn hab
    rw [he a ha, he b hb] at hh
    exact hh
  · intro v hv
    obtain ⟨a, ha⟩ := exists_insertNones l (List.ofFn v) (Finset.mem_filter.mp hv).2
    have hlen := congrArg List.length ha
    rw [length_insertNones, List.length_ofFn] at hlen
    have hsum : ∑ i, a i = d := by omega
    have has : a ∈ s := Finset.mem_piAntidiag.mpr ⟨hsum, fun i _ => Finset.mem_univ i⟩
    refine ⟨a, has, List.ofFn_injective ?_⟩
    rw [he a has, ha]
  · intro a ha
    rw [he a ha, foldl_insertNones]
    simp only [Nat.zero_add, mul_one, Finset.abs_prod, abs_pow]

/-- The numerical word multiplier sum equals its gap-composition sum. -/
theorem sum_abs_multiplier_eq_composition (n k : ℕ) (hkn : k ≤ n)
    (grade : ℕ → ℕ) (xi : ℕ → ℝ) :
    (∑ v ∈ words n k, |multiplier grade xi v|) =
      ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (2 * k + 1))) (2 * n - 2 * k),
        ∏ r : Fin (2 * k + 1),
          (|suffixFrequency xi r.val| / ((grade r.val : ℝ) + 1)) ^ a r := by
  have hN : 2 * n = (List.finRange (2 * k)).length + (2 * n - 2 * k) := by
    simp only [List.length_finRange]
    omega
  have hh := sum_abs_foldl_eq_composition grade xi (List.finRange (2 * k)) (2 * k) (2 * n)
    (2 * n - 2 * k) List.length_finRange (by simpa only [List.length_finRange] using hN)
  have hw (r : ℕ) : |diagonalWeight grade xi r| =
      |suffixFrequency xi r| / ((grade r : ℝ) + 1) := by
    rw [diagonalWeight, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (grade r : ℝ) + 1)]
  change (∑ v ∈ words n k, |((List.ofFn v).foldl (scalarStep grade xi) (0, (1 : ℝ))).2|) = _
  simpa only [words, hw] using hh

/-- A positive grade supplies at least a factor two in the divisor. -/
theorem slot_weight_le_half (g : ℕ) (hg : 1 ≤ g) (q R : ℝ)
    (hR : 0 ≤ R) (hq : |q| ≤ R) :
    |q| / ((g : ℝ) + 1) ≤ R / 2 := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (g : ℝ) + 1)).mpr
  have hg' : (2 : ℝ) ≤ (g : ℝ) + 1 := by exact_mod_cast (show 2 ≤ g + 1 by omega)
  have he : R ≤ R / 2 * ((g : ℝ) + 1) := by nlinarith only [hR, hg']
  exact hq.trans he

/-- The required uniform grade-path estimate. -/
theorem coeff_grade_path_bound (k : ℕ) (grade : ℕ → ℕ) (xi : ℕ → ℝ)
    (hstep : ∀ r : ℕ, r < 2 * k →
      grade (r + 1) = grade r + 1 ∨ grade r = grade (r + 1) + 1)
    (R : ℝ) (hR : 0 ≤ R)
    (hq : ∀ r : Fin (2 * k + 1), |suffixFrequency xi r.val| ≤ R) (d : ℕ) :
    PowerSeries.coeff d
      (∏ r : Fin (2 * k + 1),
        (1 - PowerSeries.C (|suffixFrequency xi r.val| / ((grade r.val : ℝ) + 1)) *
          PowerSeries.X : PowerSeries ℝ)⁻¹) ≤
      (4 : ℝ) ^ k * ((d + k).choose k : ℝ) * R ^ d := by
  let a : ℕ → ℝ := fun r => |suffixFrequency xi r| / ((grade r : ℝ) + 1)
  have ha : ∀ r < 2 * k + 1, 0 ≤ a r ∧ a r ≤ R := by
    intro r hr
    refine ⟨div_nonneg (abs_nonneg _) (by positivity), ?_⟩
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast (show 1 ≤ grade r + 1 by omega))).trans
      (hq ⟨r, hr⟩)
  have hp : ∀ r < k, a (2 * r + 1) ≤ R / 2 ∨ a (2 * r + 2) ≤ R / 2 := by
    intro r hr
    have hs := hstep (2 * r + 1) (by omega)
    rw [show 2 * r + 1 + 1 = 2 * r + 2 by omega] at hs
    by_cases hg : 1 ≤ grade (2 * r + 1)
    · exact Or.inl (slot_weight_le_half _ hg _ R hR (hq ⟨2 * r + 1, by omega⟩))
    · have hg' : 1 ≤ grade (2 * r + 2) := by omega
      exact Or.inr (slot_weight_le_half _ hg' _ R hR (hq ⟨2 * r + 2, by omega⟩))
  change PowerSeries.coeff d
    (∏ r : Fin (2 * k + 1), (1 - PowerSeries.C (a r.val) * PowerSeries.X : PowerSeries ℝ)⁻¹) ≤ _
  have he : (∏ r : Fin (2 * k + 1),
      (1 - PowerSeries.C (a r.val) * PowerSeries.X : PowerSeries ℝ)⁻¹) =
      ∏ r ∈ Finset.range (2 * k + 1),
        (1 - PowerSeries.C (a r) * PowerSeries.X : PowerSeries ℝ)⁻¹ :=
    (Finset.prod_range (fun r => (1 - PowerSeries.C (a r) * PowerSeries.X : PowerSeries ℝ)⁻¹)).symm
  rw [he]
  calc
    _ ≤ (2 : ℝ) ^ k * ((d + k).choose k : ℝ) * R ^ d :=
      coeff_geometric_product_bound a R hR k ha hp d
    _ ≤ (4 : ℝ) ^ k * ((d + k).choose k : ℝ) * R ^ d := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
          (by norm_num : (2 : ℝ) ≤ 4) k) (by positivity)) (pow_nonneg hR d)

end DerivativePlacement

open DerivativePlacement

-- Full source node: actual raw words, their Fourier multiplier identity,
-- their composition sum, the coefficient identity, and both uniform bounds.
theorem derivative_placement_identity
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (grade : ℕ → ℕ)
    (hstart : grade 0 = 0) (hend : grade (2 * k) = 0)
    (hstep : ∀ r : ℕ, r < 2 * k →
      grade (r + 1) = grade r + 1 ∨ grade r = grade (r + 1) + 1)
    (xi : ℕ → ℝ) :
    let d : ℕ := 2 * n - 2 * k
    let q : Fin (2 * k + 1) → ℝ := fun r => suffixFrequency xi r.val
    let w : Fin (2 * k + 1) → ℝ := fun r => |q r| / ((grade r.val : ℝ) + 1)
    let W : ℝ := ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (2 * k + 1))) d,
      ∏ r : Fin (2 * k + 1), w r ^ a r
    let S : ℝ := ∑ v ∈ words n k, |multiplier grade xi v|
    (∀ v ∈ words n k, ∀ x : ℝ,
      wordAction grade xi v 0 x =
        (multiplier grade xi v : ℂ) * planeWave (suffixFrequency xi (2 * k)) x) ∧
    S = W ∧
    S = PowerSeries.coeff d
      (∏ r : Fin (2 * k + 1),
        (1 - PowerSeries.C (w r) * PowerSeries.X : PowerSeries ℝ)⁻¹) ∧
    ∀ R : ℝ, 0 ≤ R → (∀ r, |q r| ≤ R) →
      S ≤ (4 : ℝ) ^ k * ((d + k).choose k : ℝ) * R ^ d ∧
      (4 : ℝ) ^ k * ((d + k).choose k : ℝ) * R ^ d ≤
        (8 : ℝ) ^ k * (n.choose k : ℝ) * R ^ d := by
  have hcomp := sum_abs_multiplier_eq_composition n k hkn grade xi
  dsimp only
  refine ⟨?_, hcomp, ?_, ?_⟩
  · intro v hv x
    exact wordAction_eq_multiplier n k grade xi hstart hend hstep v hv x
  · exact hcomp.trans (composition_sum_eq_coeff _ _)
  · intro R hR hq
    constructor
    · rw [hcomp, composition_sum_eq_coeff]
      exact coeff_grade_path_bound k grade xi hstep R hR hq (2 * n - 2 * k)
    · exact second_uniform_bound n k hkn R hR

end NlsGge.Hierarchy.Positive
