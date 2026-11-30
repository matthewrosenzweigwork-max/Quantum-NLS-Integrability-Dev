import NlsGge.Signed.Convexification

/-!
# IN-FINITE-PERTURBATION: admissibility and convex references under finite coefficient changes

Target `NlsGge.Signed.admissible_finite_perturbation` (`thm:IN-FINITE-PERTURBATION`), proved at the end
of this file.  Dependencies: `SymbolEstimates.lean` (fixed polynomials are `o(F)`),
`Convexification.lean` (generic double-integration and summability helpers).  No `sorry`.
-/
set_option autoImplicit false

noncomputable section

namespace NlsGge.Signed

open NlsGge.Weights Filter Topology Asymptotics
open scoped ContDiff

/-- a convex reference dominates `η F` (integrating `S'' ≥ η F''` twice). -/
lemma convexReference_ge {p b : ℝ} (hp : 0 < p) {s : ℕ → ℝ} {B_S η : ℝ}
    (h : IsConvexReferenceWith p b s B_S η) (r : ℝ) :
    η * factorialSymbol p b r ≤ evenSeries s r := by
  obtain ⟨hBS, hη, hsabs, hS0, hcurv⟩ := h
  have hsS := abs_summable_of_abs_bound (b := b) hp hsabs
  have hωb : ∀ j, |factorialWeight p b j| ≤ 1 * factorialWeight p b j := fun j => by
    rw [one_mul, abs_of_nonneg (factorialWeight_nonneg p b j)]
  have hsω := abs_summable_of_abs_bound (b := b) hp hωb
  have hFeq : factorialSymbol p b = evenSeries (factorialWeight p b) := rfl
  have hcurv' : ∀ x, η * evenSeriesDeriv (factorialWeight p b) 2 x ≤ evenSeriesDeriv s 2 x := by
    intro x
    have := hcurv x
    rwa [hFeq, iteratedDeriv_evenSeries _ hsω, iteratedDeriv_evenSeries _ hsS] at this
  have hg := nonneg_of_hasDerivAt_two
    (g := fun x => evenSeries s x - η * evenSeries (factorialWeight p b) x)
    (g1 := fun x => evenSeriesDeriv s 1 x - η * evenSeriesDeriv (factorialWeight p b) 1 x)
    (g2 := fun x => evenSeriesDeriv s 2 x - η * evenSeriesDeriv (factorialWeight p b) 2 x)
    (fun x => by
      have h1 := hasDerivAt_evenSeriesDeriv s hsS 0 x
      have h2 := hasDerivAt_evenSeriesDeriv (factorialWeight p b) hsω 0 x
      rw [evenSeriesDeriv_zero] at h1 h2
      exact h1.sub (h2.const_mul η))
    (fun x => by
      have h1 := hasDerivAt_evenSeriesDeriv s hsS 1 x
      have h2 := hasDerivAt_evenSeriesDeriv (factorialWeight p b) hsω 1 x
      exact h1.sub (h2.const_mul η))
    (fun x => by
      have := hcurv' x
      show 0 ≤ evenSeriesDeriv s 2 x - η * evenSeriesDeriv (factorialWeight p b) 2 x
      linarith)
    (by
      show evenSeriesDeriv s 1 0 - η * evenSeriesDeriv (factorialWeight p b) 1 0 = 0
      rw [evenSeriesDeriv_one_zero, evenSeriesDeriv_one_zero]; ring)
    (by
      show 0 ≤ evenSeries s 0 - η * evenSeries (factorialWeight p b) 0
      rw [evenSeries_zero (factorialWeight p b), factorialWeight_zero]
      linarith [hS0]) r
  have hg' : 0 ≤ evenSeries s r - η * evenSeries (factorialWeight p b) r := hg
  show η * evenSeries (factorialWeight p b) r ≤ evenSeries s r
  linarith

/-- the one-coefficient decrement -/
def decrementSeq (p b : ℝ) (s : ℕ → ℝ) (k : ℕ) (ε : ℝ) : ℕ → ℝ :=
  fun j => s j - (if j = k then ε * factorialWeight p b k else 0)

lemma evenSeries_decrement {p b : ℝ} (hp : 0 < p) {s : ℕ → ℝ} {B_S : ℝ}
    (hs : ∀ j, |s j| ≤ B_S * factorialWeight p b j) (k : ℕ) (ε r : ℝ) :
    evenSeries (decrementSeq p b s k ε) r =
      evenSeries s r - ε * (factorialWeight p b k * r ^ (2 * k)) := by
  unfold evenSeries decrementSeq
  have hsplit : ∀ j : ℕ, (s j - (if j = k then ε * factorialWeight p b k else 0)) * r ^ (2 * j) =
      s j * r ^ (2 * j) - (if j = k then ε * (factorialWeight p b k * r ^ (2 * k)) else 0) := by
    intro j
    by_cases hj : j = k
    · subst hj; simp only [if_true]; ring
    · simp [hj]
  have hfin : Summable (fun j : ℕ => if j = k then ε * (factorialWeight p b k * r ^ (2 * k)) else 0) :=
    summable_of_ne_finset_zero (s := {k}) fun j hj => by
      have : j ≠ k := by simpa using hj
      simp [this]
  simp_rw [hsplit]
  rw [Summable.tsum_sub (evenSeries_summable_of_bound hp hs r) hfin]
  congr 1
  rw [tsum_eq_single k] <;> simp_all

lemma evenSeriesDeriv_two_decrement {p b : ℝ} (hp : 0 < p) {s : ℕ → ℝ} {B_S : ℝ}
    (hs : ∀ j, |s j| ≤ B_S * factorialWeight p b j) (k : ℕ) (ε r : ℝ) :
    evenSeriesDeriv (decrementSeq p b s k ε) 2 r = evenSeriesDeriv s 2 r -
      ε * (factorialWeight p b k * (((2 * k).descFactorial 2 : ℕ) : ℝ) * r ^ (2 * k - 2)) := by
  have hsum := abs_summable_of_abs_bound (b := b) hp hs
  unfold evenSeriesDeriv decrementSeq
  have hsplit : ∀ j : ℕ, (s j - (if j = k then ε * factorialWeight p b k else 0)) *
      (((2 * j).descFactorial 2 : ℕ) : ℝ) * r ^ (2 * j - 2) =
      s j * (((2 * j).descFactorial 2 : ℕ) : ℝ) * r ^ (2 * j - 2) -
        (if j = k then ε * (factorialWeight p b k * (((2 * k).descFactorial 2 : ℕ) : ℝ) * r ^ (2 * k - 2)) else 0) := by
    intro j
    by_cases hj : j = k
    · subst hj; simp only [if_true]; ring
    · simp [hj]
  have hfin : Summable (fun j : ℕ => if j = k then
      ε * (factorialWeight p b k * (((2 * k).descFactorial 2 : ℕ) : ℝ) * r ^ (2 * k - 2)) else 0) :=
    summable_of_ne_finset_zero (s := {k}) fun j hj => by
      have : j ≠ k := by simpa using hj
      simp [this]
  simp_rw [hsplit]
  rw [Summable.tsum_sub (summable_term s hsum 2 r) hfin]
  congr 1
  rw [tsum_eq_single k] <;> simp_all

lemma single_term_le_symbol {p b : ℝ} (hp : 0 < p) (k : ℕ) (r : ℝ) :
    factorialWeight p b k * r ^ (2 * k) ≤ factorialSymbol p b r := by
  have h0 : ∀ j, 0 ≤ factorialWeight p b j * r ^ (2 * j) := fun j =>
    mul_nonneg (factorialWeight_nonneg p b j) (Even.pow_nonneg ⟨j, by omega⟩ r)
  exact (factorialSymbol_summable hp b r).le_tsum k (fun j _ => h0 j)

lemma single_term_le_symbol_two {p b : ℝ} (hp : 0 < p) (k : ℕ) (r : ℝ) :
    factorialWeight p b k * (((2 * k).descFactorial 2 : ℕ) : ℝ) * r ^ (2 * k - 2) ≤
      evenSeriesDeriv (factorialWeight p b) 2 r := by
  have hωb : ∀ j, |factorialWeight p b j| ≤ 1 * factorialWeight p b j := fun j => by
    rw [one_mul, abs_of_nonneg (factorialWeight_nonneg p b j)]
  have hsum := abs_summable_of_abs_bound (b := b) hp hωb
  have h0 : ∀ j, 0 ≤ factorialWeight p b j * (((2 * j).descFactorial 2 : ℕ) : ℝ) * r ^ (2 * j - 2) :=
    fun j => by
      have : Even (2 * j - 2) := ⟨j - 1, by omega⟩
      have := this.pow_nonneg r
      have := factorialWeight_nonneg p b j
      positivity
  exact (summable_term (factorialWeight p b) hsum 2 r).le_tsum k (fun j _ => h0 j)


/-- `thm:IN-FINITE-PERTURBATION`. -/
theorem admissible_finite_perturbation {p b : ℝ} (hp : 2 < p) (hb : 0 < b) :
    -- Part 1: admissibility is preserved by adding a real even polynomial (same p, b)
    (∀ (β c : ℕ → ℝ) (N : ℕ), IsAdmissible p b β → (∀ j : ℕ, N ≤ j → c j = 0) →
      IsAdmissible p b (fun j => β j + c j) ∧
      ∀ r : ℝ, evenSeries (fun j => β j + c j) r =
        evenSeries β r + ∑ j ∈ Finset.range N, c j * r ^ (2 * j)) ∧
    -- Part 2: decrement of one coefficient of a convex reference, 0 < ε ≤ η/2
    (∀ (s : ℕ → ℝ) (B_S η : ℝ), IsConvexReferenceWith p b s B_S η →
      ∀ (k : ℕ) (ε : ℝ), 0 < ε → ε ≤ η / 2 →
        IsConvexReferenceWith p b
          (fun j => s j - (if j = k then ε * factorialWeight p b k else 0)) (B_S + ε) (η - ε) ∧
        ∀ r : ℝ,
          0 ≤ ε * factorialWeight p b k * r ^ (2 * k) / evenSeries s r ∧
          ε * factorialWeight p b k * r ^ (2 * k) / evenSeries s r ≤ ε / η ∧
          (1 - ε / η) * evenSeries s r ≤
            evenSeries (fun j => s j - (if j = k then ε * factorialWeight p b k else 0)) r) := by
  have hp0 : 0 < p := by linarith
  have hωpos : ∀ j, 0 < factorialWeight p b j := fun j => factorialWeight_pos hb j
  have hF1 : ∀ r, 1 ≤ factorialSymbol p b r := fun r => by
    have := single_term_le_symbol (p := p) (b := b) hp0 0 r
    simpa [factorialWeight_zero] using this
  refine ⟨?_, ?_⟩
  · intro β c N hadm hc
    obtain ⟨B, κ, R, hB, hκ, hR, hbound, hlow⟩ := hadm
    set K : ℝ := ∑ i ∈ Finset.range N, |c i| / factorialWeight p b i with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hωpos i).le
    have hcK : ∀ j, |c j| ≤ K * factorialWeight p b j := by
      intro j
      by_cases hj : j < N
      · have : |c j| / factorialWeight p b j ≤ K :=
          Finset.single_le_sum (f := fun i => |c i| / factorialWeight p b i)
            (fun i _ => div_nonneg (abs_nonneg _) (hωpos i).le) (Finset.mem_range.2 hj)
        rw [div_le_iff₀ (hωpos j)] at this; exact this
      · rw [hc j (by omega), abs_zero]; exact mul_nonneg hK0 (hωpos j).le
    set P : Polynomial ℝ := ∑ j ∈ Finset.range N, Polynomial.C (c j) * Polynomial.X ^ (2 * j) with hP
    have hPeval : ∀ r : ℝ, P.eval r = ∑ j ∈ Finset.range N, c j * r ^ (2 * j) := by
      intro r; simp [hP, Polynomial.eval_finset_sum]
    have hev := (polynomial_isLittleO_factorialSymbol hp hb P).def (half_pos hκ)
    obtain ⟨A1, hA1⟩ := eventually_atTop.1 (hev.filter_mono atTop_le_cocompact)
    obtain ⟨A2, hA2⟩ := eventually_atBot.1 (hev.filter_mono atBot_le_cocompact)
    set R' : ℝ := max (max R A1) (max (-A2) 0) with hR'
    have hPbound : ∀ r : ℝ, R' ≤ |r| → |∑ j ∈ Finset.range N, c j * r ^ (2 * j)| ≤
        κ / 2 * factorialSymbol p b r := by
      intro r hr
      have hFnn : 0 ≤ factorialSymbol p b r := by linarith [hF1 r]
      have key : ‖P.eval r‖ ≤ κ / 2 * ‖factorialSymbol p b r‖ := by
        rcases le_or_gt 0 r with h0 | h0
        · rw [abs_of_nonneg h0] at hr
          exact hA1 r (((le_max_right R A1).trans (le_max_left _ _)).trans hr)
        · rw [abs_of_neg h0] at hr
          have : -A2 ≤ -r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
          exact hA2 r (by linarith)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hPeval, abs_of_nonneg hFnn] at key
      exact key
    have hid : ∀ r : ℝ, evenSeries (fun j => β j + c j) r =
        evenSeries β r + ∑ j ∈ Finset.range N, c j * r ^ (2 * j) := by
      intro r
      unfold evenSeries
      have hsplit : ∀ j : ℕ, (β j + c j) * r ^ (2 * j) = β j * r ^ (2 * j) + c j * r ^ (2 * j) :=
        fun j => by ring
      have hcs : Summable (fun j : ℕ => c j * r ^ (2 * j)) :=
        summable_of_ne_finset_zero (s := Finset.range N) fun j hj => by
          have : N ≤ j := by simpa using hj
          simp [hc j this]
      simp_rw [hsplit]
      rw [Summable.tsum_add (evenSeries_summable_of_bound hp0 hbound r) hcs,
        tsum_eq_sum (f := fun j : ℕ => c j * r ^ (2 * j)) (s := Finset.range N) (fun j hj => by
          have : N ≤ j := by simpa using hj
          simp [hc j this])]
    have hR'0 : 0 ≤ R' := (le_max_right (-A2) 0).trans (le_max_right _ _)
    refine ⟨⟨B + K, κ / 2, R', by positivity, by positivity, hR'0, ?_, ?_⟩, hid⟩
    · intro j
      calc |β j + c j| ≤ |β j| + |c j| := abs_add_le _ _
        _ ≤ B * factorialWeight p b j + K * factorialWeight p b j := add_le_add (hbound j) (hcK j)
        _ = (B + K) * factorialWeight p b j := by ring
    · intro r hr
      have hrR : R ≤ |r| := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
      have h1 := hlow r hrR
      have h2 := hPbound r hr
      rw [hid r]
      have := neg_abs_le (∑ j ∈ Finset.range N, c j * r ^ (2 * j))
      linarith
  · intro s B_S η h k ε hε hεη
    have hconvge := convexReference_ge hp0 h
    obtain ⟨hBS, hη, hsabs, hS0, hcurv⟩ := h
    have hs'abs : ∀ j, |decrementSeq p b s k ε j| ≤ (B_S + ε) * factorialWeight p b j := by
      intro j
      unfold decrementSeq
      by_cases hj : j = k
      · subst hj
        simp only [if_true]
        calc |s j - ε * factorialWeight p b j| ≤ |s j| + |ε * factorialWeight p b j| := abs_sub _ _
          _ = |s j| + ε * factorialWeight p b j := by
              rw [abs_of_nonneg (mul_nonneg hε.le (hωpos j).le)]
          _ ≤ B_S * factorialWeight p b j + ε * factorialWeight p b j :=
              add_le_add (hsabs j) le_rfl
          _ = _ := by ring
      · simp only [if_neg hj, sub_zero]
        calc |s j| ≤ B_S * factorialWeight p b j := hsabs j
          _ ≤ (B_S + ε) * factorialWeight p b j :=
              mul_le_mul_of_nonneg_right (by linarith) (hωpos j).le
    have hs'S := abs_summable_of_abs_bound (b := b) hp0 hs'abs
    have hsS := abs_summable_of_abs_bound (b := b) hp0 hsabs
    have hωb : ∀ j, |factorialWeight p b j| ≤ 1 * factorialWeight p b j := fun j => by
      rw [one_mul, abs_of_nonneg (factorialWeight_nonneg p b j)]
    have hsω := abs_summable_of_abs_bound (b := b) hp0 hωb
    have hFeq : factorialSymbol p b = evenSeries (factorialWeight p b) := rfl
    have hconv' : IsConvexReferenceWith p b (decrementSeq p b s k ε) (B_S + ε) (η - ε) := by
      refine ⟨by linarith, by linarith, hs'abs, ?_, fun r => ?_⟩
      · rw [evenSeries_zero]
        have h0 : η ≤ s 0 := by rwa [evenSeries_zero] at hS0
        unfold decrementSeq
        by_cases hk0 : 0 = k
        · subst hk0; simp [factorialWeight_zero]; linarith
        · simp [hk0]; linarith
      · rw [hFeq, iteratedDeriv_evenSeries _ hsω 2, iteratedDeriv_evenSeries _ hs'S 2,
          evenSeriesDeriv_two_decrement hp0 hsabs]
        have h1 := hcurv r
        rw [hFeq, iteratedDeriv_evenSeries _ hsω 2, iteratedDeriv_evenSeries _ hsS 2] at h1
        have h2 := single_term_le_symbol_two (p := p) (b := b) hp0 k r
        have h3 := mul_le_mul_of_nonneg_left h2 hε.le
        nlinarith
    refine ⟨hconv', fun r => ?_⟩
    have hSpos : 0 < evenSeries s r := by
      have := hconvge r
      have := hF1 r
      nlinarith
    have hterm := single_term_le_symbol (p := p) (b := b) hp0 k r
    have hterm0 : 0 ≤ factorialWeight p b k * r ^ (2 * k) :=
      mul_nonneg (factorialWeight_nonneg p b k) (Even.pow_nonneg ⟨k, by omega⟩ r)
    have hFS : factorialSymbol p b r ≤ evenSeries s r / η := by
      rw [le_div_iff₀ hη]; linarith [hconvge r]
    have hkey : ε * (factorialWeight p b k * r ^ (2 * k)) ≤ ε / η * evenSeries s r := by
      calc ε * (factorialWeight p b k * r ^ (2 * k)) ≤ ε * factorialSymbol p b r :=
            mul_le_mul_of_nonneg_left hterm hε.le
        _ ≤ ε * (evenSeries s r / η) := mul_le_mul_of_nonneg_left hFS hε.le
        _ = ε / η * evenSeries s r := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_assoc]; exact div_nonneg (mul_nonneg hε.le hterm0) hSpos.le
    · rw [mul_assoc, div_le_iff₀ hSpos]; exact hkey
    · have := evenSeries_decrement hp0 hsabs k ε r
      show (1 - ε / η) * evenSeries s r ≤ evenSeries (decrementSeq p b s k ε) r
      rw [this]; linarith

end NlsGge.Signed
