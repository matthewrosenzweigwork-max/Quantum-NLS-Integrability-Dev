import Mathlib
import NlsGge.Hierarchy.Positive.Definitions

set_option autoImplicit false

/-!
# IN-GRADED-SYMMETRY: symmetry of the zero-based operator on finite smooth grades




Proof route (source): integration by parts in each grade (boundary term vanishes by periodicity,
resp. compact support), pairing of the two adjacent multiplication terms by a shift of the finite
grade index (no grade-zero boundary term since `h_{-1} = 0`), and induction for the support of
the iterates.  The common algebra is `pairing_symmetric_core`, stated for an abstract linear
functional `Φ` (the interval integral over one period, resp. the integral over the line).
-/

namespace NlsGge.Hierarchy.Positive

open scoped ComplexConjugate ContDiff
open MeasureTheory

noncomputable section

/-- Smooth complex functions on `ℝ` are differentiable with `HasDerivAt f (deriv f x) x`. -/
theorem hasDerivAt_deriv_of_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt f (deriv f x) x :=
  ((hf.differentiable (by simp)) x).hasDerivAt

/-- The derivative of a smooth function is smooth. -/
theorem contDiff_deriv_of_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  have h := hf.iterate_deriv 1
  simpa using h

/-- Conjugation of a smooth complex function is smooth. -/
theorem contDiff_conj_comp {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => conj (f x)) := by
  have hstar : ContDiff ℝ ∞ (fun z : ℂ => star z) :=
    ((starL ℝ : ℂ ≃L⋆[ℝ] ℂ).toContinuousLinearMap).contDiff
  exact hstar.comp hf

/-- Periodic integration by parts over one period: for smooth `L`-periodic `f, g`,
`∫₀ᴸ f g' = -∫₀ᴸ f' g`. -/
theorem periodic_integral_mul_deriv {L : ℝ} {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfp : Function.Periodic f L) (hgp : Function.Periodic g L) :
    ∫ x in (0 : ℝ)..L, f x * deriv g x = -∫ x in (0 : ℝ)..L, deriv f x * g x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (fun x _ => hasDerivAt_deriv_of_contDiff hf x) (fun x _ => hasDerivAt_deriv_of_contDiff hg x)
    ((contDiff_deriv_of_contDiff hf).continuous.intervalIntegrable _ _)
    ((contDiff_deriv_of_contDiff hg).continuous.intervalIntegrable _ _)
  have hf0 : f L = f 0 := by simpa using hfp 0
  have hg0 : g L = g 0 := by simpa using hgp 0
  rw [h, hf0, hg0]
  ring

/-- Integration by parts on the line for smooth functions with compact support:
`∫ f g' = -∫ f' g`. -/
theorem compactSupport_integral_mul_deriv {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    ∫ x, f x * deriv g x = -∫ x, deriv f x * g x := by
  have hf' := contDiff_deriv_of_contDiff hf
  have hg' := contDiff_deriv_of_contDiff hg
  refine integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hasDerivAt_deriv_of_contDiff hf x) (fun x _ => hasDerivAt_deriv_of_contDiff hg x)
    ?_ ?_ ?_
  · exact (hf.continuous.mul hg'.continuous).integrable_of_hasCompactSupport hfc.mul_right
  · exact (hf'.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right


/-! ### Finite-grade algebra -/

theorem lowerGrade_zero (h : GradedField) : lowerGrade h 0 = fun _ => 0 := rfl

theorem lowerGrade_succ (h : GradedField) (k : ℕ) : lowerGrade h (k + 1) = h k := rfl

theorem continuous_lowerGrade {h : GradedField} (hc : ∀ k, Continuous (h k)) (k : ℕ) :
    Continuous (lowerGrade h k) := by
  cases k with
  | zero => exact continuous_const
  | succ k => exact hc k

theorem sum_range_shift (N : ℕ) (b c : ℕ → ℂ) (hb0 : b 0 = 0) (hs : ∀ k, b (k + 1) = c k)
    (hcN : c N = 0) : ∑ k ∈ Finset.range (N + 1), b k = ∑ k ∈ Finset.range (N + 1), c k := by
  rw [Finset.sum_range_succ' b, hb0, Finset.sum_range_succ c, hcN]
  simp [hs]

theorem conj_div_succ (k : ℕ) :
    conj (Complex.I / ((k : ℂ) + 1)) = -(Complex.I / ((k : ℂ) + 1)) := by
  rw [map_div₀, Complex.conj_I, map_add, map_natCast, map_one]
  ring

/-- Abstract symmetry: for a functional `Φ` that is linear on a class `Good` of functions, kills
the zero function and satisfies integration by parts in each grade, the pairing
`∑ᶠ_k Φ(\bar h_k (𝒜_u g)_k)` is symmetric for finite-grade `h, g`. -/
theorem pairing_symmetric_core (Φ : (ℝ → ℂ) → ℂ) (Good : (ℝ → ℂ) → Prop)
    (hlin : ∀ (c : ℂ) (A B C : ℝ → ℂ), Good A → Good B → Good C →
      Φ (fun x => c * A x + B x + C x) = c * Φ A + Φ B + Φ C)
    (hzero : Φ (fun _ => 0) = 0)
    (u : ℝ → ℂ) (h g : GradedField) (N : ℕ)
    (hhN : ∀ k, N ≤ k → h k = 0) (hgN : ∀ k, N ≤ k → g k = 0)
    (gA : ∀ k, Good (fun x => conj (h k x) * deriv (g k) x))
    (gB : ∀ k, Good (fun x => conj (h k x) * (u x * lowerGrade g k x)))
    (gC : ∀ k, Good (fun x => conj (h k x) * (conj (u x) * g (k + 1) x)))
    (gA' : ∀ k, Good (fun x => conj (deriv (h k) x) * g k x))
    (gB' : ∀ k, Good (fun x => conj (u x) * conj (lowerGrade h k x) * g k x))
    (gC' : ∀ k, Good (fun x => u x * conj (h (k + 1) x) * g k x))
    (hibp : ∀ k, Φ (fun x => conj (h k x) * deriv (g k) x) =
      -Φ (fun x => conj (deriv (h k) x) * g k x)) :
    (∑ᶠ k, Φ (fun x => conj (h k x) * zeroBasedOperator u g k x)) =
      ∑ᶠ k, Φ (fun x => conj (zeroBasedOperator u h k x) * g k x) := by
  have hL : ∀ k, (fun x => conj (h k x) * zeroBasedOperator u g k x) =
      fun x => Complex.I / ((k : ℂ) + 1) * (conj (h k x) * deriv (g k) x)
        + conj (h k x) * (u x * lowerGrade g k x)
        + conj (h k x) * (conj (u x) * g (k + 1) x) := by
    intro k
    funext x
    simp only [zeroBasedOperator]
    ring
  have hR : ∀ k, (fun x => conj (zeroBasedOperator u h k x) * g k x) =
      fun x => -(Complex.I / ((k : ℂ) + 1)) * (conj (deriv (h k) x) * g k x)
        + conj (u x) * conj (lowerGrade h k x) * g k x
        + u x * conj (h (k + 1) x) * g k x := by
    intro k
    funext x
    simp only [zeroBasedOperator, map_add, map_mul, Complex.conj_conj, conj_div_succ]
    ring
  have hsuppL : Function.support (fun k => Φ (fun x => conj (h k x) * zeroBasedOperator u g k x))
      ⊆ ↑(Finset.range (N + 1)) := by
    intro k hk
    by_contra hkn
    apply hk
    have hkN : N ≤ k := by simp at hkn; omega
    simp [hhN k hkN, hzero]
  have hsuppR : Function.support (fun k => Φ (fun x => conj (zeroBasedOperator u h k x) * g k x))
      ⊆ ↑(Finset.range (N + 1)) := by
    intro k hk
    by_contra hkn
    apply hk
    have hkN : N ≤ k := by simp at hkn; omega
    simp [hgN k hkN, hzero]
  rw [finsum_eq_sum_of_support_subset _ hsuppL, finsum_eq_sum_of_support_subset _ hsuppR]
  have hsumL : ∑ k ∈ Finset.range (N + 1), Φ (fun x => conj (h k x) * zeroBasedOperator u g k x) =
      ∑ k ∈ Finset.range (N + 1),
        (Complex.I / ((k : ℂ) + 1) * Φ (fun x => conj (h k x) * deriv (g k) x)
          + Φ (fun x => conj (h k x) * (u x * lowerGrade g k x))
          + Φ (fun x => conj (h k x) * (conj (u x) * g (k + 1) x))) :=
    Finset.sum_congr rfl fun k _ => by rw [hL k, hlin _ _ _ _ (gA k) (gB k) (gC k)]
  have hsumR : ∑ k ∈ Finset.range (N + 1), Φ (fun x => conj (zeroBasedOperator u h k x) * g k x) =
      ∑ k ∈ Finset.range (N + 1),
        (-(Complex.I / ((k : ℂ) + 1)) * Φ (fun x => conj (deriv (h k) x) * g k x)
          + Φ (fun x => conj (u x) * conj (lowerGrade h k x) * g k x)
          + Φ (fun x => u x * conj (h (k + 1) x) * g k x)) :=
    Finset.sum_congr rfl fun k _ => by rw [hR k, hlin _ _ _ _ (gA' k) (gB' k) (gC' k)]
  have hA : ∑ k ∈ Finset.range (N + 1),
        Complex.I / ((k : ℂ) + 1) * Φ (fun x => conj (h k x) * deriv (g k) x) =
      ∑ k ∈ Finset.range (N + 1),
        -(Complex.I / ((k : ℂ) + 1)) * Φ (fun x => conj (deriv (h k) x) * g k x) :=
    Finset.sum_congr rfl fun k _ => by rw [hibp k]; ring
  have hB : ∑ k ∈ Finset.range (N + 1), Φ (fun x => conj (h k x) * (u x * lowerGrade g k x)) =
      ∑ k ∈ Finset.range (N + 1), Φ (fun x => u x * conj (h (k + 1) x) * g k x) := by
    refine sum_range_shift N _ _ ?_ ?_ ?_
    · simp [lowerGrade_zero, hzero]
    · intro k
      congr 1
      funext x
      rw [lowerGrade_succ]
      ring
    · simp [hhN (N + 1) (by omega), hzero]
  have hC : ∑ k ∈ Finset.range (N + 1),
        Φ (fun x => conj (h k x) * (conj (u x) * g (k + 1) x)) =
      ∑ k ∈ Finset.range (N + 1), Φ (fun x => conj (u x) * conj (lowerGrade h k x) * g k x) := by
    symm
    refine sum_range_shift N _ _ ?_ ?_ ?_
    · simp [lowerGrade_zero, hzero]
    · intro k
      congr 1
      funext x
      rw [lowerGrade_succ]
      ring
    · simp [hgN (N + 1) (by omega), hzero]
  rw [hsumL, hsumR, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hA, hB, hC]
  ring

/-- Iterates of `v_u` are supported in grades `0, …, m`. -/
theorem iterate_zeroBasedSeed_support (u : ℝ → ℂ) (m : ℕ) :
    ∀ k, m < k → (zeroBasedOperator u)^[m] (zeroBasedSeed u) k = 0 := by
  induction m with
  | zero =>
      intro k hk
      funext x
      simp [zeroBasedSeed, Nat.pos_iff_ne_zero.mp hk]
  | succ m ih =>
      intro k hk
      rw [Function.iterate_succ_apply']
      funext x
      have h1 := ih k (by omega)
      have h2 := ih (k + 1) (by omega)
      have h3 : lowerGrade ((zeroBasedOperator u)^[m] (zeroBasedSeed u)) k = 0 := by
        cases k with
        | zero => omega
        | succ k => rw [lowerGrade_succ]; exact ih k (by omega)
      simp [zeroBasedOperator, h1, h2, h3]

/-- Finite-grade vectors have a common grade bound. -/
theorem common_grade_bound {h g : GradedField} (hh : HasFiniteGrades h) (hg : HasFiniteGrades g) :
    ∃ N : ℕ, (∀ k, N ≤ k → h k = 0) ∧ (∀ k, N ≤ k → g k = 0) := by
  obtain ⟨N₁, h₁⟩ := hh
  obtain ⟨N₂, h₂⟩ := hg
  exact ⟨max N₁ N₂, fun k hk => h₁ k (le_of_max_le_left hk),
    fun k hk => h₂ k (le_of_max_le_right hk)⟩

/-- Periodic symmetry on finite smooth periodic grades. -/
theorem periodPairing_symmetric (L : ℝ) (u : ℝ → ℂ) (h g : GradedField)
    (hu : ContDiff ℝ ∞ u)
    (hh : ∀ k, ContDiff ℝ ∞ (h k) ∧ Function.Periodic (h k) L)
    (hg : ∀ k, ContDiff ℝ ∞ (g k) ∧ Function.Periodic (g k) L)
    (hhf : HasFiniteGrades h) (hgf : HasFiniteGrades g) :
    periodPairing L h (zeroBasedOperator u g) = periodPairing L (zeroBasedOperator u h) g := by
  obtain ⟨N, hhN, hgN⟩ := common_grade_bound hhf hgf
  have cu : Continuous u := hu.continuous
  have ch : ∀ k, Continuous (h k) := fun k => (hh k).1.continuous
  have cg : ∀ k, Continuous (g k) := fun k => (hg k).1.continuous
  have ch' : ∀ k, Continuous (deriv (h k)) := fun k => (contDiff_deriv_of_contDiff (hh k).1).continuous
  have cg' : ∀ k, Continuous (deriv (g k)) := fun k => (contDiff_deriv_of_contDiff (hg k).1).continuous
  have cc : Continuous (fun z : ℂ => conj z) := Complex.continuous_conj
  unfold periodPairing
  refine pairing_symmetric_core (fun f => ∫ x in (0 : ℝ)..L, f x)
    (fun f => IntervalIntegrable f MeasureTheory.volume 0 L) ?_ (by simp) u h g N hhN hgN
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c A B C hA hB hC
    simp only
    rw [intervalIntegral.integral_add ((hA.const_mul c).add hB) hC,
      intervalIntegral.integral_add (hA.const_mul c) hB, intervalIntegral.integral_const_mul]
  · exact fun k => ((cc.comp (ch k)).mul (cg' k)).intervalIntegrable _ _
  · exact fun k => ((cc.comp (ch k)).mul (cu.mul (continuous_lowerGrade cg k))).intervalIntegrable _ _
  · exact fun k => ((cc.comp (ch k)).mul ((cc.comp cu).mul (cg (k + 1)))).intervalIntegrable _ _
  · exact fun k => ((cc.comp (ch' k)).mul (cg k)).intervalIntegrable _ _
  · exact fun k => (((cc.comp cu).mul (cc.comp (continuous_lowerGrade ch k))).mul
      (cg k)).intervalIntegrable _ _
  · exact fun k => ((cu.mul (cc.comp (ch (k + 1)))).mul (cg k)).intervalIntegrable _ _
  · intro k
    have hstar : (fun x => deriv (fun y => conj (h k y)) x * g k x) =
        fun x => conj (deriv (h k) x) * g k x := by
      funext x
      rw [show deriv (fun y => conj (h k y)) x = conj (deriv (h k) x) from
        deriv.star (f := h k) (x := x)]
    have hper : Function.Periodic (fun y => conj (h k y)) L := fun y => by
      simp only [(hh k).2 y]
    have := periodic_integral_mul_deriv (contDiff_conj_comp (hh k).1) (hg k).1 hper (hg k).2
    simp only at this ⊢
    rw [this, hstar]

/-- Line symmetry on finite compactly supported smooth grades. -/
theorem linePairing_symmetric (u : ℝ → ℂ) (h g : GradedField)
    (hu : ContDiff ℝ ∞ u)
    (hh : ∀ k, ContDiff ℝ ∞ (h k) ∧ HasCompactSupport (h k))
    (hg : ∀ k, ContDiff ℝ ∞ (g k) ∧ HasCompactSupport (g k))
    (hhf : HasFiniteGrades h) (hgf : HasFiniteGrades g) :
    linePairing h (zeroBasedOperator u g) = linePairing (zeroBasedOperator u h) g := by
  obtain ⟨N, hhN, hgN⟩ := common_grade_bound hhf hgf
  have cu : Continuous u := hu.continuous
  have ch : ∀ k, Continuous (h k) := fun k => (hh k).1.continuous
  have cg : ∀ k, Continuous (g k) := fun k => (hg k).1.continuous
  have ch' : ∀ k, Continuous (deriv (h k)) := fun k => (contDiff_deriv_of_contDiff (hh k).1).continuous
  have cg' : ∀ k, Continuous (deriv (g k)) := fun k => (contDiff_deriv_of_contDiff (hg k).1).continuous
  have cc : Continuous (fun z : ℂ => conj z) := Complex.continuous_conj
  -- compact support inherited from one factor
  have hcs_h : ∀ k (F : ℝ → ℂ), (∀ x, h k x = 0 → F x = 0) → HasCompactSupport F :=
    fun k F hF => (hh k).2.mono fun x hx => fun h0 => hx (hF x h0)
  have hcs_g : ∀ k (F : ℝ → ℂ), (∀ x, g k x = 0 → F x = 0) → HasCompactSupport F :=
    fun k F hF => (hg k).2.mono fun x hx => fun h0 => hx (hF x h0)
  unfold linePairing
  refine pairing_symmetric_core (fun f => ∫ x, f x)
    (fun f => MeasureTheory.Integrable f MeasureTheory.volume) ?_ (by simp) u h g N hhN hgN
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c A B C hA hB hC
    simp only
    rw [MeasureTheory.integral_add (f := fun x => c * A x + B x) ((hA.const_mul c).add hB) hC,
      MeasureTheory.integral_add (f := fun x => c * A x) (hA.const_mul c) hB,
      MeasureTheory.integral_const_mul]
  · exact fun k => ((cc.comp (ch k)).mul (cg' k)).integrable_of_hasCompactSupport
      (hcs_h k _ fun x hx => by simp [hx])
  · exact fun k => ((cc.comp (ch k)).mul (cu.mul (continuous_lowerGrade cg k))).integrable_of_hasCompactSupport
      (hcs_h k _ fun x hx => by simp [hx])
  · exact fun k => ((cc.comp (ch k)).mul ((cc.comp cu).mul (cg (k + 1)))).integrable_of_hasCompactSupport
      (hcs_h k _ fun x hx => by simp [hx])
  · exact fun k => ((cc.comp (ch' k)).mul (cg k)).integrable_of_hasCompactSupport
      (hcs_g k _ fun x hx => by simp [hx])
  · exact fun k => (((cc.comp cu).mul (cc.comp (continuous_lowerGrade ch k))).mul
      (cg k)).integrable_of_hasCompactSupport (hcs_g k _ fun x hx => by simp [hx])
  · exact fun k => ((cu.mul (cc.comp (ch (k + 1)))).mul (cg k)).integrable_of_hasCompactSupport
      (hcs_g k _ fun x hx => by simp [hx])
  · intro k
    have hstar : (fun x => deriv (fun y => conj (h k y)) x * g k x) =
        fun x => conj (deriv (h k) x) * g k x := by
      funext x
      rw [show deriv (fun y => conj (h k y)) x = conj (deriv (h k) x) from
        deriv.star (f := h k) (x := x)]
    have hcs : HasCompactSupport (fun y => conj (h k y)) :=
      hcs_h k _ fun x hx => by simp [hx]
    have := compactSupport_integral_mul_deriv (contDiff_conj_comp (hh k).1) (hg k).1 hcs (hg k).2
    simp only at this ⊢
    rw [this, hstar]

/-- Formal statement. -/
theorem graded_operator_symmetric :
    -- periodic: ⟨h, 𝒜_u g⟩ = ⟨𝒜_u h, g⟩ for smooth periodic u and finite smooth periodic h, g
    (∀ (L : ℝ) (u : ℝ → ℂ) (h g : GradedField), 0 < L →
      ContDiff ℝ ∞ u → Function.Periodic u L →
      (∀ k, ContDiff ℝ ∞ (h k) ∧ Function.Periodic (h k) L) →
      (∀ k, ContDiff ℝ ∞ (g k) ∧ Function.Periodic (g k) L) →
      HasFiniteGrades h → HasFiniteGrades g →
      periodPairing L h (zeroBasedOperator u g) = periodPairing L (zeroBasedOperator u h) g) ∧
    -- the iterates 𝒜_u^m v_u are supported in grades 0, …, m
    (∀ (u : ℝ → ℂ) (m k : ℕ), m < k → (zeroBasedOperator u)^[m] (zeroBasedSeed u) k = 0) ∧
    -- line: the same symmetry for compactly supported smooth data and vectors
    (∀ (u : ℝ → ℂ) (h g : GradedField),
      ContDiff ℝ ∞ u → HasCompactSupport u →
      (∀ k, ContDiff ℝ ∞ (h k) ∧ HasCompactSupport (h k)) →
      (∀ k, ContDiff ℝ ∞ (g k) ∧ HasCompactSupport (g k)) →
      HasFiniteGrades h → HasFiniteGrades g →
      linePairing h (zeroBasedOperator u g) = linePairing (zeroBasedOperator u h) g) :=
  ⟨fun L u h g _ hu _ hh hg hhf hgf => periodPairing_symmetric L u h g hu hh hg hhf hgf,
    fun u m k hk => iterate_zeroBasedSeed_support u m k hk,
    fun u h g hu _ hh hg hhf hgf => linePairing_symmetric u h g hu hh hg hhf hgf⟩

end

end NlsGge.Hierarchy.Positive
