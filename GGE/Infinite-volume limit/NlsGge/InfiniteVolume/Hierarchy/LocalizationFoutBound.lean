import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutId
import NlsGge.InfiniteVolume.Hierarchy.LocalizationDBu
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTailSob
import NlsGge.InfiniteVolume.Hierarchy.LocalizationWeight
import NlsGge.InfiniteVolume.Hierarchy.LocalizationOrderJ

/-! CP7 HI-14 (static): `F_out` estimate, building blocks: (a) `T_n(χ_L, w) = T_n(χ_L, ϑ_L w)` (so global sup bounds apply);
(b) `DBu` bound for `leibTail`; (c) derivative bounds of the cutoff derivatives `χ_L^{(s)}`. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

theorem leibTail_trunc_eq (ϑ : ℝ → ℝ) (h1 : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ϑ x = 1) (χ : ℝ → ℝ)
    (hχs : tsupport χ ⊆ Set.Icc (-2 : ℝ) 2) {L : ℝ} (hL : 0 < L) (w : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    leibTail n (fun y => χ (y / L)) (truncL ϑ L w) x = leibTail n (fun y => χ (y / L)) w x := by
  unfold leibTail
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : |x| < 3 * L
  · rw [(truncL_eventuallyEq ϑ h1 hL w hx).iteratedDeriv_eq (n - (i + 1))]
  · push_neg at hx
    have : iteratedDeriv (i + 1) (fun y => χ (y / L)) x = 0 :=
      cutoff_deriv_zero_of_outer χ hχs (i + 1) L hL x (by linarith)
    simp [this]

theorem iteratedDeriv_iter_add_real (u : ℝ → ℝ) (m n : ℕ) :
    iteratedDeriv m (iteratedDeriv n u) = iteratedDeriv (n + m) u := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', ← iteratedDeriv_succ, ih (n + 1)]
    congr 1; ring

theorem sum_choose_succ_le (n : ℕ) : ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) ≤ 2 ^ n := by
  have h : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.choose_zero_right, Nat.cast_one] at h
  linarith

set_option maxHeartbeats 1600000 in
theorem DBu_leibTail (n j : ℕ) {χL : ℝ → ℝ} (hχL : ContDiff ℝ ∞ χL) {wL : ℝ → ℂ} (hwL : ContDiff ℝ ∞ wL)
    (bX bY : ℝ) (hbX : 0 ≤ bX) (hbY : 0 ≤ bY) (hX : ∀ s, 1 ≤ s → s ≤ n → DBu j bX (fun x => ((iteratedDeriv s χL x : ℝ) : ℂ)))
    (hY : ∀ r, r < n → DBu j bY (iteratedDeriv r wL)) :
    DBu j (2 ^ n * (2 ^ j * bX * bY)) (leibTail n χL wL) := by
  have hXs : ∀ s, ContDiff ℝ ∞ (fun x => ((iteratedDeriv s χL x : ℝ) : ℂ)) := fun s =>
    Complex.ofRealCLM.contDiff.comp (by
      have : ∀ m : ℕ, ContDiff ℝ ∞ (iteratedDeriv m χL) := fun m => by
        induction m with
        | zero => simpa using hχL
        | succ m ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
      exact this s)
  have hYs : ∀ r, ContDiff ℝ ∞ (iteratedDeriv r wL) := fun r => iteratedDeriv_smooth hwL r
  have hterm : ∀ i ∈ Finset.range n, DBu j ((n.choose (i + 1) : ℝ) * (2 ^ j * bX * bY))
      (fun x => (n.choose (i + 1) : ℂ) * ((iteratedDeriv (i + 1) χL x : ℝ) : ℂ) * iteratedDeriv (n - (i + 1)) wL x) := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have hm := DBu_mul (hXs (i + 1)) (hYs (n - (i + 1))) (hX (i + 1) (by omega) (by omega)) (hY (n - (i + 1)) (by omega))
    have hc := DBu_const_mul ((hXs (i + 1)).mul (hYs (n - (i + 1)))) hm (n.choose (i + 1) : ℂ)
    have e : (fun x => (n.choose (i + 1) : ℂ) * ((iteratedDeriv (i + 1) χL x : ℝ) : ℂ) * iteratedDeriv (n - (i + 1)) wL x) =
        fun x => (n.choose (i + 1) : ℂ) * (((iteratedDeriv (i + 1) χL x : ℝ) : ℂ) * iteratedDeriv (n - (i + 1)) wL x) := by
      funext x; ring
    rw [e]
    have hn : ‖(n.choose (i + 1) : ℂ)‖ = (n.choose (i + 1) : ℝ) := by simp
    rw [hn] at hc
    exact hc
  have hs := DBu_sum (Finset.range n) (fun i => (n.choose (i + 1) : ℝ) * (2 ^ j * bX * bY))
    (fun i x => (n.choose (i + 1) : ℂ) * ((iteratedDeriv (i + 1) χL x : ℝ) : ℂ) * iteratedDeriv (n - (i + 1)) wL x)
    (fun i hi => by
      exact (contDiff_const.mul (hXs (i + 1))).mul (hYs (n - (i + 1)))) hterm
  have hM : 0 ≤ 2 ^ j * bX * bY := by positivity
  have hle : ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * (2 ^ j * bX * bY) ≤ 2 ^ n * (2 ^ j * bX * bY) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_choose_succ_le n) hM
  exact DBu_mono hs hle

#print axioms DBu_leibTail

end NlsGge.InfiniteVolume.Hierarchy
