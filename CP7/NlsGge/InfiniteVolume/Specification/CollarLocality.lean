import NlsGge.Signed.PeriodicGaussian

/-!
SP-03 collar Markov decomposition, part 3a (author `signed2`): analytic locality lemmas.
Pointwise additivity of squared derivative norms for functions vanishing on an open cover,
periodized open/closed sets, and smooth periodic pieces `indicator U₁ f`.
No dependency beyond Mathlib and `SmoothPeriodic`.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section

namespace NlsGge.Specification.SP03

open NlsGge.InfiniteVolume NlsGge.Signed.Periodic

theorem iteratedDeriv_eq_zero_of_eventuallyEq_zero {f : ℝ → ℂ} {x : ℝ} (j : ℕ)
    (h : f =ᶠ[𝓝 x] fun _ => 0) : iteratedDeriv j f x = 0 := by
  have := h.iteratedDeriv_eq j
  rw [this]
  simp

/-- Pointwise Pythagoras for derivatives of two functions that vanish on an open cover. -/
theorem sq_norm_iteratedDeriv_add_of_cover {u v : ℝ → ℂ}
    {U₁ U₂ : Set ℝ} (h1 : IsOpen U₁) (h2 : IsOpen U₂)
    (hcover : ∀ x, x ∈ U₁ ∨ x ∈ U₂)
    (hv0 : ∀ x ∈ U₁, v x = 0) (hu0 : ∀ x ∈ U₂, u x = 0) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (fun y => u y + v y) x‖ ^ 2 =
      ‖iteratedDeriv j u x‖ ^ 2 + ‖iteratedDeriv j v x‖ ^ 2 := by
  rcases hcover x with hx | hx
  · have hv : v =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h1.mem_nhds hx] with y hy using hv0 y hy
    have hs : (fun y => u y + v y) =ᶠ[𝓝 x] u := by
      filter_upwards [h1.mem_nhds hx] with y hy
      simp [hv0 y hy]
    rw [hs.iteratedDeriv_eq j, iteratedDeriv_eq_zero_of_eventuallyEq_zero j hv]
    simp
  · have hu : u =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h2.mem_nhds hx] with y hy using hu0 y hy
    have hs : (fun y => u y + v y) =ᶠ[𝓝 x] v := by
      filter_upwards [h2.mem_nhds hx] with y hy
      simp [hu0 y hy]
    rw [hs.iteratedDeriv_eq j, iteratedDeriv_eq_zero_of_eventuallyEq_zero j hu]
    simp

/-- The `L`-periodization of a set. -/
def periodized (L : ℝ) (P : Set ℝ) : Set ℝ := {x | ∃ k : ℤ, x - (k : ℝ) * L ∈ P}

theorem isOpen_periodized (L : ℝ) {P : Set ℝ} (hP : IsOpen P) : IsOpen (periodized L P) := by
  have : periodized L P = ⋃ k : ℤ, (fun x : ℝ => x - (k : ℝ) * L) ⁻¹' P := by
    ext x; simp [periodized]
  rw [this]
  exact isOpen_iUnion fun k => hP.preimage (continuous_id.sub continuous_const)

theorem periodized_add (L : ℝ) (P : Set ℝ) (x : ℝ) :
    x + L ∈ periodized L P ↔ x ∈ periodized L P := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    have : x - ((k - 1 : ℤ) : ℝ) * L = x + L - (k : ℝ) * L := by push_cast; ring
    rw [this]; exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    have : x + L - ((k + 1 : ℤ) : ℝ) * L = x - (k : ℝ) * L := by push_cast; ring
    rw [this]; exact hk

theorem periodized_mono (L : ℝ) {P Q : Set ℝ} (h : P ⊆ Q) : periodized L P ⊆ periodized L Q :=
  fun _ ⟨k, hk⟩ => ⟨k, h hk⟩

theorem subset_periodized (L : ℝ) (P : Set ℝ) : P ⊆ periodized L P :=
  fun x hx => ⟨0, by simpa using hx⟩

theorem isClosed_periodized_Icc {L : ℝ} (hL : 0 < L) (l r : ℝ) :
    IsClosed (periodized L (Set.Icc l r)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  set k0 : ℤ := ⌊(x - l) / L⌋ with hk0
  have h1 : (k0 : ℝ) ≤ (x - l) / L := Int.floor_le _
  have h2 : (x - l) / L < (k0 : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' : (k0 : ℝ) * L ≤ x - l := by
    have := mul_le_mul_of_nonneg_right h1 hL.le
    rwa [div_mul_cancel₀ _ hL.ne'] at this
  have h2' : x - l < ((k0 : ℝ) + 1) * L := by
    have := mul_lt_mul_of_pos_right h2 hL
    rwa [div_mul_cancel₀ _ hL.ne'] at this
  have hxr : r + (k0 : ℝ) * L < x := by
    by_contra hcon
    exact hx ⟨k0, by constructor <;> linarith⟩
  have hW : Set.Ioo (r + (k0 : ℝ) * L) (l + ((k0 : ℝ) + 1) * L) ∈ 𝓝 x :=
    isOpen_Ioo.mem_nhds ⟨hxr, by linarith⟩
  refine Filter.mem_of_superset hW ?_
  intro y hy ⟨k, hk⟩
  rcases le_or_gt k k0 with hkk | hkk
  · have : (k : ℝ) * L ≤ (k0 : ℝ) * L :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hkk) hL.le
    linarith [hk.2, hy.1]
  · have hk1 : ((k0 : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hkk
    have : ((k0 : ℝ) + 1) * L ≤ (k : ℝ) * L := mul_le_mul_of_nonneg_right hk1 hL.le
    linarith [hk.1, hy.2]

/-- Smooth periodic piece: the indicator of an open set `U₁` applied to a smooth periodic `f`
that vanishes on `U₁ ∩ U₂`, where `U₁, U₂` is an open cover. -/
theorem exists_periodic_piece {L : ℝ} (f : SmoothPeriodic L) {U₁ U₂ : Set ℝ}
    (h1 : IsOpen U₁) (h2 : IsOpen U₂) (hcover : ∀ x, x ∈ U₁ ∨ x ∈ U₂)
    (hper : ∀ x, x + L ∈ U₁ ↔ x ∈ U₁)
    (hf0 : ∀ x, x ∈ U₁ → x ∈ U₂ → f.val.toFun x = 0) :
    ∃ g : SmoothPeriodic L,
      (∀ x, g.val.toFun x = U₁.indicator f.val.toFun x) ∧
      (∀ (j : ℕ) (x : ℝ), x ∈ U₁ → iteratedDeriv j g.val.toFun x = iteratedDeriv j f.val.toFun x) ∧
      (∀ (j : ℕ) (x : ℝ), x ∈ U₂ → iteratedDeriv j g.val.toFun x = 0) := by
  classical
  have hf : ContDiff ℝ ∞ f.val.toFun := smoothPeriodic_contDiff L f
  have hU2 : ∀ y ∈ U₂, U₁.indicator f.val.toFun y = 0 := by
    intro y hy
    by_cases hy1 : y ∈ U₁
    · simp [Set.indicator_of_mem hy1, hf0 y hy1 hy]
    · simp [Set.indicator_of_notMem hy1]
  have hcd : ContDiff ℝ ∞ (U₁.indicator f.val.toFun) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases hcover x with hx | hx
    · refine hf.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [h1.mem_nhds hx] with y hy using Set.indicator_of_mem hy _
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [h2.mem_nhds hx] with y hy using hU2 y hy
  have hp : Function.Periodic (U₁.indicator f.val.toFun) L := by
    intro x
    by_cases hx : x ∈ U₁
    · have : x + L ∈ U₁ := (hper x).2 hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem this, f.property x]
    · have : x + L ∉ U₁ := fun h => hx ((hper x).1 h)
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem this]
  refine ⟨⟨SmoothField.ofContDiff _ hcd, hp⟩, fun x => rfl, ?_, ?_⟩
  · intro j x hx
    have : (U₁.indicator f.val.toFun) =ᶠ[𝓝 x] f.val.toFun := by
      filter_upwards [h1.mem_nhds hx] with y hy using Set.indicator_of_mem hy _
    exact this.iteratedDeriv_eq j
  · intro j x hx
    have : (U₁.indicator f.val.toFun) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h2.mem_nhds hx] with y hy using hU2 y hy
    exact iteratedDeriv_eq_zero_of_eventuallyEq_zero j this

end NlsGge.Specification.SP03

