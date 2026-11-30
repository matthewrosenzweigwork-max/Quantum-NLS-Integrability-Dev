import NlsGge.InfiniteVolume.Hierarchy.TemporalMixedRegularity

/-!
# Compact spatial-jet supremum bounds for HI-10

Smoothness on the genuine compact product establishes boundedness before
using the real supremum. No subpolynomial or energy hypothesis is needed.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
open CP7HI10Probe

variable {ι : Type} [Fintype ι]

theorem jetSup_set_bddAbove {u : (ι → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2))
    (A : ℕ) (a b : ι → ℝ) (L : ℝ) :
    BddAbove {z : ℝ | ∃ m : ℕ, m ≤ A ∧ ∃ t ∈ Icc a b,
      ∃ x ∈ Icc (-L) L, z = ‖iteratedDeriv m (u t) x‖} := by
  classical
  have hb (m : Fin (A + 1)) : ∃ C : ℝ, ∀ p ∈ Icc a b ×ˢ Icc (-L) L,
      ‖iteratedDeriv m.val (u p.1) p.2‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
      (TemporalSupport.contDiff_spatial_jet hu m.val).continuous.norm.continuousOn
    exact ⟨C, fun p hp => hC (mem_image_of_mem _ hp)⟩
  choose C hC using hb
  refine ⟨∑ m : Fin (A + 1), max 0 (C m), ?_⟩
  rintro z ⟨m, hm, t, ht, x, hx, rfl⟩
  let i : Fin (A + 1) := ⟨m, by omega⟩
  exact (hC i (t, x) ⟨ht, hx⟩).trans
    ((le_max_right 0 (C i)).trans
      (Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ i)))

theorem jetSup_nonneg (A : ℕ) (u : (ι → ℝ) → ℝ → ℂ)
    (a b : ι → ℝ) (L : ℝ) : 0 ≤ jetSup A u a b L := by
  apply Real.sSup_nonneg
  rintro z ⟨m, hm, t, ht, x, hx, rfl⟩
  exact norm_nonneg _

theorem spatial_jet_le_jetSup {u : (ι → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2))
    {A m : ℕ} (hm : m ≤ A) {a b t : ι → ℝ} (ht : t ∈ Icc a b)
    {L x : ℝ} (hx : x ∈ Icc (-L) L) :
    ‖iteratedDeriv m (u t) x‖ ≤ jetSup A u a b L :=
  le_csSup (jetSup_set_bddAbove hu A a b L) ⟨m, hm, t, ht, x, hx, rfl⟩

theorem jetSup_mono_order {u : (ι → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2))
    {A B : ℕ} (hAB : A ≤ B) (a b : ι → ℝ) (L : ℝ) :
    jetSup A u a b L ≤ jetSup B u a b L := by
  apply Real.sSup_le _ (jetSup_nonneg B u a b L)
  rintro z ⟨m, hm, t, ht, x, hx, rfl⟩
  exact spatial_jet_le_jetSup hu (hm.trans hAB) ht hx

/-- The finite jet sum in HI-09 is uniformly bounded by the exact maximum
in HI-10. The cardinality factor depends only on the fixed jet order. -/
theorem spatial_jet_sum_pow_le {u : (ι → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2))
    (A M : ℕ) {a b t : ι → ℝ} (ht : t ∈ Icc a b)
    {L x : ℝ} (hx : x ∈ Icc (-L) L) :
    (1 + ∑ k ∈ Finset.range (A + 1), ‖iteratedDeriv k (u t) x‖) ^ M ≤
      ((A + 1 : ℕ) : ℝ) ^ M * (1 + jetSup A u a b L) ^ M := by
  have hsum : (∑ k ∈ Finset.range (A + 1), ‖iteratedDeriv k (u t) x‖) ≤
      ((A + 1 : ℕ) : ℝ) * jetSup A u a b L := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (A + 1), jetSup A u a b L := by
        apply Finset.sum_le_sum
        intro k hk
        exact spatial_jet_le_jetSup hu (by simpa using Finset.mem_range.mp hk) ht hx
      _ = _ := by simp
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hA : (1 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos A
  nlinarith

/-- A finite family of jet factors has one common order, exponent and positive
constant. All are chosen before the field and compact box. -/
theorem finite_jet_factor_bound {I : Type} [Fintype I]
    (A M : I → ℕ) (C : I → ℝ) :
    ∃ A₀ M₀ : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (u : (ι → ℝ) → ℝ → ℂ),
        ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2) →
      ∀ (a b : ι → ℝ) (L : ℝ) (i : I),
        C i * (1 + jetSup (A i) u a b L) ^ M i ≤
          C₀ * (1 + jetSup A₀ u a b L) ^ M₀ := by
  classical
  let A₀ := Finset.univ.sup A
  let M₀ := Finset.univ.sup M
  let C₀ := 1 + ∑ i : I, max 0 (C i)
  have hC₀ : 0 < C₀ := by
    dsimp [C₀]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg (fun _ _ => le_max_left _ _))
  refine ⟨A₀, M₀, C₀, hC₀, fun u hu a b L i => ?_⟩
  have hAi : A i ≤ A₀ := Finset.le_sup (Finset.mem_univ i)
  have hMi : M i ≤ M₀ := Finset.le_sup (Finset.mem_univ i)
  have hCi : C i ≤ C₀ := by
    exact (le_max_right 0 (C i)).trans
      ((Finset.single_le_sum (fun _ _ => le_max_left 0 _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one))
  have hp : (1 + jetSup (A i) u a b L) ^ M i ≤
      (1 + jetSup A₀ u a b L) ^ M₀ :=
    (pow_le_pow_left₀ (by linarith [jetSup_nonneg (A i) u a b L])
      (add_le_add (le_refl 1) (jetSup_mono_order hu hAi a b L)) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (jetSup_nonneg A₀ u a b L)) hMi)
  exact mul_le_mul hCi hp (pow_nonneg (by linarith [jetSup_nonneg (A i) u a b L]) _) hC₀.le

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
