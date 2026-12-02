/-
Batch005 E5 (completeness) statement skeleton, Part 9 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-381, 0013-332.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P9_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part4
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part5
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part6
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part7
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part8

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-381
-- NEW (name proposed)
noncomputable def LLFPB4_B5_finsetLabelEnum {ι : Type*} (B : Finset ι) :
    Fin B.card ≃ {a : ι // a ∈ B} :=
  B.equivFin.symm

-- NEW (name proposed); explicit finite-prefix fibre correspondence and inverse.
def LLFPB4_B5_prefixFiberEquiv
    (a : ℕ → ℝ) (q : ℕ) (x : ℝ)
    (hbound : ∀ j : ℕ, a j = x → j < q) :
    {j : ℕ // a j = x} ≃ {i : Fin q // a i.val = x} where
  toFun j := ⟨⟨j.val, hbound j.val j.property⟩, j.property⟩
  invFun i := ⟨i.val.val, i.property⟩
  left_inv := by intro j; rfl
  right_inv := by intro i; cases i; rfl

-- AUX-BEGIN LLFPB4_B5_local_missing_branch
theorem LLFPB5_aux_E5P9_eigenspace_count
    (R : H →L[ℂ] H) (hc : IsCompactOperator R) (b : HilbertBasis ℕ ℂ H) (lamt : ℕ → ℝ)
    (hlam0 : ∀ j, 0 ≤ lamt j)
    (hb : ∀ j, R (b j) = ((1 + (lamt j : ℂ))⁻¹) • b j) (y : ℝ) (hy : 0 ≤ y) :
    Set.Finite {j | lamt j = y} ∧
      Module.End.eigenspace R.toLinearMap ((((1 + y)⁻¹ : ℝ)) : ℂ) =
        Submodule.span ℂ (b '' {j | lamt j = y}) ∧
      Module.finrank ℂ (Module.End.eigenspace R.toLinearMap ((((1 + y)⁻¹ : ℝ)) : ℂ)) =
        Set.ncard {j | lamt j = y} := by
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < 1 + x := fun x hx => by linarith
  have hset : {j | (1 + lamt j)⁻¹ = (1 + y)⁻¹} = {j | lamt j = y} := by
    ext j
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      have := inv_injective h
      linarith
    · intro h; rw [h]
  have he : ∀ j, R (b j) = (((1 + lamt j)⁻¹ : ℝ) : ℂ) • b j := by
    intro j; rw [hb j]; push_cast; rfl
  have h378 := LLFPB4_B5_positive_eigenspace_basis_block R hc b (fun j => (1 + lamt j)⁻¹) he
    ((1 + y)⁻¹) (inv_pos.2 (hpos y hy))
  rw [hset] at h378
  exact h378

theorem LLFPB5_aux_E5P9_label_family
    {ι : Type*} (R : H →L[ℂ] H) (hc : IsCompactOperator R) (hs : R.IsSymmetric)
    (b : HilbertBasis ℕ ℂ H) (lamt : ℕ → ℝ) (hlam0 : ∀ j, 0 ≤ lamt j)
    (hb : ∀ j, R (b j) = ((1 + (lamt j : ℂ))⁻¹) • b j)
    (u : ι → H) (hu : Orthonormal ℂ u) (e : ι → ℝ) (he0 : ∀ a, 0 ≤ e a)
    (he : ∀ a, R (u a) = ((1 + (e a : ℂ))⁻¹) • u a) (y : ℝ) (hy : 0 ≤ y) :
    Set.ncard {a | e a = y} ≤ Set.ncard {j | lamt j = y} ∧
      ((∃ v : H, ‖v‖ = 1 ∧ R v = ((1 + (y : ℂ))⁻¹) • v ∧ ∀ a, inner ℂ (u a) v = 0) ↔
        Set.ncard {a | e a = y} < Set.ncard {j | lamt j = y}) := by
  classical
  obtain ⟨hJfin, hVspan, hVrank⟩ := LLFPB5_aux_E5P9_eigenspace_count R hc b lamt hlam0 hb y hy
  set V := Module.End.eigenspace R.toLinearMap ((((1 + y)⁻¹ : ℝ)) : ℂ) with hV
  have hVfd : FiniteDimensional ℂ V := by
    rw [hVspan]; exact FiniteDimensional.span_of_finite ℂ (hJfin.image b)
  have hAfin : Set.Finite {a | e a = y} :=
    (LLFPB4_B5_finite_initial_energy_labels R hc u hu e he0 he y hy).subset
      (fun a ha => le_of_eq ha)
  set A : Set ι := {a | e a = y} with hA
  have hAq : Nat.card A = A.ncard := Nat.card_coe_set_eq A
  haveI : Finite A := hAfin.to_subtype
  set q := Nat.card A with hq
  let equivA : A ≃ Fin q := Finite.equivFin A
  let w : Fin q → H := fun i => u (equivA.symm i).1
  have hwon : Orthonormal ℂ w :=
    hu.comp _ (Subtype.val_injective.comp equivA.symm.injective)
  have hcast : ((1 + y)⁻¹ : ℝ) = ((1 + y)⁻¹ : ℝ) := rfl
  have hscal : (((1 + y)⁻¹ : ℝ) : ℂ) = (1 + (y : ℂ))⁻¹ := by push_cast; rfl
  have hwV : ∀ i, w i ∈ V := by
    intro i
    rw [hV, Module.End.mem_eigenspace_iff, hscal]
    have hai : e (equivA.symm i).1 = y := (equivA.symm i).2
    show R (u (equivA.symm i).1) = _
    rw [he, hai]
  have hle : q ≤ Module.finrank ℂ V := LLFPB4_B5_orthonormal_count_le_finrank V q w hwon hwV
  refine ⟨by rw [← hAq, ← hVrank]; exact hle, ?_⟩
  rw [← hAq, ← hVrank]
  have hpos := LLFPB4_B5_missing_dimension_pos_iff V q w hwon hwV
  constructor
  · rintro ⟨v, hv1, hRv, hort⟩
    refine hpos.2 ⟨v, ?_, hv1, fun i => hort _⟩
    rw [hV, Module.End.mem_eigenspace_iff, hscal]
    exact hRv
  · intro hlt
    obtain ⟨x, hxV, hx1, hxo⟩ := hpos.1 hlt
    have hRx : R x = ((1 + (y : ℂ))⁻¹) • x := by
      rw [hV, Module.End.mem_eigenspace_iff, hscal] at hxV
      exact hxV
    refine ⟨x, hx1, hRx, fun a => ?_⟩
    by_cases hay : e a = y
    · have ha : a ∈ A := hay
      have := hxo (equivA ⟨a, ha⟩)
      simpa [w] using this
    · -- eigenvectors of the symmetric R with different eigenvalues are orthogonal
      have hsym : inner ℂ (R (u a)) x = inner ℂ (u a) (R x) := hs (u a) x
      rw [he a, hRx, inner_smul_left, inner_smul_right] at hsym
      have hconj : (starRingEnd ℂ) ((1 + (e a : ℂ))⁻¹) = (1 + (e a : ℂ))⁻¹ := by
        have : (1 + (e a : ℂ))⁻¹ = (((1 + e a)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [this]; exact Complex.conj_ofReal _
      rw [hconj] at hsym
      have hne : (1 + (e a : ℂ))⁻¹ - (1 + (y : ℂ))⁻¹ ≠ 0 := by
        intro h0
        have h1 : (1 + (e a : ℂ))⁻¹ = (1 + (y : ℂ))⁻¹ := sub_eq_zero.1 h0
        have h2 : (1 + (e a : ℂ)) = (1 + (y : ℂ)) := inv_injective h1
        apply hay
        have : (e a : ℂ) = (y : ℂ) := add_left_cancel h2
        exact_mod_cast this
      have hmul : ((1 + (e a : ℂ))⁻¹ - (1 + (y : ℂ))⁻¹) * inner ℂ (u a) x = 0 := by
        linear_combination hsym
      exact (mul_eq_zero.1 hmul).resolve_left hne

theorem LLFPB5_aux_E5P9_count_ofFn {n : ℕ} (g : Fin n → ℝ) (y : ℝ) :
    Multiset.count y (↑(List.ofFn g) : Multiset ℝ) = (Finset.univ.filter (fun i => g i = y)).card := by
  classical
  rw [← Fin.univ_val_map g, Multiset.count_map]
  rw [Finset.card_def, Finset.filter_val]
  congr 2
  ext i
  simp [eq_comm]

theorem LLFPB5_aux_E5P9_card_enum {α : Type*} (F : Finset α) (f : α → ℝ) (y : ℝ) :
    (Finset.univ.filter (fun k : Fin F.card => f (F.equivFin.symm k).1 = y)).card =
      (F.filter (fun a => f a = y)).card := by
  classical
  refine Finset.card_bij (fun k _ => (F.equivFin.symm k).1) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_filter.2 ⟨(F.equivFin.symm k).2, hk⟩
  · intro k _ k' _ h
    exact F.equivFin.symm.injective (Subtype.ext h)
  · intro a ha
    obtain ⟨haF, hfa⟩ := Finset.mem_filter.1 ha
    refine ⟨F.equivFin ⟨a, haF⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using hfa
    · simp

theorem LLFPB5_aux_E5P9_card_prefix (K : ℕ) (g : ℕ → ℝ) (y : ℝ) :
    (Finset.univ.filter (fun i : Fin K => g i.val = y)).card =
      ((Finset.range K).filter (fun j => g j = y)).card := by
  classical
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 i.2, hi⟩
  · intro i _ i' _ h
    exact Fin.ext h
  · intro j hj
    obtain ⟨hjK, hgj⟩ := Finset.mem_filter.1 hj
    exact ⟨⟨j, Finset.mem_range.1 hjK⟩, by simpa using hgj, rfl⟩
-- AUX-END
-- NEW (name proposed)
theorem LLFPB4_B5_local_missing_branch
    {ι : Type*} (T : ℝ≥0) (R : ℝ≥0 → H →L[ℂ] H)
    (b : ℝ≥0 → HilbertBasis ℕ ℂ H) (lam : ℝ≥0 → ℕ → ℝ)
    (hc : ∀ t : ℝ≥0, t ≤ T → IsCompactOperator (R t))
    (hsym : ∀ t : ℝ≥0, t ≤ T → (R t).IsSymmetric)
    (hlam0 : ∀ t : ℝ≥0, t ≤ T → ∀ j : ℕ, 0 ≤ lam t j)
    (hlamindex : ∀ t : ℝ≥0, t ≤ T → Monotone (lam t))
    (hlamcont : ∀ j : ℕ, ContinuousOn (fun t => lam t j) (Set.Iic T))
    (hlammono : ∀ j : ℕ, MonotoneOn (fun t => lam t j) (Set.Iic T))
    (hlaminf : Filter.Tendsto (lam 0) Filter.atTop Filter.atTop)
    (hb : ∀ t : ℝ≥0, t ≤ T → ∀ j : ℕ,
      R t (b t j) = ((1 + (lam t j : ℂ))⁻¹) • b t j)
    (u : ι → ℝ≥0 → H) (e : ι → ℝ≥0 → ℝ)
    (hON : ∀ t : ℝ≥0, t ≤ T → Orthonormal ℂ (fun a => u a t))
    (he0 : ∀ t : ℝ≥0, t ≤ T → ∀ a : ι, 0 ≤ e a t)
    (hecont : ∀ a : ι, ContinuousOn (e a) (Set.Iic T))
    (hemono : ∀ a : ι, MonotoneOn (e a) (Set.Iic T))
    (he : ∀ t : ℝ≥0, t ≤ T → ∀ a : ι,
      R t (u a t) = ((1 + (e a t : ℂ))⁻¹) • u a t)
    (hfinite : ∀ C : ℝ, 0 ≤ C → Set.Finite {a : ι | e a 0 ≤ C})
    (E : ℝ) (s : ℝ≥0) (hs0 : 0 < s) (hsT : s ≤ T)
    (hmissing : LLFPB4_B5_missing R u E s) :
    ∃ a : ℝ≥0, a < s ∧ ∃ g : ℝ≥0 → ℝ,
      ContinuousOn g (Set.Icc a s) ∧ MonotoneOn g (Set.Icc a s) ∧
        g s ≤ E ∧ ∀ t : ℝ≥0, t ∈ Set.Icc a s → g t ≤ E →
          LLFPB4_B5_missing R u E t := by
  classical
  obtain ⟨e0, he00, he0E, v0, hv01, hRv0, hvort0⟩ := hmissing
  have hE0 : 0 ≤ E := he00.trans he0E
  have h0T : (0 : ℝ≥0) ∈ Set.Iic T := by simp
  have hsI : s ∈ Set.Iic T := hsT
  -- Step 1: a cutoff C > E avoiding the finitely many relevant values
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, ∀ j ≥ K0, E + 1 < lam 0 j :=
    Filter.eventually_atTop.1 (hlaminf.eventually_gt_atTop (E + 1))
  have hlam_s_ge : ∀ j, lam 0 j ≤ lam s j := fun j => hlammono j h0T hsI (by simp)
  have hAfin : Set.Finite {a : ι | e a 0 ≤ E + 1} := hfinite (E + 1) (by linarith)
  obtain ⟨C, hCI, hCP⟩ := (Set.Ioo_infinite (show E < E + 1 by linarith)).exists_notMem_finset
    ((Finset.range K0).image (fun j => lam s j) ∪ hAfin.toFinset.image (fun a => e a s))
  have hCE : E < C := hCI.1
  have hC1 : C < E + 1 := hCI.2
  have havoidL : ∀ j, lam s j ≠ C := by
    intro j hj
    by_cases hjK : j < K0
    · exact hCP (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjK, hj⟩))
    · have h1 := hK0 j (not_lt.1 hjK)
      have h2 := hlam_s_ge j
      linarith
  have havoidE : ∀ a, e a s ≠ C := by
    intro a ha
    by_cases hle : e a 0 ≤ E + 1
    · exact hCP (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨a, hAfin.mem_toFinset.2 hle, ha⟩))
    · have h1 : e a 0 ≤ e a s := hemono a h0T hsI (by simp)
      linarith [not_le.1 hle]
  -- Step 2: locally constant spectral and label index sets below C
  obtain ⟨K, δ1, hδ1, hK⟩ := LLFPB4_B5_full_cutoff_local_constant T lam hlamcont hlammono hlaminf
    s hsT C havoidL
  have hfinC : Set.Finite {a : ι | e a 0 ≤ C} := hfinite C (by linarith)
  obtain ⟨δ2, hδ2, hlab⟩ := LLFPB4_B5_label_cutoff_local_constant T e hecont hemono s hsT C hfinC
    havoidE
  set δ : ℝ := min δ1 δ2 with hδdef
  have hδ : 0 < δ := lt_min hδ1 hδ2
  have hBfin : Set.Finite {a : ι | e a s < C} :=
    hfinC.subset fun a ha => (hemono a h0T hsI (by simp)).trans ha.le
  set BF := hBfin.toFinset with hBF
  have hN1 : ∀ t : ℝ≥0, t ≤ T → dist t s < δ → ∀ j, (lam t j < C ↔ j < K ∧ lam s j < C) := by
    intro t htT hd j
    exact Set.ext_iff.1 (hK t htT (lt_of_lt_of_le hd (min_le_left _ _))) j
  have hN2 : ∀ t : ℝ≥0, t ≤ T → dist t s < δ → ∀ a, (e a t < C ↔ a ∈ BF) := by
    intro t htT hd a
    have := Set.ext_iff.1 (hlab t htT (lt_of_lt_of_le hd (min_le_right _ _))) a
    rw [hBF, Set.Finite.mem_toFinset]
    exact this
  -- Step 3: finite enumerations
  let aT : ℝ≥0 → Fin K → ℝ := fun t i => lam t i.val
  let cT : ℝ≥0 → Fin BF.card → ℝ := fun t k => e (BF.equivFin.symm k).1 t
  have hcntC : ∀ t y, Multiset.count y (↑(List.ofFn (cT t)) : Multiset ℝ) =
      (BF.filter (fun a => e a t = y)).card := by
    intro t y
    rw [LLFPB5_aux_E5P9_count_ofFn]
    exact LLFPB5_aux_E5P9_card_enum BF (fun a => e a t) y
  have hcntA : ∀ t y, Multiset.count y (↑(List.ofFn (aT t)) : Multiset ℝ) =
      ((Finset.range K).filter (fun j => lam t j = y)).card := by
    intro t y
    rw [LLFPB5_aux_E5P9_count_ofFn]
    exact LLFPB5_aux_E5P9_card_prefix K (lam t) y
  -- set conversions for energies below C
  have hset1 : ∀ t : ℝ≥0, t ≤ T → dist t s < δ → ∀ y, y < C →
      ({a : ι | e a t = y} : Set ι) = ↑(BF.filter (fun a => e a t = y)) := by
    intro t htT hd y hy
    ext a
    simp only [Set.mem_setOf_eq, Finset.coe_filter]
    constructor
    · intro h
      exact ⟨(hN2 t htT hd a).1 (h ▸ hy), h⟩
    · intro h; exact h.2
  have hset2 : ∀ t : ℝ≥0, t ≤ T → dist t s < δ → ∀ y, y < C →
      ({j : ℕ | lam t j = y} : Set ℕ) = ↑((Finset.range K).filter (fun j => lam t j = y)) := by
    intro t htT hd y hy
    ext j
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
    constructor
    · intro h
      exact ⟨((hN1 t htT hd j).1 (h ▸ hy)).1, h⟩
    · intro h; exact h.2
  -- multiset inclusion of the label energies in the spectrum
  have hincl : ∀ t : ℝ≥0, t ≤ T → dist t s < δ →
      (↑(List.ofFn (cT t)) : Multiset ℝ) ≤ ↑(List.ofFn (aT t)) := by
    intro t htT hd
    rw [Multiset.le_iff_count]
    intro y
    rw [hcntC, hcntA]
    by_cases hyC : y < C
    · by_cases hy0 : 0 ≤ y
      · have hfam := (LLFPB5_aux_E5P9_label_family (R t) (hc t htT) (hsym t htT) (b t) (lam t)
          (hlam0 t htT) (hb t htT) (fun a => u a t) (hON t htT) (fun a => e a t) (he0 t htT)
          (he t htT) y hy0).1
        rw [hset1 t htT hd y hyC, hset2 t htT hd y hyC, Set.ncard_coe_finset,
          Set.ncard_coe_finset] at hfam
        exact hfam
      · have : BF.filter (fun a => e a t = y) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun a _ h => hy0 (h ▸ he0 t htT a)
        rw [this]; simp
    · have : BF.filter (fun a => e a t = y) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun a ha h => hyC (by
          have := (hN2 t htT hd a).2 ha
          rw [h] at this; exact this)
      rw [this]; simp
  have hsd : dist s s < δ := by rw [dist_self]; exact hδ
  -- Step 4: the missing energy e0 is a remaining energy at s
  have hcard_le : BF.card ≤ K := by
    have := Multiset.card_le_card (hincl s hsT hsd)
    simpa using this
  have hmem0 : e0 ∈ ((↑(List.ofFn (aT s)) : Multiset ℝ) - ↑(List.ofFn (cT s))) := by
    rw [← Multiset.count_pos, Multiset.count_sub, hcntA, hcntC]
    have hE0C : e0 < C := lt_of_le_of_lt he0E hCE
    have hfam := (LLFPB5_aux_E5P9_label_family (R s) (hc s hsT) (hsym s hsT) (b s) (lam s)
      (hlam0 s hsT) (hb s hsT) (fun a => u a s) (hON s hsT) (fun a => e a s) (he0 s hsT)
      (he s hsT) e0 he00).2
    have hlt := hfam.1 ⟨v0, hv01, hRv0, hvort0⟩
    rw [hset1 s hsT hsd e0 hE0C, hset2 s hsT hsd e0 hE0C, Set.ncard_coe_finset,
      Set.ncard_coe_finset] at hlt
    omega
  have hlenM := LLFPB5_aux_E5P8_sort_length (aT s) (cT s) (hincl s hsT hsd)
  have hmemL : e0 ∈ (((↑(List.ofFn (aT s)) : Multiset ℝ) - ↑(List.ofFn (cT s))).sort (· ≤ ·)) :=
    (Multiset.mem_sort _).2 hmem0
  obtain ⟨i0, hi0, hi0e⟩ := List.mem_iff_getElem.1 hmemL
  have hi0' : i0 < K - BF.card := hlenM ▸ hi0
  let j0 : Fin (K - BF.card) := ⟨i0, hi0'⟩
  have hg0 : LLFPB4_B5_remainingEnergy (aT s) (cT s) j0 = e0 := by
    unfold LLFPB4_B5_remainingEnergy
    rw [List.getD_eq_getElem _ _ hi0]
    exact hi0e
  -- Step 5: the interval [a0, s]
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs0
  set η : ℝ := min (δ / 2) ((s : ℝ) / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηs : η ≤ (s : ℝ) / 2 := min_le_right _ _
  let a0 : ℝ≥0 := ⟨(s : ℝ) - η, by linarith⟩
  have ha0s : a0 < s := by
    rw [← NNReal.coe_lt_coe]
    show (s : ℝ) - η < s
    linarith
  have hIcc : ∀ t ∈ Set.Icc a0 s, t ≤ T ∧ dist t s < δ := by
    intro t ht
    refine ⟨ht.2.trans hsT, ?_⟩
    rw [NNReal.dist_eq, abs_lt]
    have h1 : (s : ℝ) - η ≤ t := by exact_mod_cast ht.1
    have h2 : (t : ℝ) ≤ s := by exact_mod_cast ht.2
    have h3 : η ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith
  have hsubI : Set.Icc a0 s ⊆ Set.Iic T := fun t ht => ht.2.trans hsT
  let g : ℝ≥0 → ℝ := fun t => LLFPB4_B5_remainingEnergy (aT t) (cT t) j0
  have hcontg : ContinuousOn g (Set.Icc a0 s) :=
    LLFPB4_B5_remainingEnergy_continuous (Set.Icc a0 s) aT cT
      (fun i => (hlamcont i.val).mono hsubI) (fun k => (hecont _).mono hsubI)
      (fun t ht => hincl t (hIcc t ht).1 (hIcc t ht).2) j0
  have hmem_g : ∀ t ∈ Set.Icc a0 s,
      g t ∈ ((↑(List.ofFn (aT t)) : Multiset ℝ) - ↑(List.ofFn (cT t))) := by
    intro t ht
    have hinc := hincl t (hIcc t ht).1 (hIcc t ht).2
    have hlen' := LLFPB5_aux_E5P8_sort_length (aT t) (cT t) hinc
    have hj : j0.val < (((↑(List.ofFn (aT t)) : Multiset ℝ) - ↑(List.ofFn (cT t))).sort (· ≤ ·)).length := by
      rw [hlen']; exact j0.2
    have hgt : g t = ((((↑(List.ofFn (aT t)) : Multiset ℝ) - ↑(List.ofFn (cT t))).sort (· ≤ ·))[j0.val]'hj) :=
      List.getD_eq_getElem _ _ hj
    rw [hgt]
    exact (Multiset.mem_sort _).1 (List.getElem_mem hj)
  have hselect : ∀ t : ℝ≥0, a0 ≤ t → t ≤ s → ∃ j, g t = lam t j := by
    intro t h1 h2
    have hmg := hmem_g t ⟨h1, h2⟩
    have hxA := Multiset.mem_of_le (Multiset.sub_le_self _ _) hmg
    rw [Multiset.mem_coe, List.mem_ofFn] at hxA
    obtain ⟨i, hi⟩ := hxA
    exact ⟨i.val, hi.symm⟩
  have hmonog : MonotoneOn g (Set.Icc a0 s) :=
    LLFPB4_B5_continuous_selection_monotone_interval a0 s lam
      (fun j => (hlamcont j).mono hsubI) (fun j => (hlammono j).mono hsubI)
      (Filter.tendsto_atTop_mono (fun j => hlammono j h0T (hsubI ⟨le_rfl, ha0s.le⟩) (by simp))
        hlaminf)
      g hcontg hselect
  refine ⟨a0, ha0s, g, hcontg, hmonog, ?_, ?_⟩
  · show LLFPB4_B5_remainingEnergy (aT s) (cT s) j0 ≤ E
    rw [hg0]; exact he0E
  · intro t ht hgE
    obtain ⟨htT, htd⟩ := hIcc t ht
    have hmg := hmem_g t ht
    have hxA := Multiset.mem_of_le (Multiset.sub_le_self _ _) hmg
    rw [Multiset.mem_coe, List.mem_ofFn] at hxA
    obtain ⟨i, hi⟩ := hxA
    have hx0 : 0 ≤ g t := by
      have : g t = lam t i.val := hi.symm
      rw [this]; exact hlam0 t htT i.val
    have hxC : g t < C := lt_of_le_of_lt hgE hCE
    have hcount := Multiset.count_pos.2 hmg
    rw [Multiset.count_sub, hcntA, hcntC] at hcount
    have hlt : (BF.filter (fun a => e a t = g t)).card <
        ((Finset.range K).filter (fun j => lam t j = g t)).card := by omega
    have hlt' : Set.ncard {a | e a t = g t} < Set.ncard {j | lam t j = g t} := by
      rw [hset1 t htT htd (g t) hxC, hset2 t htT htd (g t) hxC, Set.ncard_coe_finset,
        Set.ncard_coe_finset]
      exact hlt
    have hfam := (LLFPB5_aux_E5P9_label_family (R t) (hc t htT) (hsym t htT) (b t) (lam t)
      (hlam0 t htT) (hb t htT) (fun a => u a t) (hON t htT) (fun a => e a t) (he0 t htT)
      (he t htT) (g t) hx0).2
    obtain ⟨v, hv1, hRv, hvort⟩ := hfam.2 hlt'
    exact ⟨g t, hx0, hgE, v, hv1, hRv, hvort⟩

-- B4-0013-332
theorem LLFPB4_B5_norm_resolvent_continuation
    {ι : Type*} (T : ℝ≥0) (R : ℝ≥0 → H →L[ℂ] H)
    (u : ι → ℝ≥0 → H) (e : ι → ℝ≥0 → ℝ)
    (hinf : ¬ FiniteDimensional ℂ H)
    (hR : ContinuousOn R (Set.Iic T))
    (hc : ∀ t ≤ T, IsCompactOperator (R t))
    (hs : ∀ t ≤ T, (R t).IsSymmetric)
    (hp : ∀ t ≤ T, ∀ x : H, 0 ≤ (inner ℂ x (R t x)).re)
    (hi : ∀ t ≤ T, Function.Injective (R t))
    (hn : ∀ t ≤ T, ‖R t‖ ≤ 1)
    (ho : ∀ s ≤ T, ∀ t ≤ T, s ≤ t → ∀ x : H,
      (inner ℂ x (R t x)).re ≤ (inner ℂ x (R s x)).re)
    (hu : ∀ a, ContinuousOn (u a) (Set.Iic T))
    (hON : ∀ t ≤ T, Orthonormal ℂ (fun a => u a t))
    (he0 : ∀ t ≤ T, ∀ a, 0 ≤ e a t)
    (he : ∀ t ≤ T, ∀ a,
      R t (u a t) = ((1 + (e a t : ℂ))⁻¹) • u a t)
    (hcomplete0 : (Submodule.span ℂ (Set.range (fun a => u a 0))).topologicalClosure = ⊤) :
    ∀ t ≤ T, (Submodule.span ℂ (Set.range (fun a => u a t))).topologicalClosure = ⊤ := by
  classical
  -- ordered eigenbases of the compact resolvents
  have hex : ∀ t : ℝ≥0, t ≤ T → ∃ (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ), (∀ n, 0 < μ n) ∧
      Antitone μ ∧ Filter.Tendsto μ Filter.atTop (nhds 0) ∧
      (∀ n, R t (b n) = (μ n : ℂ) • b n) :=
    fun t ht => LLFPB4_B5_ordered_compact_eigenbasis (R t) (hc t ht) (hs t ht) (hp t ht) (hi t ht)
      hinf
  have : Nonempty (HilbertBasis ℕ ℂ H) := by
    obtain ⟨b0, _⟩ := hex 0 (by simp)
    exact ⟨b0⟩
  have : Nonempty (ℕ → ℝ) := ⟨fun _ => 0⟩
  choose! b μ hμpos hμanti hμtend hbeig using hex
  set lam : ℝ≥0 → ℕ → ℝ := fun t j => LLFPB4_B5_energyOfWeight (μ t j) with hlam
  have hlam0 : ∀ t : ℝ≥0, t ≤ T → ∀ j, 0 ≤ lam t j := fun t ht j =>
    LLFPB4_B5_ordered_energy_nonnegative (R t) (b t) (μ t) (hbeig t ht) (hμpos t ht) (hn t ht) j
  have hbl : ∀ t : ℝ≥0, t ≤ T → ∀ j, R t (b t j) = ((1 + (lam t j : ℂ))⁻¹) • b t j := by
    intro t ht j
    rw [hbeig t ht j]
    congr 1
    have hμ0 : (μ t j : ℂ) ≠ 0 := by exact_mod_cast (hμpos t ht j).ne'
    simp only [hlam, LLFPB4_B5_energyOfWeight]
    push_cast
    rw [show (1 : ℂ) + ((μ t j : ℂ)⁻¹ - 1) = (μ t j : ℂ)⁻¹ by ring, inv_inv]
  have hlamindex : ∀ t : ℝ≥0, t ≤ T → Monotone (lam t) := by
    intro t ht i j hij
    simp only [hlam, LLFPB4_B5_energyOfWeight]
    have := inv_anti₀ (hμpos t ht j) (hμanti t ht hij)
    linarith
  have hcm : ∀ j, ContinuousOn (fun t => lam t j) (Set.Iic T) ∧ MonotoneOn (fun t => lam t j) (Set.Iic T) :=
    fun j => LLFPB4_B5_ordered_energy_continuous_monotone T R b μ hR hbeig hμanti hμpos ho j
  have hinfty : Filter.Tendsto (lam 0) Filter.atTop Filter.atTop :=
    LLFPB4_B5_ordered_energy_escape (μ 0) (hμpos 0 (by simp)) (hμtend 0 (by simp))
  have hecont : ∀ a, ContinuousOn (e a) (Set.Iic T) := fun a =>
    LLFPB4_B5_label_energy_continuous T R (fun t => u a t) (e a) hR (hu a)
      (fun t ht => (hON t ht).1 a) (fun t ht => he0 t ht a) (fun t ht => he t ht a)
  have hselect : ∀ a, ∀ t : ℝ≥0, t ≤ T → ∃ j, e a t = lam t j := by
    intro a t ht
    have hne : u a t ≠ 0 := by
      intro h0
      have : ‖u a t‖ = 1 := (hON t ht).1 a
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    obtain ⟨j, hj⟩ := LLFPB4_B5_nonzero_eigenvalue_from_basis (R t) (b t) (μ t) (hbeig t ht)
      (u a t) hne ((1 + (e a t : ℂ))⁻¹) (he t ht a)
    refine ⟨j, ?_⟩
    have hpos : 0 < 1 + e a t := by linarith [he0 t ht a]
    have hreal : (1 + e a t)⁻¹ = μ t j := by exact_mod_cast hj
    have : 1 + e a t = (μ t j)⁻¹ := by rw [← hreal, inv_inv]
    simp only [hlam, LLFPB4_B5_energyOfWeight]
    linarith
  have hemono : ∀ a, MonotoneOn (e a) (Set.Iic T) := fun a =>
    LLFPB4_B5_continuous_selection_monotone T lam (fun j => (hcm j).1) (fun j => (hcm j).2)
      hinfty (e a) (hecont a) (hselect a)
  have hfinite : ∀ C : ℝ, 0 ≤ C → Set.Finite {a | e a 0 ≤ C} := fun C hC =>
    LLFPB4_B5_finite_initial_energy_labels (R 0) (hc 0 (by simp)) (fun a => u a 0)
      (hON 0 (by simp)) (fun a => e a 0) (fun a => he0 0 (by simp) a) (fun a => he 0 (by simp) a) C hC
  -- no bounded-energy missing vector at any time
  have hZ : ∀ E : ℝ, {t : ℝ≥0 | t ≤ T ∧ LLFPB4_B5_missing R u E t} = ∅ := by
    intro E
    refine LLFPB4_B5_no_first_missing_time T _
      (LLFPB4_B5_missing_times_closed T R u E hR hu
        (LLFPB4_B5_bounded_eigenvectors_precompact T R hR hc E))
      (fun t ht => ht.1) ?_ E ?_
    · rintro ⟨_, e1, _, _, v, hv1, _, hort⟩
      have hker : Submodule.span ℂ (Set.range (fun a => u a 0)) ≤ LinearMap.ker (((innerSL ℂ v : H →L[ℂ] ℂ)) : H →ₗ[ℂ] ℂ) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨a, rfl⟩
        have h1 := hort a
        have h2 : inner ℂ v (u a 0) = (starRingEnd ℂ) (inner ℂ (u a 0) v) := (inner_conj_symm v (u a 0)).symm
        show innerSL ℂ v (u a 0) = 0
        rw [innerSL_apply_apply, h2, h1]; simp
      have hcl : (Submodule.span ℂ (Set.range (fun a => u a 0))).topologicalClosure ≤
          LinearMap.ker (((innerSL ℂ v : H →L[ℂ] ℂ)) : H →ₗ[ℂ] ℂ) :=
        Submodule.topologicalClosure_minimal _ hker (ContinuousLinearMap.isClosed_ker _)
      rw [hcomplete0] at hcl
      have hv : v ∈ LinearMap.ker (((innerSL ℂ v : H →L[ℂ] ℂ)) : H →ₗ[ℂ] ℂ) := hcl trivial
      have h0 : inner ℂ v v = 0 := hv
      have : v = 0 := inner_self_eq_zero.1 h0
      rw [this, norm_zero] at hv1
      exact zero_ne_one hv1
    · intro s hsZ hs0
      obtain ⟨a, has, g, _, hgm, hgs, hgZ⟩ := LLFPB4_B5_local_missing_branch T R b lam hc hs hlam0
        hlamindex (fun j => (hcm j).1) (fun j => (hcm j).2) hinfty hbl u e hON he0 hecont hemono he
        hfinite E s hs0 hsZ.1 hsZ.2
      exact ⟨a, has, g, hgm, hgs, fun t ht hgt => ⟨ht.2.trans hsZ.1, hgZ t ht hgt⟩⟩
  intro t ht
  by_contra hcon
  have hnd : ¬ Dense (Submodule.span ℂ (Set.range (fun a => u a t)) : Set H) := by
    rwa [Submodule.dense_iff_topologicalClosure_eq_top]
  obtain ⟨r, hr0, hr1, v, hv1, hRv, hort⟩ := LLFPB4_B5_nondense_family_missing_eigenvector
    (R t) (hc t ht) (hs t ht) (hn t ht) (b t) (μ t) (hμpos t ht) (hbeig t ht) (fun a => u a t)
    (hON t ht) (fun a => (1 + e a t)⁻¹) (fun a => by
      rw [he t ht a]; push_cast; rfl) hnd
  have hmiss : LLFPB4_B5_missing R u (r⁻¹ - 1) t := by
    refine ⟨r⁻¹ - 1, ?_, le_rfl, v, hv1, ?_, hort⟩
    · have := one_le_inv₀ hr0 |>.2 hr1
      linarith
    · rw [hRv]
      congr 1
      have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
      push_cast
      rw [show (1 : ℂ) + ((r : ℂ)⁻¹ - 1) = (r : ℂ)⁻¹ by ring, inv_inv]
  have : t ∈ {t : ℝ≥0 | t ≤ T ∧ LLFPB4_B5_missing R u (r⁻¹ - 1) t} := ⟨ht, hmiss⟩
  rw [hZ] at this
  exact this

end LiebLiniger.FixedPeriod.Quantum
