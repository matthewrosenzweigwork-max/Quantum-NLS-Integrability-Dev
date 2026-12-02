/-
Batch004b P1 statement skeleton, Part 02 of 09 (support-only, not rooted, no node credit).
Pieces: 26, 30, 16, 17, 18, 27, 28
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateATerm
import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateDTerm
import LiebLiniger.FixedPeriod.Quantum.VlaarWholeIdentification
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.Q1017OneBethePhysicalEigen
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part01

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

/- B4-0014-26: Increasing selections, predecessor nodes and A gap ranges -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): GapOK .A (g<pos i ∧ pos j ≤ g) is the predNode/AGaps condition here.
-- NEW (proposed): manuscript selections i₁<⋯<iᵣ are encoded by their finite set.
def LLFPB4_Selection (n r : ℕ) := {I : Finset (Fin n) // I.card = r}

-- NEW (proposed): previous selected coordinate, represented as a boundary node.

def LLFPB4_predNode {n : ℕ} (I : Finset (Fin n)) (i : Fin n) : ℕ :=
  (I.filter (fun j => j < i)).sup (fun j => j.val + 1)

-- NEW (proposed): elementary-gap bounds for A.

def LLFPB4_AGaps {n : ℕ} (I : Finset (Fin n))
    (g : Fin n → Fin (n+1)) : Prop :=
  ∀ i ∈ I, LLFPB4_predNode I i ≤ (g i).val ∧ (g i).val ≤ i.val

-- NEW (proposed)
theorem LLFPB4_predNode_le (n : ℕ) (I : Finset (Fin n)) (i : Fin n) :
    LLFPB4_predNode I i ≤ i.val
  := by
  unfold LLFPB4_predNode
  refine Finset.sup_le ?_
  intro j hj
  exact Fin.lt_def.mp (Finset.mem_filter.mp hj).2


theorem LLFPB4_ownUpper_admissible (n : ℕ) (I : Finset (Fin n)) :
    LLFPB4_AGaps I (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
  := by
  intro i _
  exact ⟨LLFPB4_predNode_le n I i, le_refl _⟩



/- B4-0014-30: Elementary gap partition of every successive A interval -/
-- NEW (proposed): total extension; only nodes 0,…,n are used.
def LLFPB4_nodeX {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then α else if h : m-1 < n then x ⟨m-1,h⟩ else α

-- AUX (piece 30): the node sequence is strictly increasing on 0..n.
theorem LLFPB4_aux_nodeX_strictMono (n : ℕ) (α : ℝ) (x : Fin n → ℝ)
    (hx : StrictMono x) (hα : ∀ j, α < x j) {m m' : ℕ} (hm : m < m') (hm' : m' ≤ n) :
    LLFPB4_nodeX α x m < LLFPB4_nodeX α x m' := by
  have h1 : m' ≠ 0 := by omega
  have h2 : m' - 1 < n := by omega
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    simp only [LLFPB4_nodeX, h1, h2, ite_true, ite_false, dite_true]
    exact hα _
  · have h3 : m ≠ 0 := by omega
    have h4 : m - 1 < n := by omega
    simp only [LLFPB4_nodeX, h1, h3, h2, h4, ite_false, dite_true]
    exact hx (Fin.mk_lt_mk.mpr (by omega))

theorem LLFPB4_aux_nodeX_mono (n : ℕ) (α : ℝ) (x : Fin n → ℝ)
    (hx : StrictMono x) (hα : ∀ j, α < x j) {m m' : ℕ} (hm : m ≤ m') (hm' : m' ≤ n) :
    LLFPB4_nodeX α x m ≤ LLFPB4_nodeX α x m' := by
  rcases hm.lt_or_eq with h | h
  · exact (LLFPB4_aux_nodeX_strictMono n α x hx hα h hm').le
  · rw [h]

theorem LLFPB4_aux_nodeX_succ (n : ℕ) (α : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    LLFPB4_nodeX α x (i.val + 1) = x i := by
  simp [LLFPB4_nodeX]

/-- AUX (piece 30): half-open intervals between nodes `p ≤ q ≤ n` split into elementary gaps. -/
theorem LLFPB4_aux_Ico_split (n : ℕ) (α : ℝ) (x : Fin n → ℝ)
    (hx : StrictMono x) (hα : ∀ j, α < x j) (p : ℕ) :
    ∀ q, p ≤ q → q ≤ n → ∀ t : ℝ,
      (t ∈ Set.Ico (LLFPB4_nodeX α x p) (LLFPB4_nodeX α x q) ↔
        ∃ g, p ≤ g ∧ g < q ∧
          t ∈ Set.Ico (LLFPB4_nodeX α x g) (LLFPB4_nodeX α x (g+1))) := by
  intro q hpq
  induction q, hpq using Nat.le_induction with
  | base =>
    intro _ t
    simp only [Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact absurd (h1.trans_lt h2) (lt_irrefl _)
    · rintro ⟨g, h1, h2, _⟩; omega
  | succ q hpq ih =>
    intro hq t
    have hq' : q ≤ n := by omega
    have hmono := LLFPB4_aux_nodeX_mono n α x hx hα hpq hq'
    constructor
    · intro ht
      rcases lt_or_ge t (LLFPB4_nodeX α x q) with h | h
      · obtain ⟨g, h1, h2, h3⟩ := (ih hq' t).mp ⟨ht.1, h⟩
        exact ⟨g, h1, by omega, h3⟩
      · exact ⟨q, hpq, by omega, h, ht.2⟩
    · rintro ⟨g, h1, h2, h3⟩
      rcases Nat.lt_or_ge g q with h | h
      · have := (ih hq' t).mpr ⟨g, h1, h, h3⟩
        exact ⟨this.1, this.2.trans_le (LLFPB4_aux_nodeX_mono n α x hx hα (Nat.le_succ q) hq)⟩
      · have : g = q := by omega
        subst this
        exact ⟨hmono.trans h3.1, h3.2⟩

-- NEW (proposed)
theorem LLFPB4_gap_partition (n : ℕ) (I : Finset (Fin n))
    (i : Fin n) (α : ℝ) (x : Fin n → ℝ)
    (hx : StrictMono x) (hα : ∀ j, α < x j) :
    Set.Ico (LLFPB4_nodeX α x (LLFPB4_predNode I i)) (x i) =
      ⋃ g ∈ Finset.Icc (LLFPB4_predNode I i) i.val,
        Set.Ico (LLFPB4_nodeX α x g) (LLFPB4_nodeX α x (g+1))
  := by
  have hp := LLFPB4_predNode_le n I i
  have key := LLFPB4_aux_Ico_split n α x hx hα (LLFPB4_predNode I i) (i.val+1) (by omega)
    (by have := i.isLt; omega)
  rw [LLFPB4_aux_nodeX_succ] at key
  ext t
  simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop]
  rw [key t]
  constructor
  · rintro ⟨g, h1, h2, h3⟩; exact ⟨g, ⟨h1, by omega⟩, h3⟩
  · rintro ⟨g, ⟨h1, h2⟩, h3⟩; exact ⟨g, h1, by omega, h3⟩


theorem LLFPB4_gap_disjoint (n : ℕ) (α : ℝ) (x : Fin n → ℝ)
    (hx : StrictMono x) (hα : ∀ j, α < x j)
    (g t : ℕ) (hg : g < n) (ht : t < n) (hne : g ≠ t) :
    Disjoint (Set.Ico (LLFPB4_nodeX α x g) (LLFPB4_nodeX α x (g+1)))
      (Set.Ico (LLFPB4_nodeX α x t) (LLFPB4_nodeX α x (t+1)))
  := by
  have key : ∀ g t : ℕ, g < t → t < n →
      Disjoint (Set.Ico (LLFPB4_nodeX α x g) (LLFPB4_nodeX α x (g+1)))
        (Set.Ico (LLFPB4_nodeX α x t) (LLFPB4_nodeX α x (t+1))) := by
    intro g t hgt ht
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have := LLFPB4_aux_nodeX_mono n α x hx hα (show g + 1 ≤ t by omega) (by omega)
    exact absurd (hy1.2.trans_le (this.trans hy2.1)) (lt_irrefl _)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key g t h ht
  · exact (key t g h hg).symm



/- B4-0014-16: Empty selection is exactly the free gauged term -/
-- NEW (names proposed).
def LLFPB4_coordinate {n : ℕ} (L : ℝ) (x : Fin n → ℝ) (v : ℕ) : ℝ :=
  if v = n+1 then L/2 else LLFPB4_nodeX (-L/2) x v

def LLFPB4_nextNode {n : ℕ} (I : Finset (Fin n)) (i : Fin n) : ℕ :=
  if h : (I.filter (fun j => i < j)).Nonempty then
    ((I.filter (fun j => i < j)).min' h).val+1
  else n+1

def LLFPB4_replaceSelected {n : ℕ} (I : Finset (Fin n))
    (x : Fin n → ℝ) (y : {i : Fin n // i ∈ I} → ℝ) : Fin n → ℝ :=
  fun i => if hi : i ∈ I then y ⟨i,hi⟩ else x i

noncomputable def LLFPB4_ASelectionTerm {n : ℕ} (L ε : ℝ) (z : ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (I : Finset (Fin n)) : ℂ :=
  (ε : ℂ)^I.card * Complex.exp (-Complex.I*z*(L : ℂ)/2) *
    ∫ y : {i : Fin n // i ∈ I} → ℝ,
      Complex.exp (Complex.I*z*∑ i : {i : Fin n // i ∈ I},
        ((x i.val-y i : ℝ) : ℂ)) * φ (LLFPB4_replaceSelected I x y)
      ∂(MeasureTheory.Measure.pi fun i : {i : Fin n // i ∈ I} =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
          (Set.Icc (LLFPB4_coordinate L x (LLFPB4_predNode I i.val)) (x i.val)))

noncomputable def LLFPB4_DSelectionTerm {n : ℕ} (L ε : ℝ) (z : ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (I : Finset (Fin n)) : ℂ :=
  (ε : ℂ)^I.card * Complex.exp (Complex.I*z*(L : ℂ)/2) *
    ∫ y : {i : Fin n // i ∈ I} → ℝ,
      Complex.exp (Complex.I*z*∑ i : {i : Fin n // i ∈ I},
        ((x i.val-y i : ℝ) : ℂ)) * φ (LLFPB4_replaceSelected I x y)
      ∂(MeasureTheory.Measure.pi fun i : {i : Fin n // i ∈ I} =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
          (Set.Icc (x i.val) (LLFPB4_coordinate L x (LLFPB4_nextNode I i.val))))

noncomputable def LLFPB4_AKernel {n : ℕ} (L ε : ℝ) (z : ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑ I : Finset (Fin n), LLFPB4_ASelectionTerm L ε z φ x I

noncomputable def LLFPB4_DKernel {n : ℕ} (L ε : ℝ) (z : ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑ I : Finset (Fin n), LLFPB4_DSelectionTerm L ε z φ x I

-- NEW (names proposed).
theorem LLFPB4_A_selection_zero {n : ℕ} (L ε : ℝ) (z : ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
  LLFPB4_ASelectionTerm L ε z φ x ∅ =
    Complex.exp (-Complex.I*z*(L : ℂ)/2) * φ x
  := by
  have hrepl : LLFPB4_replaceSelected (∅ : Finset (Fin n)) x
      (fun a => isEmptyElim a) = x := by
    funext i; simp [LLFPB4_replaceSelected]
  unfold LLFPB4_ASelectionTerm
  rw [MeasureTheory.Measure.pi_of_empty, MeasureTheory.integral_dirac]
  simp [hrepl]


theorem LLFPB4_D_selection_zero {n : ℕ} (L ε : ℝ) (z : ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
  LLFPB4_DSelectionTerm L ε z φ x ∅ =
    Complex.exp (Complex.I*z*(L : ℂ)/2) * φ x
  := by
  have hrepl : LLFPB4_replaceSelected (∅ : Finset (Fin n)) x
      (fun a => isEmptyElim a) = x := by
    funext i; simp [LLFPB4_replaceSelected]
  unfold LLFPB4_DSelectionTerm
  rw [MeasureTheory.Measure.pi_of_empty, MeasureTheory.integral_dirac]
  simp [hrepl]



/- B4-0014-17: Refining one ordinary interval at all spectator coordinates -/
-- NEW (name proposed)
theorem LLFPB4_interval_refinement {m : ℕ}
    (t : Fin (m+1) → ℝ) (f : ℝ → ℂ)
    (ht : StrictMono t) (hf : Continuous f) :
  (∫ y in t 0..t (Fin.last m), f y) =
    ∑ j : Fin m, (∫ y in t j.castSucc..t j.succ, f y)
  := by
  let a : ℕ → ℝ := fun k => if h : k < m + 1 then t ⟨k, h⟩ else t (Fin.last m)
  have ha : ∀ j : Fin m, a j = t j.castSucc := by
    intro j
    have : (j : ℕ) < m + 1 := by omega
    simp only [a, this, ↓reduceDIte] <;> rfl
  have ha' : ∀ j : Fin m, a (j + 1) = t j.succ := by
    intro j
    have : (j : ℕ) + 1 < m + 1 := by omega
    simp only [a, this, ↓reduceDIte] <;> rfl
  have h0 : a 0 = t 0 := by simp [a] <;> rfl
  have hm : a m = t (Fin.last m) := by simp [a, Fin.last]
  have key := intervalIntegral.sum_integral_adjacent_intervals (f := f)
    (μ := MeasureTheory.volume) (a := a) (n := m)
    (fun k _ => hf.intervalIntegrable _ _)
  rw [h0, hm] at key
  rw [← key, ← Fin.sum_univ_eq_sum_range (fun k => ∫ x in a k..a (k+1), f x) m]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ha j, ha' j]



/- B4-0014-18: Iterated refinement over disjoint selected intervals -/
-- NEW (name proposed).
-- CORRECTION (decidability convention, reviewer 01-40 correction 1): `abbrev` so that `Subtype.fintype`
-- is found by instance search with the canonical (computable) decidability of `∀ i, _ ≤ _ ∧ _ ≤ _`;
-- replaces pass-1's `def` + `Finite`/`Fintype.ofFinite` instances.
abbrev LLFPB4_AGapChoice {n : ℕ} (I : Finset (Fin n)) :=
  {g : {i : Fin n // i ∈ I} → Fin (n+1) //
    ∀ i, LLFPB4_predNode I i.val ≤ (g i).val ∧ (g i).val ≤ i.val.val}

/-- AUX (piece 18): closed-interval restrictions add across an interior cut point (singletons are null). -/
theorem LLFPB4_aux_restrict_Icc_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (volume : Measure ℝ).restrict (Set.Icc a c) =
      (volume : Measure ℝ).restrict (Set.Icc a b) +
        (volume : Measure ℝ).restrict (Set.Icc b c) := by
  have e : ∀ a b : ℝ, (volume : Measure ℝ).restrict (Set.Icc a b) =
      (volume : Measure ℝ).restrict (Set.Ioc a b) := fun a b =>
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  simp only [e]
  rw [← Set.Ioc_union_Ioc_eq_Ioc hab hbc, Measure.restrict_union _ measurableSet_Ioc]
  rw [Set.disjoint_left]
  intro y hy1 hy2
  exact absurd hy1.2 (not_le.mpr hy2.1)

/-- AUX (piece 18): the restricted Lebesgue measure on `[node p, node q]` is the sum over the
elementary gaps (all nodes `≤ n`). -/
theorem LLFPB4_aux_restrict_nodes (n : ℕ) (α : ℝ) (x : Fin n → ℝ)
    (hx : StrictMono x) (hα : ∀ j, α < x j) (p : ℕ) :
    ∀ q, p ≤ q → q ≤ n →
      (volume : Measure ℝ).restrict (Set.Icc (LLFPB4_nodeX α x p) (LLFPB4_nodeX α x q)) =
        ∑ g ∈ Finset.Ico p q, (volume : Measure ℝ).restrict
          (Set.Icc (LLFPB4_nodeX α x g) (LLFPB4_nodeX α x (g+1))) := by
  intro q hpq
  induction q, hpq using Nat.le_induction with
  | base =>
    intro _
    rw [Set.Icc_self, Finset.Ico_self, Finset.sum_empty, Measure.restrict_eq_zero]
    simp
  | succ q hpq ih =>
    intro hq
    rw [Finset.sum_Ico_succ_top hpq, ← ih (by omega)]
    exact LLFPB4_aux_restrict_Icc_add
      (LLFPB4_aux_nodeX_mono n α x hx hα hpq (by omega))
      (LLFPB4_aux_nodeX_mono n α x hx hα (Nat.le_succ q) hq)

/-- AUX (piece 18): the product measure of finite sums of measures is the sum over all selections. -/
theorem LLFPB4_aux_pi_finset_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → Finset κ) (ν : ι → κ → Measure ℝ) [∀ i k, IsFiniteMeasure (ν i k)]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (hμ : ∀ i, μ i = ∑ k ∈ t i, ν i k) :
    Measure.pi μ = ∑ g ∈ Fintype.piFinset t, Measure.pi (fun i => ν i (g i)) := by
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [Measure.pi_pi]
  simp_rw [hμ, Measure.coe_finsetSum, Finset.sum_apply]
  exact (Finset.prod_univ_sum t (fun i k => ν i k (s i))).symm

/-- AUX (piece 18): continuous functions are integrable for products of restricted Lebesgue measures. -/
theorem LLFPB4_aux_integrable_pi {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (F : (ι → ℝ) → ℂ) (hF : Continuous F) :
    Integrable F (Measure.pi fun i => (volume : Measure ℝ).restrict (Set.Icc (a i) (b i))) := by
  rw [← Measure.restrict_pi_pi]
  exact hF.continuousOn.integrableOn_compact (isCompact_univ_pi fun i => isCompact_Icc)

theorem LLFPB4_product_refinement {n : ℕ} (L : ℝ) (hL : 0 < L)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (hbox : ∀ i, -L/2 < x i ∧ x i < L/2)
    (I : Finset (Fin n))
    (F : ({i : Fin n // i ∈ I} → ℝ) → ℂ) (hF : Continuous F) :
  (∫ y, F y ∂(MeasureTheory.Measure.pi fun i : {i : Fin n // i ∈ I} =>
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
      (Set.Icc (LLFPB4_coordinate L x (LLFPB4_predNode I i.val)) (x i.val)))) =
  ∑ g : LLFPB4_AGapChoice I,
    ∫ y, F y ∂(MeasureTheory.Measure.pi fun i : {i : Fin n // i ∈ I} =>
      (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
        (Set.Icc (LLFPB4_coordinate L x (g.val i).val)
          (LLFPB4_coordinate L x ((g.val i).val+1))))
  := by
  have hα : ∀ j, -L/2 < x j := fun j => (hbox j).1
  have hcoord : ∀ v, v ≤ n → LLFPB4_coordinate L x v = LLFPB4_nodeX (-L/2) x v := by
    intro v hv
    simp [LLFPB4_coordinate, show v ≠ n+1 by omega]
  let T : {i : Fin n // i ∈ I} → Finset (Fin (n+1)) := fun i =>
    Finset.univ.filter (fun k => LLFPB4_predNode I i.val ≤ k.val ∧ k.val ≤ i.val.val)
  let ν : {i : Fin n // i ∈ I} → Fin (n+1) → Measure ℝ := fun _ k =>
    (volume : Measure ℝ).restrict
      (Set.Icc (LLFPB4_coordinate L x k.val) (LLFPB4_coordinate L x (k.val+1)))
  have : ∀ i k, IsFiniteMeasure (ν i k) := fun i k => by
    simp only [ν]; infer_instance
  have hμ : ∀ i : {i : Fin n // i ∈ I},
      (volume : Measure ℝ).restrict
        (Set.Icc (LLFPB4_coordinate L x (LLFPB4_predNode I i.val)) (x i.val)) =
      ∑ k ∈ T i, ν i k := by
    intro i
    have hp := LLFPB4_predNode_le n I i.val
    have hi := i.val.isLt
    have h1 := LLFPB4_aux_restrict_nodes n (-L/2) x hx hα (LLFPB4_predNode I i.val)
      (i.val.val+1) (by omega) (by omega)
    rw [LLFPB4_aux_nodeX_succ] at h1
    rw [hcoord _ (by omega), h1]
    refine (Finset.sum_bij (fun (k : Fin (n+1)) _ => k.val) ?_ ?_ ?_ ?_).symm
    · intro k hk
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_Ico]; omega
    · intro k _ k' _ h; exact Fin.ext h
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro k hk
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [ν]
      rw [hcoord _ (by omega), hcoord _ (by omega)]
  have hpi : (Measure.pi fun i : {i : Fin n // i ∈ I} =>
      (volume : Measure ℝ).restrict
        (Set.Icc (LLFPB4_coordinate L x (LLFPB4_predNode I i.val)) (x i.val))) =
      ∑ g ∈ Fintype.piFinset T, Measure.pi (fun i => ν i (g i)) :=
    LLFPB4_aux_pi_finset_sum T ν _ hμ
  rw [hpi, integral_finsetSum_measure]
  · refine Finset.sum_subtype (p := fun g : {i : Fin n // i ∈ I} → Fin (n+1) =>
      ∀ i, LLFPB4_predNode I i.val ≤ (g i).val ∧ (g i).val ≤ i.val.val) _ ?_
      (fun g => ∫ y, F y ∂(Measure.pi (fun i => ν i (g i))))
    intro g
    simp [T, Fintype.mem_piFinset]
  · intro g _
    exact LLFPB4_aux_integrable_pi _ _ F hF



/- B4-0014-27: Input slots and their explicit order-rank equivalence -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): Cfg.inKey, Cfg.sortPerm, Cfg.inKey_injective (rank bijection via Tuple.sort).
-- NEW (proposed): slot i is y_i when selected, otherwise spectator x_i.
def LLFPB4_slotKey {n : ℕ} (I : Finset (Fin n))
    (g : Fin n → Fin (n+1)) (i : Fin n) : ℕ :=
  if i ∈ I then 2*(g i).val+1 else 2*(i.val+1)

-- NEW (proposed): actual rank function, before its finite-codomain lift.

def LLFPB4_rankNat {n : ℕ} (I : Finset (Fin n))
    (g : Fin n → Fin (n+1)) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => LLFPB4_slotKey I g j < LLFPB4_slotKey I g i)).card

-- NEW (proposed)
theorem LLFPB4_slotKey_injective (n : ℕ) (I : Finset (Fin n))
    (g : Fin n → Fin (n+1)) (hg : LLFPB4_AGaps I g) :
    Function.Injective (LLFPB4_slotKey I g)
  := by
  have hlt : ∀ i j : Fin n, i ∈ I → j ∈ I → i < j → (g i).val < (g j).val := by
    intro i j hi hj hij
    have h1 : i.val + 1 ≤ LLFPB4_predNode I j := by
      unfold LLFPB4_predNode
      exact Finset.le_sup (f := fun j : Fin n => j.val + 1)
        (Finset.mem_filter.mpr ⟨hi, hij⟩)
    have h2 := (hg i hi).2
    have h3 := (hg j hj).1
    omega
  intro i j hij
  unfold LLFPB4_slotKey at hij
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp only [hi, hj, ↓reduceIte] at hij
  · rcases lt_trichotomy i j with h | h | h
    · have := hlt i j hi hj h; omega
    · exact h
    · have := hlt j i hj hi h; omega
  · omega
  · omega
  · apply Fin.ext; omega


theorem LLFPB4_rank_lt (n : ℕ) (I : Finset (Fin n))
    (g : Fin n → Fin (n+1)) (i : Fin n) :
    LLFPB4_rankNat I g i < n
  := by
  unfold LLFPB4_rankNat
  have := Finset.card_lt_card (Finset.filter_ssubset.mpr
    ⟨i, Finset.mem_univ i, by simp⟩ :
    Finset.univ.filter (fun j => LLFPB4_slotKey I g j < LLFPB4_slotKey I g i) ⊂ Finset.univ)
  simpa using this


theorem LLFPB4_rank_bijective (n : ℕ) (I : Finset (Fin n))
    (g : Fin n → Fin (n+1)) (hg : LLFPB4_AGaps I g) :
    Function.Bijective (fun i : Fin n =>
      (⟨LLFPB4_rankNat I g i, LLFPB4_rank_lt n I g i⟩ : Fin n))
  := by
  have hinj := LLFPB4_slotKey_injective n I g hg
  have hmono : ∀ i j : Fin n, LLFPB4_slotKey I g i < LLFPB4_slotKey I g j →
      LLFPB4_rankNat I g i < LLFPB4_rankNat I g j := by
    intro i j hij
    unfold LLFPB4_rankNat
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨i, ?_, ?_⟩)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans hij
    · simpa using hij
    · simp
  rw [← Finite.injective_iff_bijective]
  intro i j hij
  have hij' : LLFPB4_rankNat I g i = LLFPB4_rankNat I g j := congrArg Fin.val hij
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hinj h)) with h | h
  · exact absurd hij' (hmono i j h).ne
  · exact absurd hij'.symm (hmono j i h).ne



/- B4-0014-28: Finite A endpoint configurations and label assignments -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): Cfg Side.A n (bundled structure), Cfg.equivCore, Cfg.weight, Cfg.nLower; card 1/3/22/246/3672 in EndpointConfigChecks.
-- NEW (proposed): finite raw data; spectator fields are canonicalized by AValid.
structure LLFPB4_ARaw (n : ℕ) where
  selected : Finset (Fin n)
  gap : Fin n → Fin (n+1)
  upper : Fin n → Bool
  label : Equiv.Perm (Fin n)
  deriving Fintype, DecidableEq

def LLFPB4_AValid {n : ℕ} (c : LLFPB4_ARaw n) : Prop :=
  LLFPB4_AGaps c.selected c.gap ∧
    ∀ i, i ∉ c.selected → c.gap i = 0 ∧ c.upper i = false

-- CORRECTION (decidability convention, reviewer 41-80 global defects 1-2): explicit `DecidablePred` instances
-- (no blanket `Classical.propDecidable`) and a computable `Fintype` via `Subtype.fintype`.
instance LLFPB4_AGaps_decidable {n : ℕ} (I : Finset (Fin n)) (g : Fin n → Fin (n+1)) :
    Decidable (LLFPB4_AGaps I g) := by
  unfold LLFPB4_AGaps; infer_instance

instance LLFPB4_AValid_decidable {n : ℕ} : DecidablePred (@LLFPB4_AValid n) := by
  intro c; unfold LLFPB4_AValid; infer_instance

abbrev LLFPB4_ACfg (n : ℕ) := {c : LLFPB4_ARaw n // LLFPB4_AValid c}

noncomputable def LLFPB4_rankEquiv {n : ℕ} (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun i => ⟨LLFPB4_rankNat c.selected c.gap i,
      LLFPB4_rank_lt n c.selected c.gap i⟩)
    (LLFPB4_rank_bijective n c.selected c.gap hc.1)

def LLFPB4_invCount {n : ℕ} (c : LLFPB4_ARaw n) : ℕ :=
  ∑ i : Fin n, (Finset.univ.filter (fun j =>
    LLFPB4_slotKey c.selected c.gap i < LLFPB4_slotKey c.selected c.gap j ∧
      c.label j < c.label i)).card

def LLFPB4_slotAmp {n : ℕ} (h : ℂ) (K : Fin n → ℂ)
    (c : LLFPB4_ARaw n) : ℂ :=
  (-1 : ℂ)^LLFPB4_invCount c * ∏ i : Fin n,
    ∏ j ∈ Finset.univ.filter (fun j =>
      LLFPB4_slotKey c.selected c.gap i < LLFPB4_slotKey c.selected c.gap j),
      (K (c.label j)-K (c.label i)-h)

def LLFPB4_weight {n : ℕ} (h z : ℂ) (K : Fin n → ℂ)
    (c : LLFPB4_ARaw n) : ℂ :=
  LLFPB4_slotAmp h K c * h^c.selected.card *
    (-1 : ℂ)^(c.selected.filter (fun i => c.upper i = false)).card *
    ∏ i ∈ Finset.univ.filter (fun i => i ∉ c.selected), (z-K (c.label i))

-- NEW (proposed)
theorem LLFPB4_weight_empty (n : ℕ) (c : LLFPB4_ARaw n)
    (h z : ℂ) (K : Fin n → ℂ) (hc : c.selected = ∅) :
    LLFPB4_weight h z K c =
      LLFPB4_slotAmp h K c * ∏ i : Fin n, (z-K (c.label i))
  := by
  unfold LLFPB4_weight
  simp [hc]

end LiebLiniger.FixedPeriod.Quantum
