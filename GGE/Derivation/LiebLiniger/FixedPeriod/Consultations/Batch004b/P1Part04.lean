/-
Batch004b P1 statement skeleton, Part 04 of 09 (support-only, not rooted, no node credit).
Pieces: 111, 112, 22, 23, 24, 25, 33, 34, 35, 36, 37
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateATerm
import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateDTerm
import LiebLiniger.FixedPeriod.Quantum.VlaarWholeIdentification
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.Q1017OneBethePhysicalEigen
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part01
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part02
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part03

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

/- B4-0014-111: Expanding a product of endpoint differences over explicit Boolean choices -/
-- NEW (names proposed): the actual induction bijection and its inverse.
def LLFPB4_bitSplit (r : ℕ) (e : Fin (r+1) → Bool) : Bool × (Fin r → Bool) :=
  (e 0, fun j => e j.succ)

def LLFPB4_bitJoin (r : ℕ) (e : Bool × (Fin r → Bool)) : Fin (r+1) → Bool :=
  Fin.cases e.1 e.2

theorem LLFPB4_bitJoin_split (r : ℕ) :
  Function.LeftInverse (LLFPB4_bitJoin r) (LLFPB4_bitSplit r)
  := by
  intro e
  funext j
  induction j using Fin.cases with
  | zero => simp [LLFPB4_bitJoin, LLFPB4_bitSplit]
  | succ j => simp [LLFPB4_bitJoin, LLFPB4_bitSplit]


theorem LLFPB4_bitSplit_join (r : ℕ) :
  Function.RightInverse (LLFPB4_bitJoin r) (LLFPB4_bitSplit r)
  := by
  rintro ⟨b, f⟩
  simp [LLFPB4_bitJoin, LLFPB4_bitSplit]


/-- AUX (piece 111): the product of endpoint differences over an arbitrary finite index type. -/
theorem LLFPB4_aux_P04_endpoint_product_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lower upper : ι → ℂ) :
    (∏ j : ι, (upper j - lower j)) =
      ∑ e : ι → Bool, ∏ j : ι, (if e j then upper j else -(lower j)) := by
  have h : ∀ j, upper j - lower j = ∑ b : Bool, (if b then upper j else -(lower j)) := by
    intro j
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring
  rw [Finset.prod_congr rfl (fun j _ => h j)]
  exact Fintype.prod_sum (fun j (b : Bool) => if b then upper j else -(lower j))


theorem LLFPB4_endpoint_product_expansion {r : ℕ} (lower upper : Fin r → ℂ) :
  (∏ j : Fin r, (upper j-lower j)) =
    ∑ e : Fin r → Bool,
      ∏ j : Fin r, (if e j then upper j else -(lower j))
  := by
  exact LLFPB4_aux_P04_endpoint_product_expansion lower upper



/- B4-0014-112: Explicit equivalence of endpoint configurations and literal source choices -/
-- NEW (proposed): literal choices before assigning labels to attached slot addresses.
def LLFPB4_SourceChoice (n : ℕ) :=
  Σ I : Finset (Fin n), LLFPB4_AGapChoice I ×
    Equiv.Perm (Fin n) × ({i : Fin n // i ∈ I} → Bool)

def LLFPB4_sourceGap {n : ℕ} (s : LLFPB4_SourceChoice n) (i : Fin n) : Fin (n+1) :=
  if hi : i ∈ s.1 then s.2.1.val ⟨i,hi⟩ else 0

def LLFPB4_sourceUpper {n : ℕ} (s : LLFPB4_SourceChoice n) (i : Fin n) : Bool :=
  if hi : i ∈ s.1 then s.2.2.2 ⟨i,hi⟩ else false

noncomputable def LLFPB4_sourceRank {n : ℕ} (s : LLFPB4_SourceChoice n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun i => ⟨LLFPB4_rankNat s.1 (LLFPB4_sourceGap s) i,
      LLFPB4_rank_lt n s.1 (LLFPB4_sourceGap s) i⟩)
    (LLFPB4_rank_bijective n s.1 (LLFPB4_sourceGap s) (by
      intro i hi
      simpa [LLFPB4_sourceGap, hi] using s.2.1.property ⟨i,hi⟩))

noncomputable def LLFPB4_sourceEncode {n : ℕ} (s : LLFPB4_SourceChoice n) : LLFPB4_ACfg n :=
  ⟨{ selected := s.1, gap := LLFPB4_sourceGap s,
      upper := LLFPB4_sourceUpper s,
      label := (LLFPB4_sourceRank s).trans s.2.2.1 }, by
    constructor
    · intro i hi
      simpa [LLFPB4_sourceGap, hi] using s.2.1.property ⟨i,hi⟩
    · intro i hi
      simp [LLFPB4_sourceGap, LLFPB4_sourceUpper, hi]⟩

noncomputable def LLFPB4_sourceDecode {n : ℕ} (c : LLFPB4_ACfg n) : LLFPB4_SourceChoice n :=
  ⟨c.val.selected,
    ⟨⟨fun i => c.val.gap i.val, fun i => c.property.1 i.val i.property⟩,
      (LLFPB4_rankEquiv c.val c.property).symm.trans c.val.label,
      fun i => c.val.upper i.val⟩⟩

/-- AUX (piece 112): the rank equivalence of the encoded configuration is `sourceRank`. -/
theorem LLFPB4_aux_P04_rankEquiv_encode {n : ℕ} (s : LLFPB4_SourceChoice n) :
    LLFPB4_rankEquiv (LLFPB4_sourceEncode s).val (LLFPB4_sourceEncode s).property =
      LLFPB4_sourceRank s := by
  apply Equiv.ext
  intro i
  rfl

/-- AUX (piece 112): `sourceGap` of the decoded data is the original gap function. -/
theorem LLFPB4_aux_P04_sourceGap_decode {n : ℕ} (c : LLFPB4_ACfg n) :
    LLFPB4_sourceGap (LLFPB4_sourceDecode c) = c.val.gap := by
  funext i
  unfold LLFPB4_sourceGap LLFPB4_sourceDecode
  by_cases hi : i ∈ c.val.selected
  · simp [hi]
  · simp [hi, (c.property.2 i hi).1]

theorem LLFPB4_aux_P04_sourceUpper_decode {n : ℕ} (c : LLFPB4_ACfg n) :
    LLFPB4_sourceUpper (LLFPB4_sourceDecode c) = c.val.upper := by
  funext i
  unfold LLFPB4_sourceUpper LLFPB4_sourceDecode
  by_cases hi : i ∈ c.val.selected
  · simp [hi]
  · simp [hi, (c.property.2 i hi).2]

theorem LLFPB4_aux_P04_sourceRank_decode {n : ℕ} (c : LLFPB4_ACfg n) :
    LLFPB4_sourceRank (LLFPB4_sourceDecode c) = LLFPB4_rankEquiv c.val c.property := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  show LLFPB4_rankNat _ (LLFPB4_sourceGap (LLFPB4_sourceDecode c)) i = LLFPB4_rankNat _ _ i
  rw [LLFPB4_aux_P04_sourceGap_decode]
  rfl

instance LLFPB4_SourceChoice_fintype (n : ℕ) : Fintype (LLFPB4_SourceChoice n) := by
  unfold LLFPB4_SourceChoice; infer_instance


-- NEW (proposed)
theorem LLFPB4_sourceDecode_encode (n : ℕ) (s : LLFPB4_SourceChoice n) :
    LLFPB4_sourceDecode (LLFPB4_sourceEncode s) = s

-- NEW (proposed)
  := by
  obtain ⟨I, ⟨g, hg⟩, σ, u⟩ := s
  have hr := LLFPB4_aux_P04_rankEquiv_encode (⟨I, ⟨g, hg⟩, σ, u⟩ : LLFPB4_SourceChoice n)
  unfold LLFPB4_sourceDecode
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
  · funext (i : {i : Fin n // i ∈ I})
    refine (dif_pos (i.property : (i : Fin n) ∈ I)).trans ?_
    rfl
  · apply Equiv.ext
    intro i
    simp only [Equiv.trans_apply]
    rw [hr]
    simp [LLFPB4_sourceEncode]
  · funext (i : {i : Fin n // i ∈ I})
    refine (dif_pos (i.property : (i : Fin n) ∈ I)).trans ?_
    rfl


theorem LLFPB4_sourceEncode_decode (n : ℕ) (c : LLFPB4_ACfg n) :
    LLFPB4_sourceEncode (LLFPB4_sourceDecode c) = c

-- NEW (proposed)
  := by
  have hgap := LLFPB4_aux_P04_sourceGap_decode c
  have hup := LLFPB4_aux_P04_sourceUpper_decode c
  have hrk := LLFPB4_aux_P04_sourceRank_decode c
  apply Subtype.ext
  obtain ⟨⟨sel, gap, up, lab⟩, hc⟩ := c
  simp only at hgap hup hrk
  show LLFPB4_ARaw.mk _ _ _ _ = LLFPB4_ARaw.mk _ _ _ _
  rw [LLFPB4_ARaw.mk.injEq]
  refine ⟨rfl, hgap, hup, ?_⟩
  apply Equiv.ext
  intro i
  change ((LLFPB4_rankEquiv ⟨sel, gap, up, lab⟩ hc).symm.trans lab)
    (LLFPB4_sourceRank (LLFPB4_sourceDecode ⟨⟨sel, gap, up, lab⟩, hc⟩) i) = lab i
  rw [hrk]
  simp


theorem LLFPB4_source_weight (n : ℕ) (s : LLFPB4_SourceChoice n)
    (h z : ℂ) (K : Fin n → ℂ) :
    LLFPB4_weight h z K (LLFPB4_sourceEncode s).val =
      LLFPB4_amp h K s.2.2.1 * h^s.1.card *
      (-1 : ℂ)^((Finset.univ : Finset {i : Fin n // i ∈ s.1}).filter
        (fun i => s.2.2.2 i = false)).card *
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ s.1),
        (z-K (s.2.2.1 (LLFPB4_sourceRank s i)))
  := by
  have hc := (LLFPB4_sourceEncode s).property
  have hlab : (LLFPB4_sourceRank s).symm.trans (LLFPB4_sourceEncode s).val.label = s.2.2.1 := by
    apply Equiv.ext
    intro i
    simp [LLFPB4_sourceEncode]
  have hcard : ((LLFPB4_sourceEncode s).val.selected.filter
      (fun i => (LLFPB4_sourceEncode s).val.upper i = false)).card =
      ((Finset.univ : Finset {i : Fin n // i ∈ s.1}).filter
        (fun i => s.2.2.2 i = false)).card := by
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.1 hi).1⟩) ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_filter.1 hi
      simp only [LLFPB4_sourceEncode, LLFPB4_sourceUpper] at this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [this.1] using this.2
    · intro a ha b hb h
      exact congrArg Subtype.val h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨b.val, Finset.mem_filter.2 ⟨b.property, ?_⟩, rfl⟩
      simp only [LLFPB4_sourceEncode, LLFPB4_sourceUpper]
      simpa [b.property] using hb
  unfold LLFPB4_weight
  rw [LLFPB4_slotAmp_eq_amp n _ hc h K, LLFPB4_aux_P04_rankEquiv_encode, hlab, hcard]
  rfl


-- NEW (proposed)
noncomputable def LLFPB4_sourceEquiv (n : ℕ) : LLFPB4_ACfg n ≃ LLFPB4_SourceChoice n :=
  { toFun := LLFPB4_sourceDecode
    invFun := LLFPB4_sourceEncode
    left_inv := LLFPB4_sourceEncode_decode n
    right_inv := LLFPB4_sourceDecode_encode n }


/-- AUX (Part 04): for selected `i < j`, `gap i ≤ i` and `i + 1 ≤ gap j`. -/
theorem LLFPB4_aux_P04_sel_lt {n : ℕ} (c : LLFPB4_ARaw n) (hc : LLFPB4_AValid c) {i j : Fin n}
    (hi : i ∈ c.selected) (hj : j ∈ c.selected) (hij : i < j) :
    (c.gap i).val ≤ i.val ∧ i.val + 1 ≤ (c.gap j).val := by
  refine ⟨(hc.1 i hi).2, ?_⟩
  have h1 : i.val + 1 ≤ LLFPB4_predNode c.selected j := by
    unfold LLFPB4_predNode
    exact Finset.le_sup (f := fun j : Fin n => j.val + 1) (Finset.mem_filter.mpr ⟨hi, hij⟩)
  exact h1.trans (hc.1 j hj).1

theorem LLFPB4_aux_P04_dest_sel {n : ℕ} (c : LLFPB4_ARaw n) {i : Fin n} (hi : i ∈ c.selected) :
    LLFPB4_dest c i = (c.gap i).val + (if c.upper i then 1 else 0) := by
  unfold LLFPB4_dest; rw [if_pos hi]

theorem LLFPB4_aux_P04_dest_unsel {n : ℕ} (c : LLFPB4_ARaw n) {i : Fin n} (hi : i ∉ c.selected) :
    LLFPB4_dest c i = i.val + 1 := by
  unfold LLFPB4_dest; rw [if_neg hi]

/-- AUX (Part 04): two distinct occupants of the same output node. -/
theorem LLFPB4_aux_P04_occ_pair {n : ℕ} (c : LLFPB4_ARaw n) (hc : LLFPB4_AValid c) (p : Fin n)
    {u v : Fin n} (hu : u ∈ LLFPB4_occupants c (p.val+1))
    (hv : v ∈ LLFPB4_occupants c (p.val+1)) (huv : u < v) :
    u = p ∧ v ∈ c.selected ∧
      (u ∈ c.selected → (c.gap u).val = u.val ∧ c.upper u = true ∧
        (c.gap v).val = u.val + 1 ∧ c.upper v = false) := by
  have hu' : LLFPB4_dest c u = p.val + 1 := (Finset.mem_filter.1 hu).2
  have hv' : LLFPB4_dest c v = p.val + 1 := (Finset.mem_filter.1 hv).2
  have hlt : u.val < v.val := huv
  by_cases hvs : v ∈ c.selected
  · by_cases hus : u ∈ c.selected
    · obtain ⟨h1, h2⟩ := LLFPB4_aux_P04_sel_lt c hc hus hvs huv
      rw [LLFPB4_aux_P04_dest_sel c hus] at hu'
      rw [LLFPB4_aux_P04_dest_sel c hvs] at hv'
      have hbu : c.upper u = true := by
        by_contra hb
        have hb' : c.upper u = false := by simpa using hb
        rw [hb'] at hu'
        simp at hu'
        omega
      have hbv : c.upper v = false := by
        by_contra hb
        have hb' : c.upper v = true := by simpa using hb
        rw [hb'] at hv'
        rw [hbu] at hu'
        simp at hv' hu'
        omega
      rw [hbu] at hu'
      rw [hbv] at hv'
      simp at hu' hv'
      refine ⟨Fin.ext (by omega), hvs, fun _ => ⟨by omega, hbu, by omega, hbv⟩⟩
    · rw [LLFPB4_aux_P04_dest_unsel c hus] at hu'
      exact ⟨Fin.ext (by omega), hvs, fun h => absurd h hus⟩
  · rw [LLFPB4_aux_P04_dest_unsel c hvs] at hv'
    exfalso
    by_cases hus : u ∈ c.selected
    · have hg := (hc.1 u hus).2
      rw [LLFPB4_aux_P04_dest_sel c hus] at hu'
      split_ifs at hu' <;> omega
    · rw [LLFPB4_aux_P04_dest_unsel c hus] at hu'
      omega

theorem LLFPB4_aux_P04_occ_card_le_two {n : ℕ} (c : LLFPB4_ARaw n) (hc : LLFPB4_AValid c) (p : Fin n) :
    (LLFPB4_occupants c (p.val+1)).card ≤ 2 := by
  have h1 : ((LLFPB4_occupants c (p.val+1)).erase p).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hne
    rw [Finset.mem_erase] at ha hb
    rcases lt_or_gt_of_ne hne with h | h
    · exact ha.1 (LLFPB4_aux_P04_occ_pair c hc p ha.2 hb.2 h).1
    · exact hb.1 (LLFPB4_aux_P04_occ_pair c hc p hb.2 ha.2 h).1
  have h2 := Finset.pred_card_le_card_erase (s := LLFPB4_occupants c (p.val+1)) (a := p)
  omega


/-- AUX (Part 04): general-index version of piece 15 (`Fintype.card` replaces `r`). -/
theorem LLFPB4_aux_P04_box_exp_product_gen {ι : Type*} [Fintype ι]
    (ε : ℝ) (z : ℂ) (a : ι → ℂ) (u v : ι → ℝ)
    (huv : ∀ j, u j ≤ v j) (haz : ∀ j, a j ≠ z) :
    (ε : ℂ)^(Fintype.card ι) *
      (∫ y : ι → ℝ,
        (∏ j : ι, Complex.exp (Complex.I * (a j - z) * (y j : ℂ)))
        ∂(MeasureTheory.Measure.pi fun j : ι =>
          (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (u j) (v j)))) =
      ∏ j : ι,
        ((Complex.I * (ε : ℂ)) / (z - a j) *
          (Complex.exp (Complex.I * (a j - z) * (v j : ℂ)) -
           Complex.exp (Complex.I * (a j - z) * (u j : ℂ)))) := by
  have key : ∫ y : ι → ℝ, (∏ j : ι, Complex.exp (Complex.I * (a j - z) * (y j : ℂ)))
      ∂(MeasureTheory.Measure.pi fun j : ι =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (u j) (v j))) =
      ∏ j : ι, ∫ t : ℝ, Complex.exp (Complex.I * (a j - z) * (t : ℂ))
        ∂((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (u j) (v j))) :=
    MeasureTheory.integral_fintype_prod_eq_prod (𝕜 := ℂ)
      (fun (j : ι) (t : ℝ) => Complex.exp (Complex.I * (a j - z) * (t : ℂ)))
  rw [key]
  have hε : (ε : ℂ) ^ (Fintype.card ι) = ∏ _j : ι, (ε : ℂ) := by simp
  rw [hε, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (huv j)]
  exact LLFPB4_interval_endpoint ε (u j) (v j) (a j) z (haz j)

/-- AUX (Part 04): one selected coordinate (unique index type). -/
theorem LLFPB4_aux_P04_unique_integral {ι : Type*} [Fintype ι] [Unique ι]
    (ε x0 u v : ℝ) (k z : ℂ) (huv : u ≤ v) (hzk : k ≠ z)
    (F : (ι → ℝ) → ℂ)
    (hF : ∀ y, F y = Complex.exp (Complex.I * z * ((x0 - y default : ℝ) : ℂ)) *
      Complex.exp (Complex.I * k * (y default : ℂ))) :
    (ε : ℂ) * ∫ y, F y ∂(MeasureTheory.Measure.pi fun _ : ι =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc u v)) =
      Complex.exp (Complex.I * z * (x0 : ℂ)) *
        ((Complex.I * (ε : ℂ)) / (z - k) *
          (Complex.exp (Complex.I * (k - z) * (v : ℂ)) -
            Complex.exp (Complex.I * (k - z) * (u : ℂ)))) := by
  have hF' : F = fun y => Complex.exp (Complex.I * z * (x0 : ℂ)) *
      ∏ j : ι, Complex.exp (Complex.I * (k - z) * (y j : ℂ)) := by
    funext y
    rw [hF y]
    simp only [Finset.univ_unique, Finset.prod_singleton]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hF', MeasureTheory.integral_const_mul]
  simp only [Finset.univ_unique, Finset.prod_singleton]
  have := LLFPB4_aux_P04_box_exp_product_gen (ι := ι) ε z (fun _ => k) (fun _ => u) (fun _ => v)
    (fun _ => huv) (fun _ => hzk)
  simp only [Finset.univ_unique, Finset.prod_singleton, Fintype.card_unique, pow_one] at this
  rw [← mul_assoc, mul_comm (ε : ℂ), mul_assoc, this]


/-- AUX (piece 22): integrals against a product of closed-interval measures only see the open box. -/
theorem LLFPB4_aux_P04_pi_integral_congr {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (F G : (ι → ℝ) → ℂ) (h : ∀ y, (∀ i, a i < y i ∧ y i < b i) → F y = G y) :
    ∫ y, F y ∂(Measure.pi fun i => (volume : Measure ℝ).restrict (Set.Icc (a i) (b i))) =
    ∫ y, G y ∂(Measure.pi fun i => (volume : Measure ℝ).restrict (Set.Icc (a i) (b i))) := by
  have e : (Measure.pi fun i => (volume : Measure ℝ).restrict (Set.Icc (a i) (b i))) =
      Measure.pi fun i => (volume : Measure ℝ).restrict (Set.Ioo (a i) (b i)) := by
    congr 1
    funext i
    exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  rw [e, ← Measure.restrict_pi_pi]
  exact setIntegral_congr_fun (MeasurableSet.univ_pi fun i => measurableSet_Ioo)
    (fun y hy => h y (fun i => hy i (Set.mem_univ i)))

/-- AUX (piece 22): the label of an encoded source choice. -/
theorem LLFPB4_aux_P04_encode_label {n : ℕ} (s : LLFPB4_SourceChoice n) (i : Fin n) :
    (LLFPB4_sourceEncode s).val.label i = s.2.2.1 (LLFPB4_sourceRank s i) := rfl

theorem LLFPB4_aux_P04_encode_selected {n : ℕ} (s : LLFPB4_SourceChoice n) :
    (LLFPB4_sourceEncode s).val.selected = s.1 := rfl

theorem LLFPB4_aux_P04_encode_upper {n : ℕ} (s : LLFPB4_SourceChoice n) (j : {i : Fin n // i ∈ s.1}) :
    (LLFPB4_sourceEncode s).val.upper j.val = s.2.2.2 j := by
  simp [LLFPB4_sourceEncode, LLFPB4_sourceUpper, j.property]

theorem LLFPB4_aux_P04_encode_dest {n : ℕ} (s : LLFPB4_SourceChoice n) (j : {i : Fin n // i ∈ s.1}) :
    LLFPB4_dest (LLFPB4_sourceEncode s).val j.val =
      (s.2.1.val j).val + (if s.2.2.2 j then 1 else 0) := by
  rw [LLFPB4_aux_P04_dest_sel _ (by exact j.property), LLFPB4_aux_P04_encode_upper]
  simp [LLFPB4_sourceEncode, LLFPB4_sourceGap, j.property]

theorem LLFPB4_aux_P04_slotAmp_encode {n : ℕ} (s : LLFPB4_SourceChoice n) (h : ℂ) (K : Fin n → ℂ) :
    LLFPB4_slotAmp h K (LLFPB4_sourceEncode s).val = LLFPB4_amp h K s.2.2.1 := by
  have hc := (LLFPB4_sourceEncode s).property
  have hlab : (LLFPB4_sourceRank s).symm.trans (LLFPB4_sourceEncode s).val.label = s.2.2.1 := by
    apply Equiv.ext
    intro i
    simp [LLFPB4_sourceEncode]
  rw [LLFPB4_slotAmp_eq_amp _ _ hc, LLFPB4_aux_P04_rankEquiv_encode, hlab]

/-- AUX (piece 22): the exponential of the key value of an encoded source choice. -/
theorem LLFPB4_aux_P04_keyExp_encode {n : ℕ} (L : ℝ) (K : Fin n → ℂ) (z : ℂ) (x : Fin n → ℝ)
    (s : LLFPB4_SourceChoice n) :
    LLFPB4_keyExp (-L/2) x K z (LLFPB4_key (LLFPB4_sourceEncode s).val) =
      Complex.exp (Complex.I * z * ∑ j : {i : Fin n // i ∈ s.1}, (x j.val : ℂ) +
          Complex.I * ∑ i ∈ Finset.univ.filter (fun i => i ∉ s.1),
            K (s.2.2.1 (LLFPB4_sourceRank s i)) * (x i : ℂ)) *
        ∏ j : {i : Fin n // i ∈ s.1}, Complex.exp (Complex.I *
          (K (s.2.2.1 (LLFPB4_sourceRank s j.val)) - z) *
          ((LLFPB4_nodeX (-L/2) x ((s.2.1.val j).val + (if s.2.2.2 j then 1 else 0)) : ℝ) : ℂ)) := by
  have hc := (LLFPB4_sourceEncode s).property
  unfold LLFPB4_keyExp
  rw [LLFPB4_endpoint_key_value _ hc, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [LLFPB4_aux_P04_encode_selected]
  rw [← Finset.sum_coe_sort s.1 (fun i => z * (x i : ℂ) + (K ((LLFPB4_sourceEncode s).val.label i) - z) *
    (LLFPB4_nodeX (-L/2) x (LLFPB4_dest (LLFPB4_sourceEncode s).val i) : ℂ))]
  simp only [LLFPB4_aux_P04_encode_dest, LLFPB4_aux_P04_encode_label]
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- AUX (piece 22): the integrand of the `A` selection term. -/
def LLFPB4_aux_P04_Fint {n : ℕ} (z : ℂ) (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (I : Finset (Fin n))
    (y : {i : Fin n // i ∈ I} → ℝ) : ℂ :=
  Complex.exp (Complex.I * z * ∑ i : {i : Fin n // i ∈ I}, ((x i.val - y i : ℝ) : ℂ)) *
    φ (LLFPB4_replaceSelected I x y)

/-- AUX (piece 22): the rank permutation of the configurations with selection `I` and gaps `g`. -/
def LLFPB4_aux_P04_R {n : ℕ} (I : Finset (Fin n)) (g : LLFPB4_AGapChoice I) : Equiv.Perm (Fin n) :=
  LLFPB4_sourceRank ⟨I, g, 1, fun _ => false⟩

theorem LLFPB4_aux_P04_term_eq {n : ℕ} (L : ℝ) (K : Fin n → ℂ) (z h : ℂ) (hz : z ∉ Set.range K)
    (x : Fin n → ℝ) (s : LLFPB4_SourceChoice n) :
    LLFPB4_weight h z K (LLFPB4_sourceEncode s).val *
      LLFPB4_keyExp (-L/2) x K z (LLFPB4_key (LLFPB4_sourceEncode s).val) =
    LLFPB4_denominator K z * (LLFPB4_amp h K s.2.2.1 *
      ∏ j : {i : Fin n // i ∈ s.1},
        (h / (z - K (s.2.2.1 (LLFPB4_sourceRank s j.val))) * (if s.2.2.2 j then (1:ℂ) else -1))) *
    (Complex.exp (Complex.I * z * ∑ j : {i : Fin n // i ∈ s.1}, (x j.val : ℂ) +
          Complex.I * ∑ i ∈ Finset.univ.filter (fun i => i ∉ s.1),
            K (s.2.2.1 (LLFPB4_sourceRank s i)) * (x i : ℂ)) *
        ∏ j : {i : Fin n // i ∈ s.1}, Complex.exp (Complex.I *
          (K (s.2.2.1 (LLFPB4_sourceRank s j.val)) - z) *
          ((LLFPB4_nodeX (-L/2) x ((s.2.1.val j).val + (if s.2.2.2 j then 1 else 0)) : ℝ) : ℂ))) := by
  rw [← LLFPB4_clear_endpoint_weight h z K _ hz, LLFPB4_aux_P04_slotAmp_encode,
    LLFPB4_aux_P04_keyExp_encode, LLFPB4_aux_P04_encode_selected, ← Finset.prod_coe_sort s.1]
  simp only [LLFPB4_aux_P04_encode_label, LLFPB4_aux_P04_encode_upper]

/-- AUX (piece 22): split a sum over `Fin n` into selected and unselected coordinates. -/
theorem LLFPB4_aux_P04_sum_split {n : ℕ} (I : Finset (Fin n)) (f : Fin n → ℂ) :
    ∑ i, f i = ∑ j : {i : Fin n // i ∈ I}, f j.val +
      ∑ i ∈ Finset.univ.filter (fun i => i ∉ I), f i := by
  rw [Finset.sum_coe_sort I f, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ I) f,
    Finset.filter_univ_mem]

theorem LLFPB4_aux_P04_pointwise {n : ℕ} (L : ℝ) (h : ℂ) (K : Fin n → ℂ) (z : ℂ) (x : Fin n → ℝ)
    (hx : StrictMono x) (hbox : ∀ i, -L/2 < x i ∧ x i < L/2)
    (I : Finset (Fin n)) (g : LLFPB4_AGapChoice I) (y : {i : Fin n // i ∈ I} → ℝ)
    (hy : ∀ j, LLFPB4_nodeX (-L/2) x (g.val j).val < y j ∧
      y j < LLFPB4_nodeX (-L/2) x ((g.val j).val + 1)) :
    LLFPB4_aux_P04_Fint z (LLFPB4_wave h K) x I y =
      ∑ σ : Equiv.Perm (Fin n), LLFPB4_amp h K σ *
        (Complex.exp (Complex.I * z * ∑ j : {i : Fin n // i ∈ I}, (x j.val : ℂ) +
            Complex.I * ∑ i ∈ Finset.univ.filter (fun i => i ∉ I),
              K (σ (LLFPB4_aux_P04_R I g i)) * (x i : ℂ)) *
          ∏ j : {i : Fin n // i ∈ I}, Complex.exp (Complex.I *
            (K (σ (LLFPB4_aux_P04_R I g j.val)) - z) * (y j : ℂ))) := by
  have hc := (LLFPB4_sourceEncode (⟨I, g, 1, fun _ => false⟩ : LLFPB4_SourceChoice n)).property
  let yt : Fin n → ℝ := fun i => if hi : i ∈ I then y ⟨i, hi⟩ else 0
  have hin : LLFPB4_inputX (LLFPB4_sourceEncode (⟨I, g, 1, fun _ => false⟩ : LLFPB4_SourceChoice n)).val x yt =
      LLFPB4_replaceSelected I x y := by
    funext i
    by_cases hi : i ∈ I
    · simp [LLFPB4_inputX, LLFPB4_replaceSelected, yt, hi, LLFPB4_sourceEncode]
    · simp [LLFPB4_inputX, LLFPB4_replaceSelected, yt, hi, LLFPB4_sourceEncode]
  have hy' : ∀ i ∈ (LLFPB4_sourceEncode (⟨I, g, 1, fun _ => false⟩ : LLFPB4_SourceChoice n)).val.selected,
      LLFPB4_nodeX (-L/2) x ((LLFPB4_sourceEncode (⟨I, g, 1, fun _ => false⟩ : LLFPB4_SourceChoice n)).val.gap i).val < yt i ∧
      yt i < LLFPB4_nodeX (-L/2) x
        (((LLFPB4_sourceEncode (⟨I, g, 1, fun _ => false⟩ : LLFPB4_SourceChoice n)).val.gap i).val + 1) := by
    intro i hi
    have hi' : i ∈ I := hi
    have := hy ⟨i, hi'⟩
    simpa [yt, hi', LLFPB4_sourceEncode, LLFPB4_sourceGap] using this
  have hα : ∀ i, -L/2 < x i := fun i => (hbox i).1
  have hwave := LLFPB4_wave_box_expansion h K _ hc (-L/2) x yt hx hα hy'
  have hR : LLFPB4_rankEquiv (LLFPB4_sourceEncode (⟨I, g, 1, fun _ => false⟩ : LLFPB4_SourceChoice n)).val hc =
      LLFPB4_aux_P04_R I g :=
    LLFPB4_aux_P04_rankEquiv_encode (⟨I, g, 1, fun _ => false⟩ : LLFPB4_SourceChoice n)
  rw [hin, hR] at hwave
  unfold LLFPB4_aux_P04_Fint
  rw [hwave, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsel : ∀ j : {i : Fin n // i ∈ I}, (LLFPB4_replaceSelected I x y j.val : ℝ) = y j := by
    intro j; simp [LLFPB4_replaceSelected, j.property]
  have hunsel : ∀ i ∈ Finset.univ.filter (fun i => i ∉ I),
      (LLFPB4_replaceSelected I x y i : ℝ) = x i := by
    intro i hi
    have : i ∉ I := (Finset.mem_filter.1 hi).2
    simp [LLFPB4_replaceSelected, this]
  have S1 : ∑ j : {i : Fin n // i ∈ I}, K (σ (LLFPB4_aux_P04_R I g j.val)) *
        ((LLFPB4_replaceSelected I x y j.val : ℝ) : ℂ) =
      ∑ j : {i : Fin n // i ∈ I}, K (σ (LLFPB4_aux_P04_R I g j.val)) * (y j : ℂ) :=
    Finset.sum_congr rfl fun j _ => by rw [hsel j]
  have S2 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ I), K (σ (LLFPB4_aux_P04_R I g i)) *
        ((LLFPB4_replaceSelected I x y i : ℝ) : ℂ) =
      ∑ i ∈ Finset.univ.filter (fun i => i ∉ I), K (σ (LLFPB4_aux_P04_R I g i)) * (x i : ℂ) :=
    Finset.sum_congr rfl fun i hi => by rw [hunsel i hi]
  rw [LLFPB4_aux_P04_sum_split I (fun i => K (σ ((LLFPB4_aux_P04_R I g) i)) *
    ((LLFPB4_replaceSelected I x y i : ℝ) : ℂ))]
  rw [S1, S2]
  rw [← Complex.exp_sum, mul_left_comm, ← Complex.exp_add]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  simp only [Finset.sum_sub_distrib, mul_sub, sub_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem LLFPB4_aux_P04_coordinate_eq {n : ℕ} (L : ℝ) (x : Fin n → ℝ) {v : ℕ} (hv : v ≤ n) :
    LLFPB4_coordinate L x v = LLFPB4_nodeX (-L/2) x v := by
  simp [LLFPB4_coordinate, show v ≠ n + 1 by omega]

theorem LLFPB4_aux_P04_gap_succ_le {n : ℕ} (I : Finset (Fin n)) (g : LLFPB4_AGapChoice I)
    (j : {i : Fin n // i ∈ I}) : (g.val j).val + 1 ≤ n := by
  have h1 := (g.property j).2
  have h2 := j.val.isLt
  omega

/-- AUX (piece 22): box integral of one selection with fixed gaps. -/
theorem LLFPB4_aux_P04_box {n : ℕ} (L ε : ℝ) (K : Fin n → ℂ) (z : ℂ) (hz : z ∉ Set.range K)
    (x : Fin n → ℝ) (hx : StrictMono x) (hbox : ∀ i, -L/2 < x i ∧ x i < L/2)
    (I : Finset (Fin n)) (g : LLFPB4_AGapChoice I) :
    LLFPB4_denominator K z * ((ε : ℂ) ^ I.card *
      ∫ y, LLFPB4_aux_P04_Fint z (LLFPB4_wave (Complex.I * (ε : ℂ)) K) x I y
        ∂(Measure.pi fun i : {i : Fin n // i ∈ I} => (volume : Measure ℝ).restrict
          (Set.Icc (LLFPB4_coordinate L x (g.val i).val)
            (LLFPB4_coordinate L x ((g.val i).val + 1))))) =
    ∑ σ : Equiv.Perm (Fin n), ∑ u : {i : Fin n // i ∈ I} → Bool,
      LLFPB4_weight (Complex.I * (ε : ℂ)) z K (LLFPB4_sourceEncode ⟨I, g, σ, u⟩).val *
        LLFPB4_keyExp (-L/2) x K z (LLFPB4_key (LLFPB4_sourceEncode ⟨I, g, σ, u⟩).val) := by
  have hα : ∀ i, -L/2 < x i := fun i => (hbox i).1
  set h : ℂ := Complex.I * (ε : ℂ) with hh
  -- the endpoints
  have hu : ∀ j : {i : Fin n // i ∈ I},
      LLFPB4_coordinate L x (g.val j).val = LLFPB4_nodeX (-L/2) x (g.val j).val := fun j =>
    LLFPB4_aux_P04_coordinate_eq L x (by have := LLFPB4_aux_P04_gap_succ_le I g j; omega)
  have hv : ∀ j : {i : Fin n // i ∈ I},
      LLFPB4_coordinate L x ((g.val j).val + 1) = LLFPB4_nodeX (-L/2) x ((g.val j).val + 1) := fun j =>
    LLFPB4_aux_P04_coordinate_eq L x (LLFPB4_aux_P04_gap_succ_le I g j)
  have huv : ∀ j : {i : Fin n // i ∈ I},
      LLFPB4_coordinate L x (g.val j).val ≤ LLFPB4_coordinate L x ((g.val j).val + 1) := by
    intro j
    rw [hu j, hv j]
    exact LLFPB4_aux_nodeX_mono n (-L/2) x hx hα (Nat.le_succ _) (LLFPB4_aux_P04_gap_succ_le I g j)
  -- Step A: replace the integrand on the (open) box
  set R := LLFPB4_aux_P04_R I g with hR
  set Cs : Equiv.Perm (Fin n) → ℂ := fun σ => LLFPB4_amp h K σ *
    Complex.exp (Complex.I * z * ∑ j : {i : Fin n // i ∈ I}, (x j.val : ℂ) +
            Complex.I * ∑ i ∈ Finset.univ.filter (fun i => i ∉ I),
              K (σ (R i)) * (x i : ℂ)) with hCs
  set P : Equiv.Perm (Fin n) → ({i : Fin n // i ∈ I} → ℝ) → ℂ := fun σ y =>
    ∏ j : {i : Fin n // i ∈ I}, Complex.exp (Complex.I * (K (σ (R j.val)) - z) * (y j : ℂ)) with hP
  have hA : ∫ y, LLFPB4_aux_P04_Fint z (LLFPB4_wave h K) x I y
        ∂(Measure.pi fun i : {i : Fin n // i ∈ I} => (volume : Measure ℝ).restrict
          (Set.Icc (LLFPB4_coordinate L x (g.val i).val)
            (LLFPB4_coordinate L x ((g.val i).val + 1)))) =
      ∫ y, (∑ σ : Equiv.Perm (Fin n), Cs σ * P σ y)
        ∂(Measure.pi fun i : {i : Fin n // i ∈ I} => (volume : Measure ℝ).restrict
          (Set.Icc (LLFPB4_coordinate L x (g.val i).val)
            (LLFPB4_coordinate L x ((g.val i).val + 1)))) := by
    refine LLFPB4_aux_P04_pi_integral_congr _ _ _ _ (fun y hy => ?_)
    rw [LLFPB4_aux_P04_pointwise L h K z x hx hbox I g y (fun j => by
      have := hy j
      rwa [hu j, hv j] at this)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Cs, P]
    ring
  rw [hA]
  have hcont : ∀ σ : Equiv.Perm (Fin n),
      Continuous (fun y : {i : Fin n // i ∈ I} → ℝ => Cs σ * P σ y) := by
    intro σ
    refine continuous_const.mul ?_
    refine continuous_finset_prod _ fun j _ => Complex.continuous_exp.comp (continuous_const.mul ?_)
    exact Complex.continuous_ofReal.comp (continuous_apply j)
  rw [integral_finset_sum _ (fun σ _ => LLFPB4_aux_integrable_pi _ _ _ (hcont σ))]
  simp only [integral_const_mul]
  have hcard : Fintype.card {i : Fin n // i ∈ I} = I.card := Fintype.card_coe I
  have hP : ∀ σ : Equiv.Perm (Fin n),
      (ε : ℂ) ^ I.card * ∫ y, P σ y ∂(Measure.pi fun i : {i : Fin n // i ∈ I} =>
          (volume : Measure ℝ).restrict (Set.Icc (LLFPB4_coordinate L x (g.val i).val)
            (LLFPB4_coordinate L x ((g.val i).val + 1)))) =
        ∏ j : {i : Fin n // i ∈ I}, (h / (z - K (σ (R j.val))) *
          (Complex.exp (Complex.I * (K (σ (R j.val)) - z) *
              ((LLFPB4_coordinate L x ((g.val j).val + 1) : ℝ) : ℂ)) -
           Complex.exp (Complex.I * (K (σ (R j.val)) - z) *
              ((LLFPB4_coordinate L x (g.val j).val : ℝ) : ℂ)))) := by
    intro σ
    have := LLFPB4_aux_P04_box_exp_product_gen (ι := {i : Fin n // i ∈ I}) ε z
      (fun j => K (σ (R j.val))) (fun j => LLFPB4_coordinate L x (g.val j).val)
      (fun j => LLFPB4_coordinate L x ((g.val j).val + 1)) huv
      (fun j hjz => hz ⟨σ (R j.val), hjz⟩)
    rw [hcard] at this
    exact this
  have hexp : ∀ σ : Equiv.Perm (Fin n),
      ∏ j : {i : Fin n // i ∈ I}, (h / (z - K (σ (R j.val))) *
        (Complex.exp (Complex.I * (K (σ (R j.val)) - z) *
            ((LLFPB4_coordinate L x ((g.val j).val + 1) : ℝ) : ℂ)) -
         Complex.exp (Complex.I * (K (σ (R j.val)) - z) *
            ((LLFPB4_coordinate L x (g.val j).val : ℝ) : ℂ)))) =
      ∑ u : {i : Fin n // i ∈ I} → Bool,
        (∏ j : {i : Fin n // i ∈ I}, (h / (z - K (σ (R j.val))) * (if u j then (1:ℂ) else -1))) *
        ∏ j : {i : Fin n // i ∈ I}, Complex.exp (Complex.I * (K (σ (R j.val)) - z) *
          ((LLFPB4_nodeX (-L/2) x ((g.val j).val + (if u j then 1 else 0)) : ℝ) : ℂ)) := by
    intro σ
    have := LLFPB4_aux_P04_endpoint_product_expansion
      (fun j : {i : Fin n // i ∈ I} => h / (z - K (σ (R j.val))) *
        Complex.exp (Complex.I * (K (σ (R j.val)) - z) *
          ((LLFPB4_coordinate L x (g.val j).val : ℝ) : ℂ)))
      (fun j => h / (z - K (σ (R j.val))) *
        Complex.exp (Complex.I * (K (σ (R j.val)) - z) *
          ((LLFPB4_coordinate L x ((g.val j).val + 1) : ℝ) : ℂ)))
    simp only [← mul_sub] at this
    rw [this]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hb : u j = true
    · simp [hb, hv j]
    · simp [hb, hu j]
  have hRe : ∀ (σ : Equiv.Perm (Fin n)) (u : {i : Fin n // i ∈ I} → Bool),
      LLFPB4_sourceRank (⟨I, g, σ, u⟩ : LLFPB4_SourceChoice n) = R := fun _ _ => rfl
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  calc LLFPB4_denominator K z * ((ε : ℂ) ^ I.card * (Cs σ * ∫ y, P σ y ∂(Measure.pi fun i :
          {i : Fin n // i ∈ I} => (volume : Measure ℝ).restrict
            (Set.Icc (LLFPB4_coordinate L x (g.val i).val)
              (LLFPB4_coordinate L x ((g.val i).val + 1))))))
      = LLFPB4_denominator K z * Cs σ * ((ε : ℂ) ^ I.card * ∫ y, P σ y ∂(Measure.pi fun i :
          {i : Fin n // i ∈ I} => (volume : Measure ℝ).restrict
            (Set.Icc (LLFPB4_coordinate L x (g.val i).val)
              (LLFPB4_coordinate L x ((g.val i).val + 1))))) := by ring
    _ = LLFPB4_denominator K z * Cs σ * ∑ u : {i : Fin n // i ∈ I} → Bool,
        (∏ j : {i : Fin n // i ∈ I}, (h / (z - K (σ (R j.val))) * (if u j then (1:ℂ) else -1))) *
        ∏ j : {i : Fin n // i ∈ I}, Complex.exp (Complex.I * (K (σ (R j.val)) - z) *
          ((LLFPB4_nodeX (-L/2) x ((g.val j).val + (if u j then 1 else 0)) : ℝ) : ℂ)) := by
        rw [hP σ, hexp σ]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [LLFPB4_aux_P04_term_eq L K z h hz x ⟨I, g, σ, u⟩]
        simp only [hRe]
        simp only [Cs]
        ring

theorem LLFPB4_aux_P04_replaceSelected_continuous {n : ℕ} (I : Finset (Fin n)) (x : Fin n → ℝ) :
    Continuous (fun y : {i : Fin n // i ∈ I} → ℝ => LLFPB4_replaceSelected I x y) := by
  refine continuous_pi fun i => ?_
  unfold LLFPB4_replaceSelected
  by_cases hi : i ∈ I
  · simp only [hi, dite_true]
    exact continuous_apply _
  · simp only [hi, dite_false]
    exact continuous_const


/- B4-0014-22: The literal A kernel is the finite endpoint sum -/
-- NOTE (reviewers 01-40, 41-80): size is realistically L (it assembles ~15 pieces plus the 111/112 bijections). The
-- unused hypotheses `hε`, `hK` are KEPT (optional reviewer suggestion to drop them NOT applied: it would strengthen
-- the statement and the reviewer only argued that it is "purely algebraic in ε", which is not proved here).
-- NEW (name proposed); all factors are from the literal finite A kernel.
theorem LLFPB4_A_kernel_endpoint_sum {n : ℕ} (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (K : Fin n → ℂ)
    (hK : Function.Injective K) (z : ℂ) (hz : z ∉ Set.range K)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (hbox : ∀ i, -L/2 < x i ∧ x i < L/2) :
    LLFPB4_denominator K z * Complex.exp (Complex.I*z*(L : ℂ)/2) *
      LLFPB4_AKernel L ε z (LLFPB4_wave (Complex.I*(ε : ℂ)) K) x =
      ∑ c : LLFPB4_ACfg n,
        LLFPB4_weight (Complex.I*(ε : ℂ)) z K c.val *
          LLFPB4_keyExp (-L/2) x K z (LLFPB4_key c.val)
  := by
  set h : ℂ := Complex.I * (ε : ℂ) with hh
  -- right-hand side as a sum over source choices
  have hRHS : ∑ c : LLFPB4_ACfg n, LLFPB4_weight h z K c.val *
        LLFPB4_keyExp (-L/2) x K z (LLFPB4_key c.val) =
      ∑ I : Finset (Fin n), ∑ g : LLFPB4_AGapChoice I, ∑ σ : Equiv.Perm (Fin n),
        ∑ u : {i : Fin n // i ∈ I} → Bool,
          LLFPB4_weight h z K (LLFPB4_sourceEncode ⟨I, g, σ, u⟩).val *
            LLFPB4_keyExp (-L/2) x K z (LLFPB4_key (LLFPB4_sourceEncode ⟨I, g, σ, u⟩).val) := by
    rw [← (LLFPB4_sourceEquiv n).symm.sum_comp (fun c : LLFPB4_ACfg n => LLFPB4_weight h z K c.val *
        LLFPB4_keyExp (-L/2) x K z (LLFPB4_key c.val))]
    show ∑ s : (Σ I : Finset (Fin n), LLFPB4_AGapChoice I × Equiv.Perm (Fin n) ×
      ({i : Fin n // i ∈ I} → Bool)), _ = _
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  rw [hRHS]
  unfold LLFPB4_AKernel
  rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hF : Continuous (fun y : {i : Fin n // i ∈ I} → ℝ =>
      LLFPB4_aux_P04_Fint z (LLFPB4_wave h K) x I y) := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finset_sum _ fun i _ => Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_apply i))))
    · exact (LLFPB4_wave_continuous_symmetric h K).1.comp
        (LLFPB4_aux_P04_replaceSelected_continuous I x)
  have hrefine := LLFPB4_product_refinement L hL x hx hbox I
    (fun y => LLFPB4_aux_P04_Fint z (LLFPB4_wave h K) x I y) hF
  have hAS : LLFPB4_ASelectionTerm L ε z (LLFPB4_wave h K) x I =
      (ε : ℂ) ^ I.card * Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
        ∫ y, LLFPB4_aux_P04_Fint z (LLFPB4_wave h K) x I y
          ∂(Measure.pi fun i : {i : Fin n // i ∈ I} => (volume : Measure ℝ).restrict
            (Set.Icc (LLFPB4_coordinate L x (LLFPB4_predNode I i.val)) (x i.val))) := rfl
  have hexp : Complex.exp (Complex.I * z * (L : ℂ) / 2) *
      Complex.exp (-Complex.I * z * (L : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  rw [hAS, hrefine]
  have e1 : ∀ S : ℂ, Complex.exp (Complex.I * z * (L : ℂ) / 2) *
      ((ε : ℂ) ^ I.card * Complex.exp (-Complex.I * z * (L : ℂ) / 2) * S) = (ε : ℂ) ^ I.card * S :=
    fun S => by linear_combination ((ε : ℂ) ^ I.card * S) * hexp
  rw [e1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact LLFPB4_aux_P04_box L ε K z hz x hx hbox I g



/- B4-0014-23: One-particle off-shell A formula -/
theorem LLFPB4_A_one_particle (L ε : ℝ) (hL : 0 < L)
    (k z : ℂ) (hzk : z ≠ k) (x : Fin 1 → ℝ)
    (hx : -L / 2 < x 0 ∧ x 0 < L / 2) :
    LLFPB4_AKernel L ε z
      (fun y : Fin 1 → ℝ => Complex.exp (Complex.I * k * (y 0 : ℂ))) x =
    Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
        (1 + Complex.I * (ε : ℂ) / (z - k)) *
        Complex.exp (Complex.I * k * (x 0 : ℂ)) +
      ((-Complex.I * (ε : ℂ)) / (z - k)) *
        Complex.exp (-Complex.I * k * (L : ℂ) / 2) *
        Complex.exp (Complex.I * z * (x 0 : ℂ))
  := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  unfold LLFPB4_AKernel
  rw [huniv, Finset.sum_pair (by decide), LLFPB4_A_selection_zero]
  unfold LLFPB4_ASelectionTerm
  have : Unique {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))} :=
    ⟨⟨⟨0, by simp⟩⟩, fun j => Subtype.ext (Subsingleton.elim _ _)⟩
  have hu : LLFPB4_coordinate L x (LLFPB4_predNode ({0} : Finset (Fin 1)) 0) = -L / 2 := by
    simp [LLFPB4_coordinate, LLFPB4_nodeX, LLFPB4_predNode]
  have hint := LLFPB4_aux_P04_unique_integral (ι := {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))}) ε (x 0)
    (-L / 2) (x 0) k z hx.1.le hzk.symm
    (fun y => Complex.exp (Complex.I * z * ∑ i : {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))},
        ((x i.val - y i : ℝ) : ℂ)) *
      Complex.exp (Complex.I * k * ((LLFPB4_replaceSelected ({0} : Finset (Fin 1)) x y 0 : ℝ) : ℂ)))
    (by
      intro y
      have hr : LLFPB4_replaceSelected ({0} : Finset (Fin 1)) x y 0 = y default := by
        unfold LLFPB4_replaceSelected
        rw [dif_pos (by simp)]
        exact congrArg y (Subsingleton.elim _ _)
      have h0 : (default : {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))}).val = 0 := Subsingleton.elim _ _
      simp only [Finset.univ_unique, Finset.sum_singleton, hr, h0])
  beta_reduce
  have e1 : Complex.exp (Complex.I * (k - z) * (x 0 : ℂ)) =
      Complex.exp (Complex.I * k * (x 0 : ℂ)) / Complex.exp (Complex.I * z * (x 0 : ℂ)) := by
    rw [← Complex.exp_sub]; congr 1; ring
  have e2 : Complex.exp (Complex.I * (k - z) * ((-L / 2 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * k * (L : ℂ) / 2) / Complex.exp (-Complex.I * z * (L : ℂ) / 2) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  have hfin : Complex.exp (-Complex.I * z * (L : ℂ) / 2) * Complex.exp (Complex.I * k * ↑(x 0)) +
      (ε : ℂ) ^ ({0} : Finset (Fin 1)).card * Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
        ∫ y : {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))} → ℝ,
          Complex.exp (Complex.I * z * ∑ i : {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))},
            ((x i.val - y i : ℝ) : ℂ)) *
          Complex.exp (Complex.I * k * ((LLFPB4_replaceSelected ({0} : Finset (Fin 1)) x y 0 : ℝ) : ℂ))
          ∂(Measure.pi fun _ : {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))} =>
            (volume : Measure ℝ).restrict (Set.Icc (-L / 2) (x 0))) =
      Complex.exp (-Complex.I * z * (L : ℂ) / 2) * (1 + Complex.I * (ε : ℂ) / (z - k)) *
        Complex.exp (Complex.I * k * (x 0 : ℂ)) +
      ((-Complex.I * (ε : ℂ)) / (z - k)) * Complex.exp (-Complex.I * k * (L : ℂ) / 2) *
        Complex.exp (Complex.I * z * (x 0 : ℂ)) := by
    rw [Finset.card_singleton, pow_one]
    have hz1 : z - k ≠ 0 := sub_ne_zero.2 hzk
    rw [e1, e2] at hint
    have h3 := Complex.exp_ne_zero (Complex.I * z * (x 0 : ℂ))
    have h4 := Complex.exp_ne_zero (-Complex.I * z * (L : ℂ) / 2)
    have key : Complex.exp (-Complex.I * z * (L : ℂ) / 2) * Complex.exp (Complex.I * k * ↑(x 0)) +
        Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
          (Complex.exp (Complex.I * z * ↑(x 0)) *
            (Complex.I * ↑ε / (z - k) *
              (Complex.exp (Complex.I * k * ↑(x 0)) / Complex.exp (Complex.I * z * ↑(x 0)) -
                Complex.exp (-Complex.I * k * ↑L / 2) / Complex.exp (-Complex.I * z * ↑L / 2)))) =
        Complex.exp (-Complex.I * z * (L : ℂ) / 2) * (1 + Complex.I * (ε : ℂ) / (z - k)) *
          Complex.exp (Complex.I * k * (x 0 : ℂ)) +
        ((-Complex.I * (ε : ℂ)) / (z - k)) * Complex.exp (-Complex.I * k * (L : ℂ) / 2) *
          Complex.exp (Complex.I * z * (x 0 : ℂ)) := by
      field_simp
      ring
    linear_combination Complex.exp (-Complex.I * z * (L : ℂ) / 2) * hint + key
  convert hfin using 3
  congr 1
  congr 1
  funext i
  have h0 : i.val = 0 := Subsingleton.elim _ _
  rw [h0, hu]



/- B4-0014-24: One-particle off-shell D formula -/
theorem LLFPB4_D_one_particle (L ε : ℝ) (hL : 0 < L)
    (k z : ℂ) (hzk : z ≠ k) (x : Fin 1 → ℝ)
    (hx : -L / 2 < x 0 ∧ x 0 < L / 2) :
    LLFPB4_DKernel L ε z
      (fun y : Fin 1 → ℝ => Complex.exp (Complex.I * k * (y 0 : ℂ))) x =
    Complex.exp (Complex.I * z * (L : ℂ) / 2) *
        (1 - Complex.I * (ε : ℂ) / (z - k)) *
        Complex.exp (Complex.I * k * (x 0 : ℂ)) +
      (Complex.I * (ε : ℂ) / (z - k)) *
        Complex.exp (Complex.I * k * (L : ℂ) / 2) *
        Complex.exp (Complex.I * z * (x 0 : ℂ))
  := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  unfold LLFPB4_DKernel
  rw [huniv, Finset.sum_pair (by decide), LLFPB4_D_selection_zero]
  unfold LLFPB4_DSelectionTerm
  have : Unique {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))} :=
    ⟨⟨⟨0, by simp⟩⟩, fun j => Subtype.ext (Subsingleton.elim _ _)⟩
  have hu : LLFPB4_coordinate L x (LLFPB4_nextNode ({0} : Finset (Fin 1)) 0) = L / 2 := by
    simp [LLFPB4_coordinate, LLFPB4_nextNode]
  have hint := LLFPB4_aux_P04_unique_integral (ι := {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))}) ε (x 0)
    (x 0) (L / 2) k z hx.2.le hzk.symm
    (fun y => Complex.exp (Complex.I * z * ∑ i : {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))},
        ((x i.val - y i : ℝ) : ℂ)) *
      Complex.exp (Complex.I * k * ((LLFPB4_replaceSelected ({0} : Finset (Fin 1)) x y 0 : ℝ) : ℂ)))
    (by
      intro y
      have hr : LLFPB4_replaceSelected ({0} : Finset (Fin 1)) x y 0 = y default := by
        unfold LLFPB4_replaceSelected
        rw [dif_pos (by simp)]
        exact congrArg y (Subsingleton.elim _ _)
      have h0 : (default : {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))}).val = 0 := Subsingleton.elim _ _
      simp only [Finset.univ_unique, Finset.sum_singleton, hr, h0])
  beta_reduce
  have e1 : Complex.exp (Complex.I * (k - z) * (x 0 : ℂ)) =
      Complex.exp (Complex.I * k * (x 0 : ℂ)) / Complex.exp (Complex.I * z * (x 0 : ℂ)) := by
    rw [← Complex.exp_sub]; congr 1; ring
  have e2 : Complex.exp (Complex.I * (k - z) * ((L / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * k * (L : ℂ) / 2) / Complex.exp (Complex.I * z * (L : ℂ) / 2) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  have hfin : Complex.exp (Complex.I * z * (L : ℂ) / 2) * Complex.exp (Complex.I * k * ↑(x 0)) +
      (ε : ℂ) ^ ({0} : Finset (Fin 1)).card * Complex.exp (Complex.I * z * (L : ℂ) / 2) *
        ∫ y : {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))} → ℝ,
          Complex.exp (Complex.I * z * ∑ i : {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))},
            ((x i.val - y i : ℝ) : ℂ)) *
          Complex.exp (Complex.I * k * ((LLFPB4_replaceSelected ({0} : Finset (Fin 1)) x y 0 : ℝ) : ℂ))
          ∂(Measure.pi fun _ : {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))} =>
            (volume : Measure ℝ).restrict (Set.Icc (x 0) (L / 2))) =
      Complex.exp (Complex.I * z * (L : ℂ) / 2) * (1 - Complex.I * (ε : ℂ) / (z - k)) *
        Complex.exp (Complex.I * k * (x 0 : ℂ)) +
      (Complex.I * (ε : ℂ) / (z - k)) * Complex.exp (Complex.I * k * (L : ℂ) / 2) *
        Complex.exp (Complex.I * z * (x 0 : ℂ)) := by
    rw [Finset.card_singleton, pow_one]
    rw [e1, e2] at hint
    have h3 := Complex.exp_ne_zero (Complex.I * z * (x 0 : ℂ))
    have h4 := Complex.exp_ne_zero (Complex.I * z * (L : ℂ) / 2)
    have key : Complex.exp (Complex.I * z * (L : ℂ) / 2) * Complex.exp (Complex.I * k * ↑(x 0)) +
        Complex.exp (Complex.I * z * (L : ℂ) / 2) *
          (Complex.exp (Complex.I * z * ↑(x 0)) *
            (Complex.I * ↑ε / (z - k) *
              (Complex.exp (Complex.I * k * ↑L / 2) / Complex.exp (Complex.I * z * ↑L / 2) -
                Complex.exp (Complex.I * k * ↑(x 0)) / Complex.exp (Complex.I * z * ↑(x 0))))) =
        Complex.exp (Complex.I * z * (L : ℂ) / 2) * (1 - Complex.I * (ε : ℂ) / (z - k)) *
          Complex.exp (Complex.I * k * (x 0 : ℂ)) +
        (Complex.I * (ε : ℂ) / (z - k)) * Complex.exp (Complex.I * k * (L : ℂ) / 2) *
          Complex.exp (Complex.I * z * (x 0 : ℂ)) := by
      have hz1 : z - k ≠ 0 := sub_ne_zero.2 hzk
      field_simp
      ring
    linear_combination Complex.exp (Complex.I * z * (L : ℂ) / 2) * hint + key
  convert hfin using 3
  congr 1
  congr 1
  funext i
  have h0 : i.val = 0 := Subsingleton.elim _ _
  rw [h0, hu]



/-- AUX (piece 25): explicit two-particle chamber sum. -/
theorem LLFPB4_aux_P04_chi_two (h a b : ℂ) (w : Fin 2 → ℝ) :
    LLFPB4_chi h ![a, b] w =
      (b - a - h) * Complex.exp (Complex.I * (a * (w 0 : ℂ) + b * (w 1 : ℂ))) +
      (b - a + h) * Complex.exp (Complex.I * (b * (w 0 : ℂ) + a * (w 1 : ℂ))) := by
  unfold LLFPB4_chi
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp [LLFPB4_amp, Finset.prod_filter, Fin.prod_univ_two, Fin.sum_univ_two]
  ring

/-- AUX (piece 25): on a monotone tuple the wave is the chamber sum. -/
theorem LLFPB4_aux_P04_wave_monotone {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (w : Fin n → ℝ)
    (hw : Monotone w) : LLFPB4_wave h K w = LLFPB4_chi h K w := by
  have hs : Tuple.sort w = Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.2 hw
  unfold LLFPB4_wave LLFPB4_sort
  rw [hs]
  rfl

/-- AUX (piece 25): the wave is symmetric under exchanging the two coordinates. -/
theorem LLFPB4_aux_P04_wave_swap (h : ℂ) (K : Fin 2 → ℂ) (p q : ℝ) :
    LLFPB4_wave h K ![p, q] = LLFPB4_wave h K ![q, p] := by
  have := (LLFPB4_wave_continuous_symmetric h K).2 (Equiv.swap 0 1) ![q, p]
  rw [← this]
  congr 1
  funext i
  fin_cases i <;> simp

/-- AUX (piece 25): integral over a one-point product of closed intervals. -/
theorem LLFPB4_aux_P04_unique_pi_integral {ι : Type*} [Unique ι] (u v : ℝ) (huv : u ≤ v)
    (f : ℝ → ℂ) :
    ∫ y : ι → ℝ, f (y default)
      ∂(Measure.pi fun _ : ι => (volume : Measure ℝ).restrict (Set.Icc u v)) =
      ∫ t in u..v, f t := by
  have := (measurePreserving_funUnique ((volume : Measure ℝ).restrict (Set.Icc u v)) ι).integral_comp'
    (g := f)
  rw [intervalIntegral.integral_of_le huv, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact this

/-- AUX (piece 25): a one-point selection term is a one-dimensional integral. -/
theorem LLFPB4_aux_P04_ASel_single {n : ℕ} (L ε : ℝ) (z : ℂ) (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ)
    (i0 : Fin n) (hle : LLFPB4_coordinate L x (LLFPB4_predNode {i0} i0) ≤ x i0) :
    LLFPB4_ASelectionTerm L ε z φ x {i0} =
      (ε : ℂ) * Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
        ∫ t in (LLFPB4_coordinate L x (LLFPB4_predNode {i0} i0))..(x i0),
          Complex.exp (Complex.I * z * ((x i0 - t : ℝ) : ℂ)) * φ (Function.update x i0 t) := by
  have hv : ∀ j : {i : Fin n // i ∈ ({i0} : Finset (Fin n))}, j.val = i0 := fun j =>
    Finset.mem_singleton.1 j.property
  have : Unique {i : Fin n // i ∈ ({i0} : Finset (Fin n))} :=
    ⟨⟨⟨i0, Finset.mem_singleton_self i0⟩⟩, fun j => Subtype.ext (hv j)⟩
  unfold LLFPB4_ASelectionTerm
  rw [Finset.card_singleton, pow_one]
  have hint : (∫ y : {i : Fin n // i ∈ ({i0} : Finset (Fin n))} → ℝ,
      Complex.exp (Complex.I * z * ∑ i : {i : Fin n // i ∈ ({i0} : Finset (Fin n))},
        ((x i.val - y i : ℝ) : ℂ)) * φ (LLFPB4_replaceSelected {i0} x y)
      ∂(Measure.pi fun _ : {i : Fin n // i ∈ ({i0} : Finset (Fin n))} =>
        (volume : Measure ℝ).restrict (Set.Icc (LLFPB4_coordinate L x (LLFPB4_predNode {i0} i0)) (x i0)))) =
      ∫ t in (LLFPB4_coordinate L x (LLFPB4_predNode {i0} i0))..(x i0),
          Complex.exp (Complex.I * z * ((x i0 - t : ℝ) : ℂ)) * φ (Function.update x i0 t) := by
    have hu := LLFPB4_aux_P04_unique_pi_integral (ι := {i : Fin n // i ∈ ({i0} : Finset (Fin n))}) _ _ hle
      (fun t => Complex.exp (Complex.I * z * ((x i0 - t : ℝ) : ℂ)) * φ (Function.update x i0 t))
    refine Eq.trans ?_ hu
    convert rfl using 2
    · congr 1
      exact Subsingleton.elim _ _
    funext y
    have hr : LLFPB4_replaceSelected {i0} x y = Function.update x i0 (y default) := by
      funext i
      by_cases hi : i = i0
      · subst hi
        simp [LLFPB4_replaceSelected]
        exact congrArg y (Subsingleton.elim _ _)
      · simp [LLFPB4_replaceSelected, hi]
    rw [hr]
    simp only [Finset.univ_unique, Finset.sum_singleton, hv default]
  rw [← hint]
  congr 3
  funext i
  rw [hv i]

/-- AUX (piece 25): product form of the explicit two-particle chamber sum. -/
theorem LLFPB4_aux_P04_chi_two' (h a b : ℂ) (w : Fin 2 → ℝ) :
    LLFPB4_chi h ![a, b] w =
      (b - a - h) * (Complex.exp (Complex.I * a * (w 0 : ℂ)) * Complex.exp (Complex.I * b * (w 1 : ℂ))) +
      (b - a + h) * (Complex.exp (Complex.I * b * (w 0 : ℂ)) * Complex.exp (Complex.I * a * (w 1 : ℂ))) := by
  rw [LLFPB4_aux_P04_chi_two, ← Complex.exp_add, ← Complex.exp_add]
  congr 3 <;> ring_nf

theorem LLFPB4_aux_P04_mono2 {p q : ℝ} (h : p ≤ q) : Monotone ![p, q] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [h] at hij ⊢

theorem LLFPB4_aux_P04_update_two_zero (x : Fin 2 → ℝ) (t : ℝ) :
    Function.update x 0 t = ![t, x 1] := by
  funext i
  fin_cases i <;> simp [Function.update]

theorem LLFPB4_aux_P04_update_two_one (x : Fin 2 → ℝ) (t : ℝ) :
    Function.update x 1 t = ![x 0, t] := by
  funext i
  fin_cases i <;> simp [Function.update]

/-- AUX (piece 25): `ε ∫_u^v (c₁ e^{i(a-z)t} + c₂ e^{i(b-z)t}) dt` in closed form. -/
theorem LLFPB4_aux_P04_int_exp2 (ε u v : ℝ) (a b z c1 c2 : ℂ) (ha : a ≠ z) (hb : b ≠ z) :
    (ε : ℂ) * ∫ t in u..v, (c1 * Complex.exp (Complex.I * (a - z) * (t : ℂ)) +
        c2 * Complex.exp (Complex.I * (b - z) * (t : ℂ))) =
      c1 * ((Complex.I * (ε : ℂ)) / (z - a) *
        (Complex.exp (Complex.I * (a - z) * (v : ℂ)) - Complex.exp (Complex.I * (a - z) * (u : ℂ)))) +
      c2 * ((Complex.I * (ε : ℂ)) / (z - b) *
        (Complex.exp (Complex.I * (b - z) * (v : ℂ)) - Complex.exp (Complex.I * (b - z) * (u : ℂ)))) := by
  have i1 : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (a - z) * (t : ℂ))) volume u v :=
    (by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * (a - z) * (t : ℂ))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (b - z) * (t : ℂ))) volume u v :=
    (by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * (b - z) * (t : ℂ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i1.const_mul c1) (i2.const_mul c2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have e1 := LLFPB4_interval_endpoint ε u v a z ha
  have e2 := LLFPB4_interval_endpoint ε u v b z hb
  linear_combination c1 * e1 + c2 * e2

/-- AUX (piece 25): closed form of `ε ∫_u^v e^{i(c-z)t} dt`. -/
def LLFPB4_aux_P04_J (ε : ℝ) (c z : ℂ) (u v : ℝ) : ℂ :=
  (Complex.I * (ε : ℂ)) / (z - c) *
    (Complex.exp (Complex.I * (c - z) * (v : ℂ)) - Complex.exp (Complex.I * (c - z) * (u : ℂ)))

theorem LLFPB4_aux_P04_coordinate_zero {n : ℕ} (L : ℝ) (x : Fin n → ℝ) :
    LLFPB4_coordinate L x 0 = -L / 2 := by
  simp [LLFPB4_coordinate, LLFPB4_nodeX]

theorem LLFPB4_aux_P04_S0 (L ε : ℝ) (a b z : ℂ) (ha : a ≠ z) (hb : b ≠ z) (x : Fin 2 → ℝ)
    (hx : StrictMono x) (hbox : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    LLFPB4_ASelectionTerm L ε z (LLFPB4_wave (Complex.I * (ε : ℂ)) ![a, b]) x {0} =
      Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
        (((b - a - Complex.I * (ε : ℂ)) * Complex.exp (Complex.I * z * (x 0 : ℂ)) *
            Complex.exp (Complex.I * b * (x 1 : ℂ))) * LLFPB4_aux_P04_J ε a z (-L / 2) (x 0) +
         ((b - a + Complex.I * (ε : ℂ)) * Complex.exp (Complex.I * z * (x 0 : ℂ)) *
            Complex.exp (Complex.I * a * (x 1 : ℂ))) * LLFPB4_aux_P04_J ε b z (-L / 2) (x 0)) := by
  set h : ℂ := Complex.I * (ε : ℂ) with hh
  have hp : LLFPB4_predNode ({0} : Finset (Fin 2)) 0 = 0 := by decide
  have hle : LLFPB4_coordinate L x (LLFPB4_predNode ({0} : Finset (Fin 2)) 0) ≤ x 0 := by
    rw [hp, LLFPB4_aux_P04_coordinate_zero]; exact (hbox 0).1.le
  have h01 : x 0 < x 1 := hx (by decide)
  rw [LLFPB4_aux_P04_ASel_single L ε z _ x 0 hle, hp, LLFPB4_aux_P04_coordinate_zero]
  have hint : ∫ t in (-L / 2)..(x 0), Complex.exp (Complex.I * z * ((x 0 - t : ℝ) : ℂ)) *
        LLFPB4_wave h ![a, b] (Function.update x 0 t) =
      ∫ t in (-L / 2)..(x 0),
        (((b - a - h) * Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * b * (x 1 : ℂ))) *
            Complex.exp (Complex.I * (a - z) * (t : ℂ)) +
          ((b - a + h) * Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * a * (x 1 : ℂ))) *
            Complex.exp (Complex.I * (b - z) * (t : ℂ))) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (hbox 0).1.le] at ht
    have hup := LLFPB4_aux_P04_update_two_zero x t
    rw [hup, LLFPB4_aux_P04_wave_monotone _ _ _ (LLFPB4_aux_P04_mono2 (ht.2.trans h01.le)),
      LLFPB4_aux_P04_chi_two']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : Complex.exp (Complex.I * z * ((x 0 - t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * a * (t : ℂ)) * Complex.exp (Complex.I * b * (x 1 : ℂ))) =
        Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * b * (x 1 : ℂ)) *
          Complex.exp (Complex.I * (a - z) * (t : ℂ)) := by
      simp only [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (Complex.I * z * ((x 0 - t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * b * (t : ℂ)) * Complex.exp (Complex.I * a * (x 1 : ℂ))) =
        Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * a * (x 1 : ℂ)) *
          Complex.exp (Complex.I * (b - z) * (t : ℂ)) := by
      simp only [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = (b - a - h) * (Complex.exp (Complex.I * z * ((x 0 - t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * a * (t : ℂ)) * Complex.exp (Complex.I * b * (x 1 : ℂ)))) +
        (b - a + h) * (Complex.exp (Complex.I * z * ((x 0 - t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * b * (t : ℂ)) * Complex.exp (Complex.I * a * (x 1 : ℂ)))) := by ring
      _ = _ := by rw [e1, e2]; ring
  rw [hint]
  have key := LLFPB4_aux_P04_int_exp2 ε (-L / 2) (x 0) a b z
    ((b - a - h) * Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * b * (x 1 : ℂ)))
    ((b - a + h) * Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * a * (x 1 : ℂ)))
    ha hb
  simp only [LLFPB4_aux_P04_J]
  linear_combination Complex.exp (-Complex.I * z * (L : ℂ) / 2) * key

theorem LLFPB4_aux_P04_S1 (L ε : ℝ) (a b z : ℂ) (ha : a ≠ z) (hb : b ≠ z) (x : Fin 2 → ℝ)
    (hx : StrictMono x) (hbox : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    LLFPB4_ASelectionTerm L ε z (LLFPB4_wave (Complex.I * (ε : ℂ)) ![a, b]) x {1} =
      Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
        (((b - a - Complex.I * (ε : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ)) *
            Complex.exp (Complex.I * b * (x 0 : ℂ))) * LLFPB4_aux_P04_J ε a z (-L / 2) (x 0) +
         ((b - a + Complex.I * (ε : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ)) *
            Complex.exp (Complex.I * a * (x 0 : ℂ))) * LLFPB4_aux_P04_J ε b z (-L / 2) (x 0) +
         ((b - a + Complex.I * (ε : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ)) *
            Complex.exp (Complex.I * b * (x 0 : ℂ))) * LLFPB4_aux_P04_J ε a z (x 0) (x 1) +
         ((b - a - Complex.I * (ε : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ)) *
            Complex.exp (Complex.I * a * (x 0 : ℂ))) * LLFPB4_aux_P04_J ε b z (x 0) (x 1)) := by
  set h : ℂ := Complex.I * (ε : ℂ) with hh
  have hp : LLFPB4_predNode ({1} : Finset (Fin 2)) 1 = 0 := by decide
  have h01 : x 0 < x 1 := hx (by decide)
  have hle : LLFPB4_coordinate L x (LLFPB4_predNode ({1} : Finset (Fin 2)) 1) ≤ x 1 := by
    rw [hp, LLFPB4_aux_P04_coordinate_zero]; exact (hbox 1).1.le
  rw [LLFPB4_aux_P04_ASel_single L ε z _ x 1 hle, hp, LLFPB4_aux_P04_coordinate_zero]
  have hfc : Continuous (fun t : ℝ => Complex.exp (Complex.I * z * ((x 1 - t : ℝ) : ℂ)) *
      LLFPB4_wave h ![a, b] (Function.update x 1 t)) := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))
    · exact (LLFPB4_wave_continuous_symmetric h ![a, b]).1.comp
        (continuous_const.update 1 continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x 0)
    (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)]
  have hint1 : ∫ t in (-L / 2)..(x 0), Complex.exp (Complex.I * z * ((x 1 - t : ℝ) : ℂ)) *
        LLFPB4_wave h ![a, b] (Function.update x 1 t) =
      ∫ t in (-L / 2)..(x 0),
        (((b - a - h) * Complex.exp (Complex.I * z * (x 1 : ℂ)) * Complex.exp (Complex.I * b * (x 0 : ℂ))) *
            Complex.exp (Complex.I * (a - z) * (t : ℂ)) +
          ((b - a + h) * Complex.exp (Complex.I * z * (x 1 : ℂ)) * Complex.exp (Complex.I * a * (x 0 : ℂ))) *
            Complex.exp (Complex.I * (b - z) * (t : ℂ))) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (hbox 0).1.le] at ht
    rw [LLFPB4_aux_P04_update_two_one x t, LLFPB4_aux_P04_wave_swap,
      LLFPB4_aux_P04_wave_monotone _ _ _ (LLFPB4_aux_P04_mono2 ht.2), LLFPB4_aux_P04_chi_two']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : Complex.exp (Complex.I * z * ((x 1 - t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * a * (t : ℂ)) * Complex.exp (Complex.I * b * (x 0 : ℂ))) =
        Complex.exp (Complex.I * z * (x 1 : ℂ)) * Complex.exp (Complex.I * b * (x 0 : ℂ)) *
          Complex.exp (Complex.I * (a - z) * (t : ℂ)) := by
      simp only [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (Complex.I * z * ((x 1 - t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * b * (t : ℂ)) * Complex.exp (Complex.I * a * (x 0 : ℂ))) =
        Complex.exp (Complex.I * z * (x 1 : ℂ)) * Complex.exp (Complex.I * a * (x 0 : ℂ)) *
          Complex.exp (Complex.I * (b - z) * (t : ℂ)) := by
      simp only [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = (b - a - h) * (Complex.exp (Complex.I * z * ((x 1 - t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * a * (t : ℂ)) * Complex.exp (Complex.I * b * (x 0 : ℂ)))) +
        (b - a + h) * (Complex.exp (Complex.I * z * ((x 1 - t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * b * (t : ℂ)) * Complex.exp (Complex.I * a * (x 0 : ℂ)))) := by ring
      _ = _ := by rw [e1, e2]; ring
  have hint2 : ∫ t in (x 0)..(x 1), Complex.exp (Complex.I * z * ((x 1 - t : ℝ) : ℂ)) *
        LLFPB4_wave h ![a, b] (Function.update x 1 t) =
      ∫ t in (x 0)..(x 1),
        (((b - a + h) * Complex.exp (Complex.I * z * (x 1 : ℂ)) * Complex.exp (Complex.I * b * (x 0 : ℂ))) *
            Complex.exp (Complex.I * (a - z) * (t : ℂ)) +
          ((b - a - h) * Complex.exp (Complex.I * z * (x 1 : ℂ)) * Complex.exp (Complex.I * a * (x 0 : ℂ))) *
            Complex.exp (Complex.I * (b - z) * (t : ℂ))) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le h01.le] at ht
    rw [LLFPB4_aux_P04_update_two_one x t,
      LLFPB4_aux_P04_wave_monotone _ _ _ (LLFPB4_aux_P04_mono2 ht.1), LLFPB4_aux_P04_chi_two']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : Complex.exp (Complex.I * z * ((x 1 - t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * b * (x 0 : ℂ)) * Complex.exp (Complex.I * a * (t : ℂ))) =
        Complex.exp (Complex.I * z * (x 1 : ℂ)) * Complex.exp (Complex.I * b * (x 0 : ℂ)) *
          Complex.exp (Complex.I * (a - z) * (t : ℂ)) := by
      simp only [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (Complex.I * z * ((x 1 - t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * a * (x 0 : ℂ)) * Complex.exp (Complex.I * b * (t : ℂ))) =
        Complex.exp (Complex.I * z * (x 1 : ℂ)) * Complex.exp (Complex.I * a * (x 0 : ℂ)) *
          Complex.exp (Complex.I * (b - z) * (t : ℂ)) := by
      simp only [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = (b - a - h) * (Complex.exp (Complex.I * z * ((x 1 - t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * a * (x 0 : ℂ)) * Complex.exp (Complex.I * b * (t : ℂ)))) +
        (b - a + h) * (Complex.exp (Complex.I * z * ((x 1 - t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * b * (x 0 : ℂ)) * Complex.exp (Complex.I * a * (t : ℂ)))) := by ring
      _ = _ := by rw [e1, e2]; ring
  rw [hint1, hint2]
  have key1 := LLFPB4_aux_P04_int_exp2 ε (-L / 2) (x 0) a b z
    ((b - a - h) * Complex.exp (Complex.I * z * (x 1 : ℂ)) * Complex.exp (Complex.I * b * (x 0 : ℂ)))
    ((b - a + h) * Complex.exp (Complex.I * z * (x 1 : ℂ)) * Complex.exp (Complex.I * a * (x 0 : ℂ)))
    ha hb
  have key2 := LLFPB4_aux_P04_int_exp2 ε (x 0) (x 1) a b z
    ((b - a + h) * Complex.exp (Complex.I * z * (x 1 : ℂ)) * Complex.exp (Complex.I * b * (x 0 : ℂ)))
    ((b - a - h) * Complex.exp (Complex.I * z * (x 1 : ℂ)) * Complex.exp (Complex.I * a * (x 0 : ℂ)))
    ha hb
  simp only [LLFPB4_aux_P04_J]
  linear_combination Complex.exp (-Complex.I * z * (L : ℂ) / 2) * (key1 + key2)

/-- AUX (piece 25): index type of the two-point selection. -/
abbrev LLFPB4_aux_P04_Idx2 := {i : Fin 2 // i ∈ ({0, 1} : Finset (Fin 2))}

theorem LLFPB4_aux_P04_S01 (L ε : ℝ) (a b z : ℂ) (ha : a ≠ z) (hb : b ≠ z) (x : Fin 2 → ℝ)
    (hx : StrictMono x) (hbox : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    LLFPB4_ASelectionTerm L ε z (LLFPB4_wave (Complex.I * (ε : ℂ)) ![a, b]) x {0, 1} =
      Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
        (Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ))) *
        ((b - a - Complex.I * (ε : ℂ)) * (LLFPB4_aux_P04_J ε a z (-L / 2) (x 0) * LLFPB4_aux_P04_J ε b z (x 0) (x 1)) +
         (b - a + Complex.I * (ε : ℂ)) * (LLFPB4_aux_P04_J ε b z (-L / 2) (x 0) * LLFPB4_aux_P04_J ε a z (x 0) (x 1))) := by
  set h : ℂ := Complex.I * (ε : ℂ) with hh
  have h01 : x 0 < x 1 := hx (by decide)
  have hp0 : LLFPB4_predNode ({0, 1} : Finset (Fin 2)) 0 = 0 := by decide
  have hp1 : LLFPB4_predNode ({0, 1} : Finset (Fin 2)) 1 = 1 := by decide
  have hc1 : LLFPB4_coordinate L x 1 = x 0 := by simp [LLFPB4_coordinate, LLFPB4_nodeX]
  have huniv : (Finset.univ : Finset LLFPB4_aux_P04_Idx2) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have hne : (⟨0, by decide⟩ : LLFPB4_aux_P04_Idx2) ≠ ⟨1, by decide⟩ := by decide
  have hall : ∀ j : LLFPB4_aux_P04_Idx2, j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ := by
    intro j
    have := Finset.mem_univ j
    rw [huniv] at this
    simpa using this
  unfold LLFPB4_ASelectionTerm
  rw [Finset.card_pair (by decide)]
  have hmain : (ε : ℂ) ^ 2 * Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
      ∫ y : LLFPB4_aux_P04_Idx2 → ℝ,
        LLFPB4_aux_P04_Fint z (LLFPB4_wave h ![a, b]) x {0, 1} y
        ∂(Measure.pi fun i : LLFPB4_aux_P04_Idx2 =>
          (volume : Measure ℝ).restrict (Set.Icc (LLFPB4_coordinate L x (LLFPB4_predNode {0, 1} i.val)) (x i.val))) =
      Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
        (Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ))) *
        ((b - a - h) * (LLFPB4_aux_P04_J ε a z (-L / 2) (x 0) * LLFPB4_aux_P04_J ε b z (x 0) (x 1)) +
         (b - a + h) * (LLFPB4_aux_P04_J ε b z (-L / 2) (x 0) * LLFPB4_aux_P04_J ε a z (x 0) (x 1))) := by
    -- pointwise expansion on the open box
    have hpt : ∀ y : LLFPB4_aux_P04_Idx2 → ℝ,
        (∀ j : LLFPB4_aux_P04_Idx2,
          LLFPB4_coordinate L x (LLFPB4_predNode {0, 1} j.val) < y j ∧ y j < x j.val) →
        LLFPB4_aux_P04_Fint z (LLFPB4_wave h ![a, b]) x {0, 1} y =
          (b - a - h) * ((Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ))) *
            (Complex.exp (Complex.I * (a - z) * (y ⟨0, by decide⟩ : ℂ)) *
              Complex.exp (Complex.I * (b - z) * (y ⟨1, by decide⟩ : ℂ)))) +
          (b - a + h) * ((Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ))) *
            (Complex.exp (Complex.I * (b - z) * (y ⟨0, by decide⟩ : ℂ)) *
              Complex.exp (Complex.I * (a - z) * (y ⟨1, by decide⟩ : ℂ)))) := by
      intro y hy
      have hy0 := hy ⟨0, by decide⟩
      have hy1 := hy ⟨1, by decide⟩
      simp only [hp0, hp1, LLFPB4_aux_P04_coordinate_zero, hc1] at hy0 hy1
      have hr : LLFPB4_replaceSelected ({0, 1} : Finset (Fin 2)) x y =
          ![y ⟨0, by decide⟩, y ⟨1, by decide⟩] := by
        funext i
        fin_cases i <;> simp [LLFPB4_replaceSelected]
      unfold LLFPB4_aux_P04_Fint
      rw [hr, LLFPB4_aux_P04_wave_monotone _ _ _ (LLFPB4_aux_P04_mono2 (hy0.2.le.trans hy1.1.le)),
        LLFPB4_aux_P04_chi_two', huniv, Finset.sum_pair hne]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 : Complex.exp (Complex.I * z * (((x 0 - y ⟨0, by decide⟩ : ℝ) : ℂ) +
            ((x 1 - y ⟨1, by decide⟩ : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * a * (y ⟨0, by decide⟩ : ℂ)) *
            Complex.exp (Complex.I * b * (y ⟨1, by decide⟩ : ℂ))) =
          (Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ))) *
          (Complex.exp (Complex.I * (a - z) * (y ⟨0, by decide⟩ : ℂ)) *
            Complex.exp (Complex.I * (b - z) * (y ⟨1, by decide⟩ : ℂ))) := by
        simp only [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : Complex.exp (Complex.I * z * (((x 0 - y ⟨0, by decide⟩ : ℝ) : ℂ) +
            ((x 1 - y ⟨1, by decide⟩ : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * b * (y ⟨0, by decide⟩ : ℂ)) *
            Complex.exp (Complex.I * a * (y ⟨1, by decide⟩ : ℂ))) =
          (Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ))) *
          (Complex.exp (Complex.I * (b - z) * (y ⟨0, by decide⟩ : ℂ)) *
            Complex.exp (Complex.I * (a - z) * (y ⟨1, by decide⟩ : ℂ))) := by
        simp only [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (b - a - h) * e1 + (b - a + h) * e2
    -- the box integrals of the exponential products
    have hGEN : ∀ c : Fin 2 → ℂ, (∀ i, c i ≠ z) →
        (ε : ℂ) ^ 2 * ∫ y : LLFPB4_aux_P04_Idx2 → ℝ,
          (Complex.exp (Complex.I * (c 0 - z) * (y ⟨0, by decide⟩ : ℂ)) *
            Complex.exp (Complex.I * (c 1 - z) * (y ⟨1, by decide⟩ : ℂ)))
          ∂(Measure.pi fun i : LLFPB4_aux_P04_Idx2 =>
            (volume : Measure ℝ).restrict (Set.Icc (LLFPB4_coordinate L x (LLFPB4_predNode {0, 1} i.val)) (x i.val))) =
        LLFPB4_aux_P04_J ε (c 0) z (-L / 2) (x 0) * LLFPB4_aux_P04_J ε (c 1) z (x 0) (x 1) := by
      intro c hc
      have hu : ∀ j : LLFPB4_aux_P04_Idx2,
          LLFPB4_coordinate L x (LLFPB4_predNode {0, 1} j.val) ≤ x j.val := by
        intro j
        rcases hall j with rfl | rfl
        · simp only [hp0, LLFPB4_aux_P04_coordinate_zero]; exact (hbox 0).1.le
        · simp only [hp1, hc1]; exact h01.le
      have := LLFPB4_aux_P04_box_exp_product_gen (ι := LLFPB4_aux_P04_Idx2) ε z (fun j => c j.val)
        (fun j => LLFPB4_coordinate L x (LLFPB4_predNode {0, 1} j.val)) (fun j => x j.val) hu
        (fun j => hc j.val)
      have hP : ∀ y : LLFPB4_aux_P04_Idx2 → ℝ, ∏ j : LLFPB4_aux_P04_Idx2,
          Complex.exp (Complex.I * ((fun j : LLFPB4_aux_P04_Idx2 => c j.val) j - z) * (y j : ℂ)) =
          Complex.exp (Complex.I * (c 0 - z) * (y ⟨0, by decide⟩ : ℂ)) *
            Complex.exp (Complex.I * (c 1 - z) * (y ⟨1, by decide⟩ : ℂ)) := by
        intro y
        rw [huniv, Finset.prod_pair hne]
      simp only [hP] at this
      rw [Fintype.card_coe, Finset.card_pair (by decide), huniv, Finset.prod_pair hne] at this
      simp only [hp0, hp1, LLFPB4_aux_P04_coordinate_zero, hc1] at this
      unfold LLFPB4_aux_P04_J
      exact this
    have hcont : ∀ c : Fin 2 → ℂ, Continuous (fun y : LLFPB4_aux_P04_Idx2 → ℝ =>
        Complex.exp (Complex.I * (c 0 - z) * (y ⟨0, by decide⟩ : ℂ)) *
          Complex.exp (Complex.I * (c 1 - z) * (y ⟨1, by decide⟩ : ℂ))) := by
      intro c
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply _)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply _))))
    have hA : ∫ y : LLFPB4_aux_P04_Idx2 → ℝ, LLFPB4_aux_P04_Fint z (LLFPB4_wave h ![a, b]) x {0, 1} y
          ∂(Measure.pi fun i : LLFPB4_aux_P04_Idx2 =>
            (volume : Measure ℝ).restrict
              (Set.Icc (LLFPB4_coordinate L x (LLFPB4_predNode {0, 1} i.val)) (x i.val))) =
        ∫ y : LLFPB4_aux_P04_Idx2 → ℝ,
          ((b - a - h) * ((Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ))) *
            (Complex.exp (Complex.I * (![a, b] 0 - z) * (y ⟨0, by decide⟩ : ℂ)) *
              Complex.exp (Complex.I * (![a, b] 1 - z) * (y ⟨1, by decide⟩ : ℂ)))) +
          (b - a + h) * ((Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ))) *
            (Complex.exp (Complex.I * (![b, a] 0 - z) * (y ⟨0, by decide⟩ : ℂ)) *
              Complex.exp (Complex.I * (![b, a] 1 - z) * (y ⟨1, by decide⟩ : ℂ)))))
          ∂(Measure.pi fun i : LLFPB4_aux_P04_Idx2 =>
            (volume : Measure ℝ).restrict
              (Set.Icc (LLFPB4_coordinate L x (LLFPB4_predNode {0, 1} i.val)) (x i.val))) := by
      refine LLFPB4_aux_P04_pi_integral_congr _ _ _ _ (fun y hy => ?_)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hpt y hy
    rw [hA]
    have hi1 := LLFPB4_aux_integrable_pi (ι := LLFPB4_aux_P04_Idx2)
      (fun i => LLFPB4_coordinate L x (LLFPB4_predNode {0, 1} i.val)) (fun i => x i.val)
      (fun y : LLFPB4_aux_P04_Idx2 → ℝ => (b - a - h) * ((Complex.exp (Complex.I * z * (x 0 : ℂ)) *
        Complex.exp (Complex.I * z * (x 1 : ℂ))) *
        (Complex.exp (Complex.I * (![a, b] 0 - z) * (y ⟨0, by decide⟩ : ℂ)) *
          Complex.exp (Complex.I * (![a, b] 1 - z) * (y ⟨1, by decide⟩ : ℂ)))))
      (continuous_const.mul (continuous_const.mul (hcont ![a, b])))
    have hi2 := LLFPB4_aux_integrable_pi (ι := LLFPB4_aux_P04_Idx2)
      (fun i => LLFPB4_coordinate L x (LLFPB4_predNode {0, 1} i.val)) (fun i => x i.val)
      (fun y : LLFPB4_aux_P04_Idx2 → ℝ => (b - a + h) * ((Complex.exp (Complex.I * z * (x 0 : ℂ)) *
        Complex.exp (Complex.I * z * (x 1 : ℂ))) *
        (Complex.exp (Complex.I * (![b, a] 0 - z) * (y ⟨0, by decide⟩ : ℂ)) *
          Complex.exp (Complex.I * (![b, a] 1 - z) * (y ⟨1, by decide⟩ : ℂ)))))
      (continuous_const.mul (continuous_const.mul (hcont ![b, a])))
    rw [integral_add hi1 hi2]
    simp only [integral_const_mul]
    have g1 := hGEN ![a, b] (fun i => by fin_cases i <;> simp [ha, hb])
    have g2 := hGEN ![b, a] (fun i => by fin_cases i <;> simp [ha, hb])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at g1 g2 ⊢
    linear_combination Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
      ((b - a - h) * (Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ))) * g1 +
       (b - a + h) * (Complex.exp (Complex.I * z * (x 0 : ℂ)) * Complex.exp (Complex.I * z * (x 1 : ℂ))) * g2)
  exact hmain

theorem LLFPB4_aux_P04_expdiff (c z : ℂ) (t : ℝ) :
    Complex.exp (Complex.I * (c - z) * (t : ℂ)) =
      Complex.exp (Complex.I * c * (t : ℂ)) / Complex.exp (Complex.I * z * (t : ℂ)) := by
  rw [← Complex.exp_sub]; congr 1; ring

theorem LLFPB4_aux_P04_exp_neg_half (c : ℂ) (L : ℝ) :
    Complex.exp (-Complex.I * c * (L : ℂ) / 2) = Complex.exp (Complex.I * c * ((-L / 2 : ℝ) : ℂ)) := by
  congr 1; push_cast; ring

/-- AUX (piece 25): the final rational identity in the exponential atoms. -/
theorem LLFPB4_aux_P04_alg25 (h a b z pa0 pa1 pb0 pb1 pz0 pz1 ma mb mz : ℂ)
    (hza : z - a ≠ 0) (hzb : z - b ≠ 0) (h0 : pz0 ≠ 0) (h1 : pz1 ≠ 0) (hm : mz ≠ 0) :
    mz * (((b - a - h) * (pa0 * pb1) + (b - a + h) * (pb0 * pa1)) +
      ((b - a - h) * pz0 * pb1) * (h / (z - a) * (pa0 / pz0 - ma / mz)) +
      ((b - a + h) * pz0 * pa1) * (h / (z - b) * (pb0 / pz0 - mb / mz)) +
      (((b - a - h) * pz1 * pb0) * (h / (z - a) * (pa0 / pz0 - ma / mz)) +
       ((b - a + h) * pz1 * pa0) * (h / (z - b) * (pb0 / pz0 - mb / mz)) +
       ((b - a + h) * pz1 * pb0) * (h / (z - a) * (pa1 / pz1 - pa0 / pz0)) +
       ((b - a - h) * pz1 * pa0) * (h / (z - b) * (pb1 / pz1 - pb0 / pz0))) +
      (pz0 * pz1) * ((b - a - h) * ((h / (z - a) * (pa0 / pz0 - ma / mz)) *
          (h / (z - b) * (pb1 / pz1 - pb0 / pz0))) +
        (b - a + h) * ((h / (z - b) * (pb0 / pz0 - mb / mz)) *
          (h / (z - a) * (pa1 / pz1 - pa0 / pz0))))) =
    mz * (1 + h / (z - a)) * (1 + h / (z - b)) *
        ((b - a - h) * (pa0 * pb1) + (b - a + h) * (pb0 * pa1)) +
      ((-h) / ((z - a) * (z - b))) * ma * (a - b + h) *
        ((b - z - h) * (pz0 * pb1) + (b - z + h) * (pb0 * pz1)) +
      ((-h) / ((z - a) * (z - b))) * mb * (b - a + h) *
        ((z - a - h) * (pa0 * pz1) + (z - a + h) * (pz0 * pa1)) := by
  field_simp
  ring


/- B4-0014-25: Two-particle off-shell A formula including the spectator crossing -/
-- NOTE (reviewer 01-40, DAG): the proof evaluates `wave` on non-monotone pairs, so piece 25 additionally depends on
-- piece 103 (sorting invariance, or a Fin-2 sort lemma) and on interval splitting at x₀
-- (`intervalIntegral.integral_add_adjacent_intervals`, or piece 17). Size: closer to L if done by hand; it duplicates
-- the n = 2 case of 22 and should stay a regression check only.
theorem LLFPB4_A_two_particles (L ε : ℝ) (hL : 0 < L)
    (a b z : ℂ) (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (x : Fin 2 → ℝ) (hx : StrictMono x)
    (hbox : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    let h := Complex.I * (ε : ℂ)
    LLFPB4_AKernel L ε z (LLFPB4_wave h ![a,b]) x =
      Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
        (1 + h / (z-a)) * (1 + h / (z-b)) *
          LLFPB4_chi h ![a,b] x +
      ((-h) / ((z-a)*(z-b))) *
        Complex.exp (-Complex.I * a * (L : ℂ) / 2) *
        (a-b+h) * LLFPB4_chi h ![z,b] x +
      ((-h) / ((z-a)*(z-b))) *
        Complex.exp (-Complex.I * b * (L : ℂ) / 2) *
        (b-a+h) * LLFPB4_chi h ![a,z] x
  := by
  dsimp only
  have hza' : z - a ≠ 0 := sub_ne_zero.2 hza
  have hzb' : z - b ≠ 0 := sub_ne_zero.2 hzb
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  unfold LLFPB4_AKernel
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), LLFPB4_A_selection_zero,
    LLFPB4_aux_P04_S0 L ε a b z hza.symm hzb.symm x hx hbox,
    LLFPB4_aux_P04_S1 L ε a b z hza.symm hzb.symm x hx hbox,
    LLFPB4_aux_P04_S01 L ε a b z hza.symm hzb.symm x hx hbox,
    LLFPB4_aux_P04_wave_monotone _ _ _ hx.monotone,
    LLFPB4_aux_P04_chi_two' _ a b, LLFPB4_aux_P04_chi_two' _ z b, LLFPB4_aux_P04_chi_two' _ a z]
  simp only [LLFPB4_aux_P04_J, LLFPB4_aux_P04_expdiff]
  rw [LLFPB4_aux_P04_exp_neg_half z L, LLFPB4_aux_P04_exp_neg_half a L, LLFPB4_aux_P04_exp_neg_half b L]
  have key := LLFPB4_aux_P04_alg25 (Complex.I * (ε : ℂ)) a b z
    (Complex.exp (Complex.I * a * (x 0 : ℂ))) (Complex.exp (Complex.I * a * (x 1 : ℂ)))
    (Complex.exp (Complex.I * b * (x 0 : ℂ))) (Complex.exp (Complex.I * b * (x 1 : ℂ)))
    (Complex.exp (Complex.I * z * (x 0 : ℂ))) (Complex.exp (Complex.I * z * (x 1 : ℂ)))
    (Complex.exp (Complex.I * a * ((-L / 2 : ℝ) : ℂ))) (Complex.exp (Complex.I * b * ((-L / 2 : ℝ) : ℂ)))
    (Complex.exp (Complex.I * z * ((-L / 2 : ℝ) : ℂ)))
    hza' hzb' (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  linear_combination key



/- B4-0014-33: An unselected output has at most one integrated occupant -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): Cfg.occ_unselected_integrated_le_one, Cfg.spectatorsAt_unselected.
-- NEW (proposed)
theorem LLFPB4_spectator_occupancy (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (p : Fin n) (hp : p ∉ c.selected) :
    p ∈ LLFPB4_occupants c (p.val+1) ∧
    (c.selected.filter (fun i => LLFPB4_dest c i = p.val+1)).card ≤ 1 ∧
    (LLFPB4_occupants c (p.val+1)).card ≤ 2
  := by
  have hpo : p ∈ LLFPB4_occupants c (p.val+1) := by
    unfold LLFPB4_occupants
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, LLFPB4_aux_P04_dest_unsel c hp⟩
  refine ⟨hpo, ?_, LLFPB4_aux_P04_occ_card_le_two c hc p⟩
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  have hao : a ∈ LLFPB4_occupants c (p.val+1) := Finset.mem_filter.2 ⟨Finset.mem_univ _, ha.2⟩
  have hbo : b ∈ LLFPB4_occupants c (p.val+1) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hp ((LLFPB4_aux_P04_occ_pair c hc p hao hbo h).1 ▸ ha.1)
  · exact hp ((LLFPB4_aux_P04_occ_pair c hc p hbo hao h).1 ▸ hb.1)



/- B4-0014-34: A selected output has only its own and next interval occupants -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): Cfg.selected_collision_consecutive, Cfg.selected_collision_A, Cfg.integratedAt_card_le_two.
-- NEW (proposed): immediate selected successor, whether or not p is selected.
def LLFPB4_Next {n : ℕ} (I : Finset (Fin n)) (p q : Fin n) : Prop :=
  q ∈ I ∧ p < q ∧ ∀ j ∈ I, p < j → q ≤ j

-- CORRECTION (decidability convention): explicit instance, used by `RetValid`/`Fibre` (pieces 38, 46).
instance LLFPB4_Next_decidable {n : ℕ} (I : Finset (Fin n)) (p q : Fin n) :
    Decidable (LLFPB4_Next I p q) := by
  unfold LLFPB4_Next; infer_instance

theorem LLFPB4_aux_P04_Next_unique {n : ℕ} {I : Finset (Fin n)} {p a b : Fin n}
    (ha : LLFPB4_Next I p a) (hb : LLFPB4_Next I p b) : a = b :=
  le_antisymm (ha.2.2 b hb.1 hb.2.1) (hb.2.2 a ha.1 ha.2.1)


-- NEW (proposed)
theorem LLFPB4_selected_occupancy (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (p : Fin n) (hp : p ∈ c.selected) :
    (∀ i ∈ LLFPB4_occupants c (p.val+1),
      i = p ∨ LLFPB4_Next c.selected p i) ∧
    (LLFPB4_occupants c (p.val+1)).card ≤ 2

-- NEW (proposed)
  := by
  refine ⟨?_, LLFPB4_aux_P04_occ_card_le_two c hc p⟩
  intro i hi
  by_cases hip : i = p
  · exact Or.inl hip
  · right
    have hi' : LLFPB4_dest c i = p.val + 1 := (Finset.mem_filter.1 hi).2
    have his : i ∈ c.selected := by
      by_contra h
      apply hip
      rw [LLFPB4_aux_P04_dest_unsel c h] at hi'
      exact Fin.ext (by omega)
    rw [LLFPB4_aux_P04_dest_sel c his] at hi'
    have hg := (hc.1 i his).2
    refine ⟨his, ?_, ?_⟩
    · by_contra hnot
      have hlt : i < p := lt_of_le_of_ne (not_lt.1 hnot) hip
      obtain ⟨h1, h2⟩ := LLFPB4_aux_P04_sel_lt c hc his hp hlt
      split_ifs at hi' <;> omega
    · intro j hj hpj
      by_contra hnot
      have hlt : j < i := lt_of_not_ge hnot
      obtain ⟨h1, h2⟩ := LLFPB4_aux_P04_sel_lt c hc hj his hlt
      have : p.val < j.val := hpj
      split_ifs at hi' <;> omega


theorem LLFPB4_selected_collision_endpoints (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (p q : Fin n) (hp : p ∈ c.selected)
    (hq : LLFPB4_Next c.selected p q)
    (hcol : (LLFPB4_occupants c (p.val+1)).card = 2) :
    (c.gap p).val = p.val ∧ c.upper p = true ∧
    (c.gap q).val = p.val+1 ∧ c.upper q = false
  := by
  have hpq : p < q := hq.2.1
  have hsub : LLFPB4_occupants c (p.val+1) ⊆ {p, q} := by
    intro i hi
    rcases (LLFPB4_selected_occupancy n c hc p hp).1 i hi with h | h
    · simp [h]
    · simp [LLFPB4_aux_P04_Next_unique h hq]
  have heq : LLFPB4_occupants c (p.val+1) = {p, q} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcol, Finset.card_pair hpq.ne]) 
  have hpo : p ∈ LLFPB4_occupants c (p.val+1) := by rw [heq]; simp
  have hqo : q ∈ LLFPB4_occupants c (p.val+1) := by rw [heq]; simp
  exact (LLFPB4_aux_P04_occ_pair c hc p hpo hqo hpq).2.2 hp



/- B4-0014-35: The A boundary has at most one occupant -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): Cfg.occ_boundary_le_one.
-- NEW (proposed)
theorem LLFPB4_boundary_occupancy (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) :
    (LLFPB4_occupants c 0).card ≤ 1 ∧
    ∀ i ∈ LLFPB4_occupants c 0,
      i ∈ c.selected ∧ (c.gap i).val = 0 ∧ c.upper i = false ∧
      ∀ j ∈ c.selected, i ≤ j
  := by
  have key : ∀ i ∈ LLFPB4_occupants c 0,
      i ∈ c.selected ∧ (c.gap i).val = 0 ∧ c.upper i = false ∧
      ∀ j ∈ c.selected, i ≤ j := by
    intro i hi
    have hi' : LLFPB4_dest c i = 0 := (Finset.mem_filter.1 hi).2
    have his : i ∈ c.selected := by
      by_contra h
      rw [LLFPB4_aux_P04_dest_unsel c h] at hi'
      omega
    rw [LLFPB4_aux_P04_dest_sel c his] at hi'
    have hb : c.upper i = false := by
      by_contra hb
      have hb' : c.upper i = true := by simpa using hb
      rw [hb'] at hi'
      simp at hi'
    have hg0 : (c.gap i).val = 0 := by
      rw [hb] at hi'
      simpa using hi'
    refine ⟨his, hg0, hb, fun j hj => ?_⟩
    by_contra hnot
    have hlt : j < i := lt_of_not_ge hnot
    obtain ⟨h1, h2⟩ := LLFPB4_aux_P04_sel_lt c hc hj his hlt
    omega
  refine ⟨?_, key⟩
  rw [Finset.card_le_one]
  intro a ha b hb
  exact le_antisymm ((key a ha).2.2.2 b (key b hb).1) ((key b hb).2.2.2 a (key a ha).1)



/-- AUX (Part 04): consecutive slot keys with no key strictly between have consecutive ranks. -/
theorem LLFPB4_aux_P04_rank_step {n : ℕ} (I : Finset (Fin n)) (g : Fin n → Fin (n+1))
    (hg : LLFPB4_AGaps I g) {a b : Fin n}
    (hab : LLFPB4_slotKey I g a < LLFPB4_slotKey I g b)
    (hno : ∀ w, LLFPB4_slotKey I g a < LLFPB4_slotKey I g w →
      LLFPB4_slotKey I g w < LLFPB4_slotKey I g b → False) :
    LLFPB4_rankNat I g a + 1 = LLFPB4_rankNat I g b := by
  have hinj := LLFPB4_slotKey_injective n I g hg
  unfold LLFPB4_rankNat
  have hset : Finset.univ.filter (fun j => LLFPB4_slotKey I g j < LLFPB4_slotKey I g b) =
      insert a (Finset.univ.filter (fun j => LLFPB4_slotKey I g j < LLFPB4_slotKey I g a)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      rcases lt_trichotomy (LLFPB4_slotKey I g j) (LLFPB4_slotKey I g a) with h | h | h
      · exact Or.inr h
      · exact Or.inl (hinj h)
      · exact absurd (hno j h hj) id
    · rintro (rfl | h)
      · exact hab
      · exact h.trans hab
  rw [hset, Finset.card_insert_of_notMem]
  simp

theorem LLFPB4_aux_P04_adj_of_lt {n : ℕ} (c : LLFPB4_ARaw n) (hc : LLFPB4_AValid c) (p : Fin n)
    {a b : Fin n} (ha : a ∈ LLFPB4_occupants c (p.val+1))
    (hb : b ∈ LLFPB4_occupants c (p.val+1)) (hab : a < b) :
    LLFPB4_rankNat c.selected c.gap a + 1 = LLFPB4_rankNat c.selected c.gap b ∨
    LLFPB4_rankNat c.selected c.gap b + 1 = LLFPB4_rankNat c.selected c.gap a := by
  obtain ⟨hap, hbs, hend⟩ := LLFPB4_aux_P04_occ_pair c hc p ha hb hab
  have hapv : a.val = p.val := congrArg Fin.val hap
  have hb' : LLFPB4_dest c b = p.val + 1 := (Finset.mem_filter.1 hb).2
  by_cases has : a ∈ c.selected
  · obtain ⟨e1, e2, e3, e4⟩ := hend has
    left
    have ka : LLFPB4_slotKey c.selected c.gap a = 2 * p.val + 1 := by
      rw [LLFPB4_aux_slotKey_sel _ has]; omega
    have kb : LLFPB4_slotKey c.selected c.gap b = 2 * p.val + 3 := by
      rw [LLFPB4_aux_slotKey_sel _ hbs]; omega
    refine LLFPB4_aux_P04_rank_step c.selected c.gap hc.1 (by omega) (fun w h1 h2 => ?_)
    by_cases hws : w ∈ c.selected
    · rw [LLFPB4_aux_slotKey_sel _ hws] at h1 h2; omega
    · rw [LLFPB4_aux_slotKey_unsel _ hws] at h1 h2
      have : w = a := Fin.ext (by omega)
      exact hws (this ▸ has)
  · have ka : LLFPB4_slotKey c.selected c.gap a = 2 * p.val + 2 := by
      rw [LLFPB4_aux_slotKey_unsel _ has]; omega
    rw [LLFPB4_aux_P04_dest_sel c hbs] at hb'
    by_cases hub : c.upper b = true
    · right
      rw [if_pos hub] at hb'
      have kb : LLFPB4_slotKey c.selected c.gap b = 2 * p.val + 1 := by
        rw [LLFPB4_aux_slotKey_sel _ hbs]; omega
      exact LLFPB4_aux_P04_rank_step c.selected c.gap hc.1 (by omega) (fun w h1 h2 => by omega)
    · left
      rw [if_neg hub] at hb'
      have kb : LLFPB4_slotKey c.selected c.gap b = 2 * p.val + 3 := by
        rw [LLFPB4_aux_slotKey_sel _ hbs]; omega
      exact LLFPB4_aux_P04_rank_step c.selected c.gap hc.1 (by omega) (fun w h1 h2 => by omega)


/- B4-0014-36: Two occupants of a collision are adjacent input slots -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): Cfg.collision_keys_adjacent, Cfg.collision_rank_adjacent.
-- NEW (proposed)
theorem LLFPB4_collision_adjacent (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (p u v : Fin n) (huv : u ≠ v)
    (hocc : LLFPB4_occupants c (p.val+1) = {u,v}) :
    LLFPB4_rankNat c.selected c.gap u + 1 = LLFPB4_rankNat c.selected c.gap v ∨
    LLFPB4_rankNat c.selected c.gap v + 1 = LLFPB4_rankNat c.selected c.gap u
  := by
  have hu : u ∈ LLFPB4_occupants c (p.val+1) := by rw [hocc]; simp
  have hv : v ∈ LLFPB4_occupants c (p.val+1) := by rw [hocc]; simp
  rcases lt_or_gt_of_ne huv with h | h
  · exact LLFPB4_aux_P04_adj_of_lt c hc p hu hv h
  · exact (LLFPB4_aux_P04_adj_of_lt c hc p hv hu h).symm



/- B4-0014-37: Every collision has a next retained selected coordinate -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): Cfg.collision_cases, Cfg.leastCollision.
-- NEW (proposed)
theorem LLFPB4_collision_successor (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (p : Fin n)
    (hcol : (LLFPB4_occupants c (p.val+1)).card = 2) :
    ∃! q : Fin n, LLFPB4_Next (c.selected.erase p) p q ∧
      LLFPB4_occupants c (p.val+1) = {p,q} ∧
      (if p ∈ c.selected then
        (c.gap p).val = p.val ∧ c.upper p = true ∧
        (c.gap q).val = p.val+1 ∧ c.upper q = false
       else
        ((c.gap q).val = p.val ∧ c.upper q = true) ∨
        ((c.gap q).val = p.val+1 ∧ c.upper q = false))
  := by
  obtain ⟨a, b, hab, hocc⟩ := Finset.card_eq_two.1 hcol
  have hex : ∃ u v : Fin n, u < v ∧ LLFPB4_occupants c (p.val+1) = {u, v} := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hocc⟩
    · exact ⟨b, a, h, by rw [hocc, Finset.pair_comm]⟩
  obtain ⟨u, v, huv, hocc'⟩ := hex
  have hu : u ∈ LLFPB4_occupants c (p.val+1) := by rw [hocc']; simp
  have hv : v ∈ LLFPB4_occupants c (p.val+1) := by rw [hocc']; simp
  obtain ⟨hup, hvs, hend⟩ := LLFPB4_aux_P04_occ_pair c hc p hu hv huv
  subst hup
  have hv' : LLFPB4_dest c v = u.val + 1 := (Finset.mem_filter.1 hv).2
  have hnext : LLFPB4_Next (c.selected.erase u) u v := by
    refine ⟨Finset.mem_erase.2 ⟨huv.ne', hvs⟩, huv, fun j hj hpj => ?_⟩
    rw [Finset.mem_erase] at hj
    by_contra hnot
    have hlt : j < v := lt_of_not_ge hnot
    obtain ⟨h1, h2⟩ := LLFPB4_aux_P04_sel_lt c hc hj.2 hvs hlt
    have : u.val < j.val := hpj
    rw [LLFPB4_aux_P04_dest_sel c hvs] at hv'
    split_ifs at hv' <;> omega
  refine ⟨v, ⟨hnext, hocc', ?_⟩, ?_⟩
  · by_cases hps : u ∈ c.selected
    · rw [if_pos hps]; exact hend hps
    · rw [if_neg hps]
      rw [LLFPB4_aux_P04_dest_sel c hvs] at hv'
      by_cases hb : c.upper v = true
      · rw [if_pos hb] at hv'
        exact Or.inl ⟨by omega, hb⟩
      · rw [if_neg hb] at hv'
        exact Or.inr ⟨by omega, by simpa using hb⟩
  · rintro q ⟨hq, hocc'', _⟩
    have hqo : q ∈ LLFPB4_occupants c (u.val+1) := by rw [hocc'']; simp
    rw [hocc'] at hqo
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqo
    rcases hqo with h | h
    · exact absurd h (Finset.mem_erase.1 hq.1).1
    · exact h

end LiebLiniger.FixedPeriod.Quantum
