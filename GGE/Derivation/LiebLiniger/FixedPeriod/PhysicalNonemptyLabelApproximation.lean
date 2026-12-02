import LiebLiniger.FixedPeriod.PhysicalLabelPartition

/-! Arbitrary-positive-epsilon nonempty occupation fractions and literal
sorted labels. No GoodEpsilon mass lower bound, inverse field, asymptotic
limit, or positive-mass action realization is used. This is the exact
finite-support/cardinality proof from PhysicalLabelApproximation with the
only needed division hypotheses epsilon>0 and actual count>0 explicit.
UNCOMPILED source; root alone integrates and admits compiler checks. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal Classical

namespace LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
open LiebLiniger.FixedPeriod.CellAveragingCandidate

/-- Literal normalized restricted occupation mass equals the sorted-mode
count fraction for every positive epsilon with nonempty actual particle set.
Finite support is earned before manipulating real infinite sums. -/
lemma quantum_fraction_eq_card_of_count_pos (D : Actions) (e : ℝ)
    (he : 0<e) (hN : 0<D.count e)
    (P : ℤ → Prop) [DecidablePred P] :
    D.restrictedQuantumMass P e / D.quantumMass e =
      ((Finset.univ.filter (fun a : Fin (D.count e) =>
        P (Spectral.configurationMode (D.configuration e) a))).card : ℝ) /
          (D.count e : ℝ) := by
  classical
  dsimp only [count]
  have hs : Summable (fun m : ℤ => (occupation e D.E m : ℝ) *
      (if P m then (1 : ℝ) else 0)) := by
    apply summable_of_hasFiniteSupport
    apply (occupation_finite_support_all D.E D.nonnegative D.mass_summable e).subset
    intro m hm hz
    apply hm
    change (occupation e D.E m : ℝ) * (if P m then (1 : ℝ) else 0) = 0
    rw [hz, Nat.cast_zero, zero_mul]
  have hpoint (m : ℤ) : (if P m then e * (occupation e D.E m : ℝ) else 0) =
      e * ((occupation e D.E m : ℝ) * (if P m then (1 : ℝ) else 0)) := by
    split_ifs <;> ring
  have hsort : (∑ a : Fin (Spectral.configurationSize (D.configuration e)),
      if P (Spectral.configurationMode (D.configuration e) a) then (1 : ℝ) else 0) =
      ∑' m : ℤ, (occupation e D.E m : ℝ) * (if P m then (1 : ℝ) else 0) := by
    exact Spectral.occupationConfiguration_sum D.E D.nonnegative D.mass_summable e
      (fun m : ℤ => if P m then (1 : ℝ) else 0)
  have hbool : (∑ a : Fin (Spectral.configurationSize (D.configuration e)),
      if P (Spectral.configurationMode (D.configuration e) a) then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun a : Fin (Spectral.configurationSize (D.configuration e)) =>
        P (Spectral.configurationMode (D.configuration e) a))).card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_one] <;>
      congr 1 <;> ext a <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard := hbool.symm.trans hsort
  change (∑' m : ℤ, if P m then e * (occupation e D.E m : ℝ) else 0) /
    D.quantumMass e = _
  rw [tsum_congr hpoint, hs.tsum_mul_left e, ← hcard, D.quantumMass_eq]
  dsimp only [count]
  have hεne := he.ne'
  have hNcfg : 0 < Spectral.configurationSize (D.configuration e) := by
    simpa only [count] using hN
  have hNne : (Spectral.configurationSize (D.configuration e) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNcfg)
  field_simp <;> congr 2 <;> ext a <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem := @Finset.mem_filter
    (Fin (Spectral.configurationSize (D.configuration e)))
    (fun b => P (Spectral.configurationMode (D.configuration e) b))
    (fun b => Classical.propDecidable
      (P (Spectral.configurationMode (D.configuration e) b)))
    Finset.univ a
  constructor
  · intro hp
    exact hmem.mpr ⟨Finset.mem_univ _, hp⟩
  · intro hp
    exact (hmem.mp hp).2

/-- Literal sorted label value on its actual open cumulative occupation
block. The interval is determined by the same restricted occupation sums;
no small-epsilon mass comparison is required. -/
theorem step_labels_on_quantumBlock_of_count_pos (D : Actions) (epsilon : ℝ)
    (hepsilon : 0<epsilon) (hN : 0<D.count epsilon) (m : ℤ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hblock : t ∈ Ioo (D.leftQuantumEndpoint epsilon m) (D.rightQuantumEndpoint epsilon m)) :
    step (D.labels epsilon) t = D.frequency m := by
  classical
  have hNr : (0 : ℝ) < D.count epsilon := Nat.cast_pos.mpr hN
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_cells hN).symm ▸ ht)
  change step (D.labels epsilon) t = _
  rw [step_on_cell hN _ i hi]
  have hilow := hi.1
  have hiupper := hi.2
  have hbleft := hblock.1
  have hbright := hblock.2
  let v : Fin (D.count epsilon) → ℤ := Spectral.configurationMode (D.configuration epsilon)
  have hv : Monotone v := Spectral.configurationMode_monotone _
  have heq : v i = m := by
    rcases lt_trichotomy (v i) m with hlt | heq | hgt
    · have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun a => v a < m) := by
        intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hv (Finset.mem_Iic.mp ha)).trans_lt hlt⟩
      have hiic : (Finset.Iic i).card = (i : ℕ) + 1 := Fin.card_Iic i
      have hcard : (i : ℕ) + 1 ≤ (Finset.univ.filter (fun a => v a < m)).card :=
        hiic.symm.trans_le (Finset.card_le_card hsub)
      have hcardR : ((i : ℕ) + 1 : ℝ) ≤
          ((Finset.univ.filter (fun a => v a < m)).card : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (Nat.cast_le.mpr hcard : (((i : ℕ) + 1 : ℕ) : ℝ) ≤
            ((Finset.univ.filter (fun a => v a < m)).card : ℝ))
      have hbound := div_le_div_of_nonneg_right hcardR hNr.le
      have hfilter :
          Finset.univ.filter (fun a : Fin (D.count epsilon) =>
            Spectral.configurationMode (D.configuration epsilon) a < m) =
          Finset.univ.filter (fun a : Fin (D.count epsilon) => v a < m) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
      have he : D.leftQuantumEndpoint epsilon m =
          ((Finset.univ.filter (fun a : Fin (D.count epsilon) => v a < m)).card : ℝ) /
            (D.count epsilon : ℝ) := by
        unfold leftQuantumEndpoint
        simpa only [hfilter] using D.quantum_fraction_eq_card_of_count_pos epsilon hepsilon hN (fun l => l < m)
      change t ≤ ((i : ℕ) + 1 : ℝ) / (D.count epsilon : ℝ) at hiupper
      change t < D.rightQuantumEndpoint epsilon m at hbright
      change D.leftQuantumEndpoint epsilon m < t at hbleft
      change ((i : ℕ) + 1 : ℝ) / (D.count epsilon : ℝ) ≤ _ at hbound
      linarith only [hiupper, hbound, he, hbleft]
    · exact heq
    · have hsub : Finset.univ.filter (fun a => v a ≤ m) ⊆ Finset.Iio i := by
        intro a ha
        have ham := (Finset.mem_filter.mp ha).2
        apply Finset.mem_Iio.mpr
        by_contra hai
        have hia : i ≤ a := le_of_not_gt hai
        exact (not_le_of_gt hgt) ((hv hia).trans ham)
      have hiio : (Finset.Iio i).card = (i : ℕ) := Fin.card_Iio i
      have hcard : (Finset.univ.filter (fun a => v a ≤ m)).card ≤ (i : ℕ) :=
        (Finset.card_le_card hsub).trans_eq hiio
      have hcardR : ((Finset.univ.filter (fun a => v a ≤ m)).card : ℝ) ≤ (i : ℕ) := by
        exact Nat.cast_le.mpr hcard
      have hbound := div_le_div_of_nonneg_right hcardR hNr.le
      have hfilter :
          Finset.univ.filter (fun a : Fin (D.count epsilon) =>
            Spectral.configurationMode (D.configuration epsilon) a ≤ m) =
          Finset.univ.filter (fun a : Fin (D.count epsilon) => v a ≤ m) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
      have he : D.rightQuantumEndpoint epsilon m =
          ((Finset.univ.filter (fun a : Fin (D.count epsilon) => v a ≤ m)).card : ℝ) /
            (D.count epsilon : ℝ) := by
        unfold rightQuantumEndpoint
        simpa only [hfilter] using D.quantum_fraction_eq_card_of_count_pos epsilon hepsilon hN (fun l => l ≤ m)
      change (i : ℝ) / (D.count epsilon : ℝ) < t at hilow
      linarith only [hilow, hbound, he, hbright]
  change 2 * Real.pi * (v i : ℝ) / D.L = D.frequency m
  rw [heq]
  rfl

end LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
