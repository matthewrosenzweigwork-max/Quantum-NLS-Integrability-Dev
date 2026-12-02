import LiebLiniger.FixedPeriod.PhysicalNonemptyLabelApproximation

/-! Actual arbitrary-epsilon label-block metadata for S3-027. Cumulative
occupation fractions are earned from actual finite sorted-mode counts before
interval containment/length is used. No good-tail mass comparison, inverse
field, occupation positivity for this particular label, or asymptotic limit.
UNCOMPILED source-only. The original0d759 source remains byte-frozen. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal Classical

namespace LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
open LiebLiniger.FixedPeriod.CellAveragingCandidate

/-- The source left cumulative endpoint is the literal proportion of modes
strictly below m for every nonempty positive-epsilon configuration. -/
lemma leftQuantumEndpoint_eq_card_of_count_pos (D : Actions) (epsilon : ℝ)
    (hepsilon : 0<epsilon) (hN : 0<D.count epsilon) (m : ℤ) :
    D.leftQuantumEndpoint epsilon m =
      ((Finset.univ.filter (fun a : Fin (D.count epsilon) =>
        Spectral.configurationMode (D.configuration epsilon) a < m)).card : ℝ) /
          (D.count epsilon : ℝ) := by
  exact D.quantum_fraction_eq_card_of_count_pos epsilon hepsilon hN (fun l => l < m)

/-- The right cumulative endpoint counts modes at or below m. -/
lemma rightQuantumEndpoint_eq_card_of_count_pos (D : Actions) (epsilon : ℝ)
    (hepsilon : 0<epsilon) (hN : 0<D.count epsilon) (m : ℤ) :
    D.rightQuantumEndpoint epsilon m =
      ((Finset.univ.filter (fun a : Fin (D.count epsilon) =>
        Spectral.configurationMode (D.configuration epsilon) a ≤ m)).card : ℝ) /
          (D.count epsilon : ℝ) := by
  exact D.quantum_fraction_eq_card_of_count_pos epsilon hepsilon hN (fun l => l ≤ m)

/-- Literal cumulative quantum block lies inside the common equal-cell
interval; its open endpoints remain harmless even at 0 or1. -/
theorem quantumBlock_subset_unit_of_count_pos (D : Actions) (epsilon : ℝ)
    (hepsilon : 0<epsilon) (hN : 0<D.count epsilon) (m : ℤ) :
    Ioo (D.leftQuantumEndpoint epsilon m) (D.rightQuantumEndpoint epsilon m) ⊆
      Ioc (0:ℝ) 1 := by
  have hNr : (0:ℝ)<D.count epsilon := Nat.cast_pos.mpr hN
  have hleft : 0≤D.leftQuantumEndpoint epsilon m := by
    rw [D.leftQuantumEndpoint_eq_card_of_count_pos epsilon hepsilon hN m]
    exact div_nonneg (Nat.cast_nonneg _) hNr.le
  have hright : D.rightQuantumEndpoint epsilon m≤1 := by
    rw [D.rightQuantumEndpoint_eq_card_of_count_pos epsilon hepsilon hN m]
    apply (div_le_one hNr).mpr
    exact_mod_cast (show
      (Finset.univ.filter (fun a : Fin (D.count epsilon) =>
        Spectral.configurationMode (D.configuration epsilon) a ≤ m)).card ≤ D.count epsilon from
      (Finset.card_filter_le _ _).trans_eq (by simp))
  intro t ht
  exact ⟨hleft.trans_lt ht.1,ht.2.le.trans hright⟩

/-- Source moving-block length equals the exact selected-label particle
proportion. Zero occupation gives zero length without a positivity premise. -/
theorem quantumBlock_volume_real_eq_card_of_count_pos (D : Actions) (epsilon : ℝ)
    (hepsilon : 0<epsilon) (hN : 0<D.count epsilon) (m : ℤ) :
    volume.real (Ioo (D.leftQuantumEndpoint epsilon m) (D.rightQuantumEndpoint epsilon m)) =
      ((Finset.univ.filter (fun a : Fin (D.count epsilon) =>
        D.labels epsilon a=D.frequency m)).card : ℝ) / (D.count epsilon : ℝ) := by
  classical
  let v : Fin (D.count epsilon) → ℤ := Spectral.configurationMode (D.configuration epsilon)
  let Slt := Finset.univ.filter (fun a : Fin (D.count epsilon) => v a < m)
  let Sle := Finset.univ.filter (fun a : Fin (D.count epsilon) => v a ≤ m)
  let Seq := Finset.univ.filter (fun a : Fin (D.count epsilon) => v a=m)
  have hunion : Sle=Slt∪Seq := by
    ext a
    simp only [Sle,Slt,Seq,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    omega
  have hdisjoint : Disjoint Slt Seq := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hlt := (Finset.mem_filter.mp ha).2
    have heq := (Finset.mem_filter.mp hb).2
    exact (ne_of_lt hlt) heq
  have hcard : Sle.card=Slt.card+Seq.card := by
    rw [hunion,Finset.card_union_of_disjoint hdisjoint]
  have hcardReal : (Sle.card:ℝ)-(Slt.card:ℝ)=(Seq.card:ℝ) := by
    have hc : (Sle.card:ℝ)=(Slt.card:ℝ)+(Seq.card:ℝ) := by exact_mod_cast hcard
    linarith
  have hlabels : Seq=Finset.univ.filter (fun a : Fin (D.count epsilon) =>
      D.labels epsilon a=D.frequency m) := by
    ext a
    simp only [Seq,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (Spectral.configurationLabels_eq_frequency_iff D.L D.period_pos
      (D.configuration epsilon) a m).symm
  have hleft : D.leftQuantumEndpoint epsilon m=(Slt.card:ℝ)/(D.count epsilon:ℝ) := by
    simpa only [Slt, v] using D.leftQuantumEndpoint_eq_card_of_count_pos epsilon hepsilon hN m
  have hright : D.rightQuantumEndpoint epsilon m=(Sle.card:ℝ)/(D.count epsilon:ℝ) := by
    simpa only [Sle, v] using D.rightQuantumEndpoint_eq_card_of_count_pos epsilon hepsilon hN m
  rw [Real.volume_real_Ioo,hleft,hright,←sub_div,hcardReal,
    max_eq_left (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),hlabels]

/-- The old extra point-in-unit assumption in the plain step-value interface
is now earned from the actual cumulative block itself. -/
theorem step_labels_on_quantumBlock_of_count_pos'
    (D : Actions) (epsilon : ℝ) (hepsilon : 0<epsilon) (hN : 0<D.count epsilon)
    (m : ℤ) {t : ℝ}
    (ht : t∈Ioo (D.leftQuantumEndpoint epsilon m) (D.rightQuantumEndpoint epsilon m)) :
    step (D.labels epsilon) t=D.frequency m :=
  D.step_labels_on_quantumBlock_of_count_pos epsilon hepsilon hN m
    (D.quantumBlock_subset_unit_of_count_pos epsilon hepsilon hN m ht) ht

end LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
