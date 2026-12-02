/-
Batch005 E2/E3/E4 statement skeleton, Part 1 of 4 (support-only, not rooted, no node credit).
Pieces: 0013-201, 0013-202, 0013-203, 0013-204, 0013-205.
`E234Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_P1_*`.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part08
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace
open MeasureTheory Filter
namespace LiebLiniger.FixedPeriod.Quantum

-- B4-0013-201
-- NEW (name proposed)
def LLFPB4_B5_labelsOfModes {N : ℕ} (m : Fin N → ℤ) : Fin N → ℝ :=
  betheQuantumOfIntegerLabels m

-- NEW (name proposed)
noncomputable def LLFPB4_B5_modesOfLabels {N : ℕ}
    (I : Fin N → ℝ) : Fin N → ℤ :=
  fun a => ⌊betheOccupationIndex I a⌋

-- NEW (names proposed)
theorem LLFPB4_B5_modes_labels_left_inverse {N : ℕ}
    (m : Fin N → ℤ) :
    LLFPB4_B5_modesOfLabels (LLFPB4_B5_labelsOfModes m) = m := by
  funext a
  simp [LLFPB4_B5_modesOfLabels, LLFPB4_B5_labelsOfModes]

theorem LLFPB4_B5_labels_modes_right_inverse {N : ℕ}
    (I : Fin N → ℝ) (hpar : BetheQuantumParity I) :
    LLFPB4_B5_labelsOfModes (LLFPB4_B5_modesOfLabels I) = I := by
  obtain ⟨m, hm⟩ := (betheQuantumParity_iff_integer_indices I).mp hpar
  have hmod : LLFPB4_B5_modesOfLabels I = m := by
    funext a
    unfold LLFPB4_B5_modesOfLabels
    rw [hm a, Int.floor_intCast]
  rw [hmod]
  funext a
  have ha := hm a
  unfold betheOccupationIndex at ha
  simp only [LLFPB4_B5_labelsOfModes, betheQuantumOfIntegerLabels]
  linarith only [ha]

theorem LLFPB4_B5_admissible_labels_iff {N : ℕ}
    (I : Fin N → ℝ) :
    (BetheQuantumParity I ∧ StrictMono I) ↔
      (Monotone (LLFPB4_B5_modesOfLabels I) ∧
        LLFPB4_B5_labelsOfModes (LLFPB4_B5_modesOfLabels I) = I) := by
  constructor
  · intro h
    obtain ⟨m, hm, hI⟩ := (bethe_strict_quantum_labels_iff_integer_occupations I).mp h
    have hmod : LLFPB4_B5_modesOfLabels I = m := by
      rw [hI]
      exact LLFPB4_B5_modes_labels_left_inverse m
    exact ⟨by rw [hmod]; exact hm, LLFPB4_B5_labels_modes_right_inverse I h.1⟩
  · rintro ⟨hmono, h⟩
    exact (bethe_strict_quantum_labels_iff_integer_occupations I).mpr ⟨_, hmono, h.symm⟩

-- B4-0013-202
-- NEW (name proposed)
theorem LLFPB4_B5_admissible_unique_roots {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (I : Fin N → ℝ)
    (hpar : BetheQuantumParity I) (hI : StrictMono I) :
    ∃! k : Fin N → ℝ, StrictMono k ∧ LogBethe L ε I k := by
  have hgap := betheAdjacentGaps_of_strictMono hpar hI
  have hidx := (betheOccupationIndex_monotone_iff I).mpr hgap
  have hmono : Monotone (betheOccupationFrequency L I) := by
    intro a b hab
    rw [betheOccupationFrequency_eq_mul_index, betheOccupationFrequency_eq_mul_index]
    exact mul_le_mul_of_nonneg_left (hidx hab) (by positivity)
  obtain ⟨x, ⟨hx, hr⟩, huniq⟩ :=
    LiebLiniger.FixedPeriod.auxiliary_bethe_exists_unique hL hε _ hmono
  refine ⟨x, ⟨hx, (logarithmic_bethe_iff_existing_residual hL hε I hx).mpr hr⟩, ?_⟩
  rintro y ⟨hy, hly⟩
  exact huniq y ⟨hy, (logarithmic_bethe_iff_existing_residual hL hε I hy).mp hly⟩

-- B4-0013-203
-- NEW (name proposed)
noncomputable def LLFPB4_B5_recoveredLabels {N : ℕ}
    (L ε : ℝ) (k : Fin N → ℝ) : Fin N → ℝ :=
  fun a =>
    (L * k a +
      2 * ∑ b ∈ Finset.univ.erase a,
        Real.arctan ((k a - k b) / ε)) / (2 * Real.pi)

-- NEW (name proposed)
theorem LLFPB4_B5_recoveredLabels_strictMono {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : Fin N → ℝ) (hk : StrictMono k) :
    StrictMono (LLFPB4_B5_recoveredLabels L ε k) := by
  classical
  intro a b hab
  have hkab : k a < k b := hk hab
  have hba : b ≠ a := hab.ne'
  have hf : ∀ x y : ℝ, x ≤ y → Real.arctan (x / ε) ≤ Real.arctan (y / ε) := fun x y h =>
    Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right h hε.le)
  have hSa := Finset.add_sum_erase (Finset.univ.erase a)
    (fun c => Real.arctan ((k a - k c) / ε)) (Finset.mem_erase.2 ⟨hba, Finset.mem_univ b⟩)
  have hSb := Finset.add_sum_erase (Finset.univ.erase b)
    (fun c => Real.arctan ((k b - k c) / ε))
    (Finset.mem_erase.2 ⟨hab.ne, Finset.mem_univ a⟩)
  rw [Finset.erase_right_comm (s := Finset.univ) (a := b) (b := a)] at hSb
  have hsum : ∑ c ∈ (Finset.univ.erase a).erase b, Real.arctan ((k a - k c) / ε) ≤
      ∑ c ∈ (Finset.univ.erase a).erase b, Real.arctan ((k b - k c) / ε) :=
    Finset.sum_le_sum fun c _ => hf _ _ (by linarith)
  have hlt : Real.arctan ((k a - k b) / ε) < Real.arctan ((k b - k a) / ε) :=
    Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hε)
  unfold LLFPB4_B5_recoveredLabels
  apply div_lt_div_of_pos_right _ (by positivity)
  have hL' : L * k a < L * k b := mul_lt_mul_of_pos_left hkab hL
  linarith only [hSa, hSb, hsum, hlt, hL']

-- B4-0013-204
-- NEW (name proposed)
def LLFPB4_B5_MultiplicativeBethe {N : ℕ}
    (L ε : ℝ) (k : Fin N → ℝ) : Prop :=
  ∀ j : Fin N,
    Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
      ∏ a ∈ Finset.univ.erase j,
        (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
         ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ)))

-- NEW (name proposed)
theorem LLFPB4_B5_multiplicative_recovered_parity {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : Fin N → ℝ) (hk : StrictMono k)
    (hB : LLFPB4_B5_MultiplicativeBethe L ε k) :
    BetheQuantumParity (LLFPB4_B5_recoveredLabels L ε k) := by
  intro j
  have hd : ∀ b ∈ Finset.univ.erase j, k j - k b ≠ 0 := fun b hb =>
    sub_ne_zero.2 fun h => (Finset.mem_erase.1 hb).1 (hk.injective h).symm
  have hprod := LLFPB4_exp_arctan_finite_sum (Finset.univ.erase j)
    (fun b => k j - k b) ε hε hd
  have hprod' : Complex.exp (Complex.I *
      ((2 * ∑ b ∈ Finset.univ.erase j, Real.arctan (ε / (k j - k b)) : ℝ) : ℂ)) =
      ∏ a ∈ Finset.univ.erase j,
        (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
         ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ))) := by
    rw [hprod]
    refine Finset.prod_congr rfl fun b _ => ?_
    push_cast
    rfl
  have hexp := (hB j).trans hprod'.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hc : ((L * k j : ℝ) : ℂ) =
      ((2 * ∑ b ∈ Finset.univ.erase j, Real.arctan (ε / (k j - k b)) +
        2 * Real.pi * n : ℝ) : ℂ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    push_cast at hn ⊢
    linear_combination hn
  have hreal := Complex.ofReal_injective hc
  have hsum := arctan_ordered_bethe_sum hε hk j
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have key : L * k j + 2 * ∑ b ∈ Finset.univ.erase j, Real.arctan ((k j - k b) / ε) =
      2 * Real.pi * ((n : ℝ) + (j.val : ℝ) + 1 - ((N : ℝ) + 1) / 2) := by
    linear_combination hreal + 2 * hsum
  refine ⟨n + j.val + 1, ?_⟩
  have hrec : LLFPB4_B5_recoveredLabels L ε k j =
      ((n : ℝ) + (j.val : ℝ) + 1) - ((N : ℝ) + 1) / 2 := by
    unfold LLFPB4_B5_recoveredLabels
    rw [div_eq_iff hπ]
    linear_combination key
  rw [hrec]
  push_cast
  ring

-- B4-0013-205
-- NEW (names proposed)
theorem LLFPB4_B5_logBethe_iff_recovered {N : ℕ}
    (L ε : ℝ) (I k : Fin N → ℝ) :
    LogBethe L ε I k ↔ I = LLFPB4_B5_recoveredLabels L ε k := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · intro h
    funext a
    unfold LLFPB4_B5_recoveredLabels
    rw [eq_div_iff hπ]
    linear_combination (-1 : ℝ) * h a
  · intro h
    subst h
    intro a
    unfold LLFPB4_B5_recoveredLabels
    field_simp

theorem LLFPB4_B5_multiplicative_recovered_gaps {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : Fin N → ℝ) (hk : StrictMono k)
    (hB : LLFPB4_B5_MultiplicativeBethe L ε k) :
    BetheAdjacentGaps (LLFPB4_B5_recoveredLabels L ε k) := by
  exact betheAdjacentGaps_of_strictMono
    (LLFPB4_B5_multiplicative_recovered_parity L ε hL hε k hk hB)
    (LLFPB4_B5_recoveredLabels_strictMono L ε hL hε k hk)

theorem LLFPB4_B5_recovered_residual {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : Fin N → ℝ) (hk : StrictMono k) :
    ∀ a : Fin N,
      LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
        (betheOccupationFrequency L
          (LLFPB4_B5_recoveredLabels L ε k)) k a = 0 := by
  exact (logarithmic_bethe_iff_existing_residual hL hε _ hk).mp
    ((LLFPB4_B5_logBethe_iff_recovered L ε _ k).mpr rfl)

end LiebLiniger.FixedPeriod.Quantum
