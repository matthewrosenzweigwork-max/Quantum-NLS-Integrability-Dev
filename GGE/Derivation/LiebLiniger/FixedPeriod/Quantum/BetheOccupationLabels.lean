import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Ring.Parity
import LiebLiniger.FixedPeriod.Spectral.Localization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Basic.Real.Sign
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The literal logarithmic Bethe branch and its occupation-index shift.
The first proof slice keeps one-based manuscript indices explicit as a.val+1.
No exponentiated Bethe equation or branch choice is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- The branch identity with the actual real sign, for every nonzero separation. -/
theorem arctan_reciprocal_bethe_branch {ε r : ℝ} (he : 0 < ε) (hr : r ≠ 0) :
    Real.arctan (r / ε) + Real.arctan (ε / r) = Real.pi / 2 * Real.sign r := by
  rcases lt_or_gt_of_ne hr with hr | hr
  · have h : Real.arctan (ε / r) = -(Real.pi / 2) - Real.arctan (r / ε) := by
      simpa only [inv_div] using Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hr he)
    rw [h, Real.sign_of_neg hr]
    ring
  · have h : Real.arctan (ε / r) = Real.pi / 2 - Real.arctan (r / ε) := by
      simpa only [inv_div] using Real.arctan_inv_of_pos (div_pos hr he)
    rw [h, Real.sign_of_pos hr]
    ring

/-- Exactly a lower roots and N-1-a upper roots in zero-based Lean indexing. -/
theorem sum_ordered_root_signs {N : ℕ} {k : Fin N → ℝ} (hk : StrictMono k) (a : Fin N) :
    (∑ b ∈ Finset.univ.erase a, Real.sign (k a - k b)) =
      2 * (a.val : ℝ) + 1 - (N : ℝ) := by
  classical
  have hsplit : Finset.univ.erase a = Finset.Iio a ∪ Finset.Ioi a := by
    ext b
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]
    exact ne_iff_lt_or_gt
  have hd : Disjoint (Finset.Iio a) (Finset.Ioi a) := by
    apply Finset.disjoint_left.mpr
    intro b hb hc
    exact (Finset.mem_Iio.mp hb).asymm (Finset.mem_Ioi.mp hc)
  have hlo : (∑ b ∈ Finset.Iio a, Real.sign (k a - k b)) = (a.val : ℝ) := by
    calc
      _ = ∑ _b ∈ Finset.Iio a, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro b hb
        exact Real.sign_of_pos (sub_pos.mpr (hk (Finset.mem_Iio.mp hb)))
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_Iio]
  have hhi : (∑ b ∈ Finset.Ioi a, Real.sign (k a - k b)) =
      -((N - 1 - a.val : ℕ) : ℝ) := by
    calc
      _ = ∑ _b ∈ Finset.Ioi a, (-1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro b hb
        exact Real.sign_of_neg (sub_neg.mpr (hk (Finset.mem_Ioi.mp hb)))
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, Fin.card_Ioi]
  have hnat : (N - 1 - a.val) + a.val + 1 = N := by omega
  have hreal : ((N - 1 - a.val : ℕ) : ℝ) + (a.val : ℝ) + 1 = (N : ℝ) := by
    exact_mod_cast hnat
  rw [hsplit, Finset.sum_union hd, hlo, hhi]
  linarith only [hreal]

/-- The reciprocal identity summed on the actual ordered finite root configuration. -/
theorem arctan_ordered_bethe_sum {N : ℕ} {ε : ℝ} (he : 0 < ε)
    {k : Fin N → ℝ} (hk : StrictMono k) (a : Fin N) :
    (∑ b ∈ Finset.univ.erase a, Real.arctan ((k a - k b) / ε)) +
      (∑ b ∈ Finset.univ.erase a, Real.arctan (ε / (k a - k b))) =
        Real.pi / 2 * (2 * (a.val : ℝ) + 1 - (N : ℝ)) := by
  classical
  calc
    _ = ∑ b ∈ Finset.univ.erase a,
        (Real.arctan ((k a - k b) / ε) + Real.arctan (ε / (k a - k b))) :=
      (Finset.sum_add_distrib).symm
    _ = ∑ b ∈ Finset.univ.erase a, Real.pi / 2 * Real.sign (k a - k b) := by
      apply Finset.sum_congr rfl
      intro b hb
      apply arctan_reciprocal_bethe_branch he
      apply sub_ne_zero.mpr
      intro h
      exact (Finset.mem_erase.mp hb).1 (hk.injective h).symm
    _ = Real.pi / 2 * ∑ b ∈ Finset.univ.erase a, Real.sign (k a - k b) :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [sum_ordered_root_signs hk a]

/-- Source p=(2π/L)(I-a+(N+1)/2), with a_source=a.val+1. -/
def betheOccupationFrequency {N : ℕ} (L : ℝ) (I : Fin N → ℝ) (a : Fin N) : ℝ :=
  (2 * Real.pi / L) * (I a - ((a.val : ℝ) + 1) + ((N : ℝ) + 1) / 2)

/-- Actual row-by-row equivalence of the two real logarithmic branches. -/
theorem logarithmic_bethe_row_iff {N : ℕ} {L ε : ℝ} (hL : 0 < L) (he : 0 < ε)
    (I : Fin N → ℝ) {k : Fin N → ℝ} (hk : StrictMono k) (a : Fin N) :
    (L * k a + 2 * ∑ b ∈ Finset.univ.erase a, Real.arctan ((k a - k b) / ε) =
      2 * Real.pi * I a) ↔
    (L * (k a - betheOccupationFrequency L I a) =
      2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (ε / (k a - k b))) := by
  have hsum := arctan_ordered_bethe_sum he hk a
  have hf : L * betheOccupationFrequency L I a =
      2 * Real.pi * (I a - ((a.val : ℝ) + 1) + ((N : ℝ) + 1) / 2) := by
    unfold betheOccupationFrequency
    field_simp [hL.ne']
  rw [mul_sub, hf]
  constructor <;> intro h <;> nlinarith only [h, hsum]



/-- The dimensionless integer occupation index in the exact source normalization. -/
def betheOccupationIndex {N : ℕ} (I : Fin N → ℝ) (a : Fin N) : ℝ :=
  I a - ((a.val : ℝ) + 1) + ((N : ℝ) + 1) / 2

theorem betheOccupationFrequency_eq_mul_index {N : ℕ} (L : ℝ) (I : Fin N → ℝ) (a : Fin N) :
    betheOccupationFrequency L I a = (2 * Real.pi / L) * betheOccupationIndex I a := rfl

/-- The common integer/half-integer lattice; parity cases are characterized below. -/
def BetheQuantumParity {N : ℕ} (I : Fin N → ℝ) : Prop :=
  ∀ a, ∃ z : ℤ, I a + ((N : ℝ) + 1) / 2 = (z : ℝ)

/-- Literal adjacent gaps of at least one, without excluding N=0 or N=1. -/
def BetheAdjacentGaps {N : ℕ} (I : Fin N → ℝ) : Prop :=
  ∀ a b : Fin N, b.val = a.val + 1 → I a + 1 ≤ I b

/-- Actual inverse conversion from arbitrary integer occupation labels. -/
def betheQuantumOfIntegerLabels {N : ℕ} (m : Fin N → ℤ) (a : Fin N) : ℝ :=
  (m a : ℝ) + (a.val : ℝ) + 1 - ((N : ℝ) + 1) / 2

@[simp] theorem betheOccupationIndex_quantumOfIntegerLabels {N : ℕ}
    (m : Fin N → ℤ) (a : Fin N) :
    betheOccupationIndex (betheQuantumOfIntegerLabels m) a = (m a : ℝ) := by
  unfold betheOccupationIndex betheQuantumOfIntegerLabels
  ring

/-- The parity condition is equivalent to genuinely integer occupation indices. -/
theorem betheQuantumParity_iff_integer_indices {N : ℕ} (I : Fin N → ℝ) :
    BetheQuantumParity I ↔ ∃ m : Fin N → ℤ, ∀ a, betheOccupationIndex I a = (m a : ℝ) := by
  classical
  constructor
  · intro h
    let z : Fin N → ℤ := fun a => Classical.choose (h a)
    have hz (a : Fin N) : I a + ((N : ℝ) + 1) / 2 = (z a : ℝ) :=
      Classical.choose_spec (h a)
    refine ⟨fun a => z a - (a.val : ℤ) - 1, ?_⟩
    intro a
    have ha := hz a
    simp only [betheOccupationIndex, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    linarith only [ha]
  · rintro ⟨m, hm⟩ a
    refine ⟨m a + (a.val : ℤ) + 1, ?_⟩
    have ha := hm a
    dsimp only [betheOccupationIndex] at ha
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
    linarith only [ha]

/-- Removing the one-based rank offset turns adjacent unit gaps into monotonicity. -/
theorem betheOccupationIndex_monotone_iff {N : ℕ} (I : Fin N → ℝ) :
    Monotone (betheOccupationIndex I) ↔ BetheAdjacentGaps I := by
  constructor
  · intro hm a b hab
    have hab' : a ≤ b := by
      change a.val ≤ b.val
      omega
    have hh := hm hab'
    have hc : (b.val : ℝ) = (a.val : ℝ) + 1 := by exact_mod_cast hab
    dsimp only [betheOccupationIndex] at hh
    linarith only [hh, hc]
  · intro hg
    cases N with
    | zero => intro a; exact Fin.elim0 a
    | succ n =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have hh := hg i.castSucc i.succ rfl
      dsimp only [betheOccupationIndex]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linarith only [hh]

/-- Exact discrete label conversion, with nondecreasing occupation indices in both directions. -/
theorem bethe_quantum_labels_iff_integer_occupations {N : ℕ} (I : Fin N → ℝ) :
    BetheQuantumParity I ∧ BetheAdjacentGaps I ↔
      ∃ m : Fin N → ℤ, Monotone m ∧ ∀ a, I a = betheQuantumOfIntegerLabels m a := by
  constructor
  · rintro ⟨hpar, hgap⟩
    obtain ⟨m, hm⟩ := (betheQuantumParity_iff_integer_indices I).mp hpar
    have hmono := (betheOccupationIndex_monotone_iff I).mpr hgap
    refine ⟨m, ?_, ?_⟩
    · intro a b hab
      have hh := hmono hab
      rw [hm a, hm b] at hh
      exact_mod_cast hh
    · intro a
      have hh := hm a
      dsimp only [betheOccupationIndex] at hh
      unfold betheQuantumOfIntegerLabels
      linarith only [hh]
  · rintro ⟨m, hm, hI⟩
    have hindex (a : Fin N) : betheOccupationIndex I a = (m a : ℝ) := by
      rw [show I = betheQuantumOfIntegerLabels m from funext hI]
      exact betheOccupationIndex_quantumOfIntegerLabels m a
    constructor
    · exact (betheQuantumParity_iff_integer_indices I).mpr ⟨m, hindex⟩
    · apply (betheOccupationIndex_monotone_iff I).mp
      intro a b hab
      rw [hindex a, hindex b]
      exact_mod_cast hm hab

/-- Even particle number gives precisely strict half-integer quantum labels. -/
theorem betheQuantumParity_even {N : ℕ} (hN : Even N) (I : Fin N → ℝ) :
    BetheQuantumParity I ↔ ∀ a, ∃ z : ℤ, I a = (z : ℝ) + 1 / 2 := by
  rcases hN with ⟨q, rfl⟩
  have hc : (((q + q : ℕ) : ℝ) + 1) / 2 = (q : ℝ) + 1 / 2 := by
    simp only [Nat.cast_add]
    ring
  constructor
  · intro hp a
    obtain ⟨z, hz⟩ := hp a
    refine ⟨z - (q : ℤ) - 1, ?_⟩
    rw [hc] at hz
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    linarith only [hz]
  · intro hp a
    obtain ⟨z, hz⟩ := hp a
    refine ⟨z + (q : ℤ) + 1, ?_⟩
    rw [hc]
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
    linarith only [hz]

/-- Odd particle number gives precisely integer quantum labels. -/
theorem betheQuantumParity_odd {N : ℕ} (hN : Odd N) (I : Fin N → ℝ) :
    BetheQuantumParity I ↔ ∀ a, ∃ z : ℤ, I a = (z : ℝ) := by
  rcases hN with ⟨q, rfl⟩
  have hc : (((2 * q + 1 : ℕ) : ℝ) + 1) / 2 = (q : ℝ) + 1 := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  constructor
  · intro hp a
    obtain ⟨z, hz⟩ := hp a
    refine ⟨z - (q : ℤ) - 1, ?_⟩
    rw [hc] at hz
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    linarith only [hz]
  · intro hp a
    obtain ⟨z, hz⟩ := hp a
    refine ⟨z + (q : ℤ) + 1, ?_⟩
    rw [hc]
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
    linarith only [hz]

/-- On the quantized lattice, strict increase already forces adjacent unit gaps. -/
theorem betheAdjacentGaps_of_strictMono {N : ℕ} {I : Fin N → ℝ}
    (hp : BetheQuantumParity I) (hI : StrictMono I) : BetheAdjacentGaps I := by
  intro a b hab
  obtain ⟨za, hza⟩ := hp a
  obtain ⟨zb, hzb⟩ := hp b
  have hab' : a < b := by change a.val < b.val; omega
  have hzlt : (za : ℝ) < (zb : ℝ) := by linarith only [hI hab', hza, hzb]
  have hzint : za + 1 ≤ zb := Int.add_one_le_iff.mpr (by exact_mod_cast hzlt)
  have hzreal : (za : ℝ) + 1 ≤ (zb : ℝ) := by exact_mod_cast hzint
  linarith only [hzreal, hza, hzb]

/-- Conversely adjacent unit gaps give the source's strictly ordered quantum numbers. -/
theorem betheAdjacentGaps_strictMono {N : ℕ} {I : Fin N → ℝ}
    (hg : BetheAdjacentGaps I) : StrictMono I := by
  cases N with
  | zero => intro a; exact Fin.elim0 a
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hh := hg i.castSucc i.succ rfl
    linarith only [hh]

/-- Increasing usual quantum numbers correspond exactly to nondecreasing integer occupations. -/
theorem bethe_strict_quantum_labels_iff_integer_occupations {N : ℕ} (I : Fin N → ℝ) :
    BetheQuantumParity I ∧ StrictMono I ↔
      ∃ m : Fin N → ℤ, Monotone m ∧ I = betheQuantumOfIntegerLabels m := by
  constructor
  · rintro ⟨hp, hI⟩
    obtain ⟨m, hm, h⟩ := (bethe_quantum_labels_iff_integer_occupations I).mp
      ⟨hp, betheAdjacentGaps_of_strictMono hp hI⟩
    exact ⟨m, hm, funext h⟩
  · rintro ⟨m, hm, hI⟩
    have hh := (bethe_quantum_labels_iff_integer_occupations I).mpr
      ⟨m, hm, congrFun hI⟩
    exact ⟨hh.1, betheAdjacentGaps_strictMono hh.2⟩


/-- The usual fixed principal logarithmic equation; no exponential branch is substituted. -/
def LogBethe {N : ℕ} (L ε : ℝ) (I k : Fin N → ℝ) : Prop :=
  ∀ a, L * k a + 2 * ∑ b ∈ Finset.univ.erase a, Real.arctan ((k a - k b) / ε) =
    2 * Real.pi * I a

/-- Direct consumption of the existing source Bethe residual, not a duplicate root model. -/
theorem logarithmic_bethe_iff_existing_residual {N : ℕ} {L ε : ℝ}
    (hL : 0 < L) (he : 0 < ε) (I : Fin N → ℝ) {k : Fin N → ℝ} (hk : StrictMono k) :
    LogBethe L ε I k ↔
      ∀ a, LiebLiniger.FixedPeriod.Spectral.betheResidual L ε (betheOccupationFrequency L I) k a = 0 := by
  constructor
  · intro h a
    change L * (k a - betheOccupationFrequency L I a) -
      2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (ε / (k a - k b)) = 0
    exact sub_eq_zero.mpr ((logarithmic_bethe_row_iff hL he I hk a).mp (h a))
  · intro h a
    apply (logarithmic_bethe_row_iff hL he I hk a).mpr
    have ha := h a
    change L * (k a - betheOccupationFrequency L I a) -
      2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (ε / (k a - k b)) = 0 at ha
    exact sub_eq_zero.mp ha

/-- The inverse conversion has exactly the actual free-mode frequency 2πm/L. -/
theorem betheOccupationFrequency_quantumOfIntegerLabels {N : ℕ} (L : ℝ)
    (m : Fin N → ℤ) (a : Fin N) :
    betheOccupationFrequency L (betheQuantumOfIntegerLabels m) a =
      2 * Real.pi * (m a : ℝ) / L := by
  rw [betheOccupationFrequency_eq_mul_index, betheOccupationIndex_quantumOfIntegerLabels]
  ring

/-- Nondecreasing integer labels are nondecreasing physical frequencies for L>0. -/
theorem monotone_bethe_integer_frequencies {N : ℕ} {L : ℝ} (hL : 0 < L)
    {m : Fin N → ℤ} (hm : Monotone m) :
    Monotone (fun a => 2 * Real.pi * (m a : ℝ) / L) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ hL.le
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le)
  exact_mod_cast hm hab

/-- Whole F0-001: usual ordered quantum numbers iff nondecreasing integer occupations,
with the SAME actual Bethe residual and the fixed logarithmic branch. -/
theorem bethe_log_occupation_equiv {N : ℕ} {L ε : ℝ} (hL : 0 < L) (he : 0 < ε)
    (I : Fin N → ℝ) {k : Fin N → ℝ} (hk : StrictMono k) :
    (BetheQuantumParity I ∧ StrictMono I ∧ LogBethe L ε I k) ↔
      ∃ m : Fin N → ℤ, Monotone m ∧ I = betheQuantumOfIntegerLabels m ∧
        ∀ a, LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
          (fun a => 2 * Real.pi * (m a : ℝ) / L) k a = 0 := by
  constructor
  · rintro ⟨hp, hI, hlog⟩
    obtain ⟨m, hm, hquant⟩ := (bethe_strict_quantum_labels_iff_integer_occupations I).mp ⟨hp, hI⟩
    have hf : betheOccupationFrequency L I = fun a => 2 * Real.pi * (m a : ℝ) / L := by
      rw [hquant]
      funext a
      exact betheOccupationFrequency_quantumOfIntegerLabels L m a
    refine ⟨m, hm, hquant, ?_⟩
    have hh := (logarithmic_bethe_iff_existing_residual hL he I hk).mp hlog
    rw [hf] at hh
    exact hh
  · rintro ⟨m, hm, hquant, hroot⟩
    obtain ⟨hp, hI⟩ := (bethe_strict_quantum_labels_iff_integer_occupations I).mpr ⟨m, hm, hquant⟩
    refine ⟨hp, hI, ?_⟩
    apply (logarithmic_bethe_iff_existing_residual hL he I hk).mpr
    have hf : betheOccupationFrequency L I = fun a => 2 * Real.pi * (m a : ℝ) / L := by
      rw [hquant]
      funext a
      exact betheOccupationFrequency_quantumOfIntegerLabels L m a
    rw [hf]
    exact hroot

/-- The empty particle sector imposes no logarithmic row. -/
theorem LogBethe_zero (L ε : ℝ) (I k : Fin 0 → ℝ) : LogBethe L ε I k := by
  intro a
  exact Fin.elim0 a

theorem betheQuantumParity_zero (I : Fin 0 → ℝ) : BetheQuantumParity I := by
  intro a
  exact Fin.elim0 a

/-- One particle has no interaction sum, exactly as the source equation requires. -/
theorem LogBethe_one_iff (L ε : ℝ) (I k : Fin 1 → ℝ) :
    LogBethe L ε I k ↔ L * k 0 = 2 * Real.pi * I 0 := by
  constructor
  · intro h
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
      Finset.sum_empty, mul_zero, add_zero] using h 0
  · intro h a
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
      Finset.sum_empty, mul_zero, add_zero] using h

/-- The one-particle conversion contains no half-integer offset. -/
theorem betheOccupationFrequency_one (L : ℝ) (I : Fin 1 → ℝ) :
    betheOccupationFrequency L I 0 = 2 * Real.pi * I 0 / L := by
  norm_num [betheOccupationFrequency]
  ring

theorem betheQuantumParity_one (I : Fin 1 → ℝ) :
    BetheQuantumParity I ↔ ∀ a, ∃ z : ℤ, I a = (z : ℝ) :=
  betheQuantumParity_odd (show Odd 1 from ⟨0, rfl⟩) I

end LiebLiniger.FixedPeriod.Quantum
