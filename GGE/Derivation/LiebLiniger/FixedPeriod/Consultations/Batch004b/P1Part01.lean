/-
Batch004b P1 statement skeleton, Part 01 of 09 (support-only, not rooted, no node credit).
Pieces: 01, 02, 03, 04, 05, 06, 07, 08, 09, 10, 11, 12, 13, 14, 15
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateATerm
import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateDTerm
import LiebLiniger.FixedPeriod.Quantum.VlaarWholeIdentification
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.Q1017OneBethePhysicalEigen
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

/- B4-0014-01: Q1-014 `transferAOrdinaryFormula` is the `fld:eq:Acoord` order-(s+1) A term -/
-- CORRECTION (reviewer 01-40, piece 01): Pro's title/Parent said "(14.0)"; CONSULT-0014 has no equation (14.0).
-- The source label is `fld:eq:Acoord`. Repo-to-repo bridge: the expected proof is `rfl` (unfold the definition);
-- Proved by `rfl` (Part01 author, B4b Part01).
-- NEW (name proposed)
def LLFPB4_ApositiveTerm (L ε : ℝ) (z : ℂ) (s k : ℕ)
    (φ : (Fin ((s + 1) + k) → ℝ) → ℂ)
    (x : Fin ((s + 1) + k) → ℝ) : ℂ :=
  (ε : ℂ) ^ (s + 1) *
    LiebLiniger.FixedPeriod.Quantum.transferAOrdinaryFormula L z s k φ x

-- NEW (name proposed)
theorem LLFPB4_literal_A_term (L ε : ℝ) (z : ℂ) (s k : ℕ)
    (φ : (Fin ((s + 1) + k) → ℝ) → ℂ)
    (x : Fin ((s + 1) + k) → ℝ) :
  LLFPB4_ApositiveTerm L ε z s k φ x =
    (ε : ℂ) ^ (s + 1) *
    (Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
      ∑ t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1),
        LiebLiniger.FixedPeriod.Quantum.successiveOrdinaryIntervalIntegral (s + 1)
          (LiebLiniger.FixedPeriod.Quantum.transferAInputLower L
            (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
          (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
          (LiebLiniger.FixedPeriod.Quantum.transferASelectedPhaseIntegrand L z φ
            (t.val.orderEmbOfFin t.property).toEmbedding x))
  := by
  rfl



/- B4-0014-02: Polynomial Bethe amplitude in the fixed tuple order -/
-- NEW (name proposed); h equals Complex.I * ε in the source application.
noncomputable def LLFPB4_amp {n : ℕ} (h : ℂ) (K : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
      (K (σ b) - K (σ a) - h)

theorem LLFPB4_amp_expansion {n : ℕ} (h : ℂ) (K : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) :
    LLFPB4_amp h K σ =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
          (K (σ b) - K (σ a) - h)
  := by
  rfl



/- B4-0014-03: Chamber wavefunction and its symmetric sorted representative -/
-- NEW (names proposed); no normalization factor is included.
noncomputable def LLFPB4_chi {n : ℕ} (h : ℂ) (K : Fin n → ℂ)
    (x : Fin n → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), LLFPB4_amp h K σ *
    Complex.exp (Complex.I * ∑ a : Fin n, K (σ a) * (x a : ℂ))

-- CORRECTION (reviewer 01-40 item 9 / reviewer 81-119 item 7, piece 03): the sorted tuple is `x ∘ Tuple.sort x`
-- (Mathlib.Data.Fin.Tuple.Sort) instead of Pro's `List.mergeSort ... |>.getD i 0`. Both are the nondecreasing
-- rearrangement of `x`, so they agree extensionally; this one matches the sorting convention of the
-- Batch003 support module (`Cfg.sortPerm`) and makes pieces 88, 101-103 near-immediate
-- (`Tuple.monotone_sort`, `Tuple.comp_perm_comp_sort_eq_comp_sort`).
noncomputable def LLFPB4_sort {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  x ∘ Tuple.sort x

noncomputable def LLFPB4_wave {n : ℕ} (h : ℂ) (K : Fin n → ℂ)
    (x : Fin n → ℝ) : ℂ :=
  LLFPB4_chi h K (LLFPB4_sort x)

theorem LLFPB4_wave_on_increasing_chamber {n : ℕ} (h : ℂ)
    (K : Fin n → ℂ) (x : Fin n → ℝ) (hx : StrictMono x) :
    LLFPB4_wave h K x =
      ∑ σ : Equiv.Perm (Fin n), LLFPB4_amp h K σ *
        Complex.exp (Complex.I * ∑ a : Fin n, K (σ a) * (x a : ℂ))
  := by
  have hs : Tuple.sort x = Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.2 hx.monotone
  unfold LLFPB4_wave LLFPB4_sort
  rw [hs]
  rfl



/- B4-0014-04: Replacement of one root preserves injectivity -/
-- CORRECTION NOTE (reviewer 01-40, piece 04): Pro's proof hints cite `update_same` / `update_noteq`; in the pinned
-- Mathlib (d13f23b7) the names are `Function.update_self` / `Function.update_of_ne`. No Lean statement changes.
theorem LLFPB4_update_injective {n : ℕ} (K : Fin n → ℂ)
    (j : Fin n) (z : ℂ) (hK : Function.Injective K)
    (hz : z ∉ Set.range K) :
    Function.Injective (Function.update K j z)
  := by
  intro a b hab
  by_cases ha : a = j <;> by_cases hb : b = j
  · rw [ha, hb]
  · exfalso
    rw [ha, Function.update_self, Function.update_of_ne hb] at hab
    exact hz ⟨b, hab.symm⟩
  · exfalso
    rw [hb, Function.update_self, Function.update_of_ne ha] at hab
    exact hz ⟨a, hab⟩
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hK hab



/- B4-0014-05: Vandermonde ratio for a fixed-position replacement -/
-- NEW (name proposed); this is V(K), with the original tuple positions.
noncomputable def LLFPB4_vandermonde {n : ℕ} (K : Fin n → ℂ) : ℂ :=
  ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
    (K b - K a)

/-- Auxiliary (piece 05): split the pair product at the distinguished index `j`. -/
theorem LLFPB4_aux_split_at {n : ℕ} (j : Fin n) (F : Fin n → Fin n → ℂ) :
    ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b), F a b =
      (∏ a ∈ Finset.univ.erase j, (if a < j then F a j else F j a)) *
        ∏ a ∈ Finset.univ.erase j, ∏ b ∈ Finset.univ.erase j,
          (if a < b then F a b else 1) := by
  simp only [Finset.prod_filter]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h1 : ∏ b : Fin n, (if j < b then F j b else 1) =
      ∏ b ∈ Finset.univ.erase j, (if j < b then F j b else 1) :=
    (Finset.prod_erase Finset.univ (by simp)).symm
  have h2 : ∀ a ∈ Finset.univ.erase j, ∏ b : Fin n, (if a < b then F a b else 1) =
      (if a < j then F a j else 1) *
        ∏ b ∈ Finset.univ.erase j, (if a < b then F a b else 1) := fun a _ =>
    (Finset.mul_prod_erase Finset.univ (fun b => if a < b then F a b else 1)
      (Finset.mem_univ j)).symm
  rw [h1, Finset.prod_congr rfl h2, Finset.prod_mul_distrib, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun a ha => ?_
  have hne : a ≠ j := (Finset.mem_erase.1 ha).1
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

theorem LLFPB4_vandermonde_replacement_ratio {n : ℕ}
    (K : Fin n → ℂ) (j : Fin n) (z : ℂ)
    (hK : Function.Injective K) (hz : z ∉ Set.range K) :
    LLFPB4_vandermonde K /
        LLFPB4_vandermonde (Function.update K j z) =
      ∏ a ∈ Finset.univ.erase j, (K j - K a) / (z - K a)
  := by
  have hK' : Function.Injective (Function.update K j z) :=
    LLFPB4_update_injective K j z hK hz
  have hV' : LLFPB4_vandermonde (Function.update K j z) ≠ 0 := by
    unfold LLFPB4_vandermonde
    refine Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b hb => ?_
    exact sub_ne_zero.2 fun h => (ne_of_gt (Finset.mem_filter.1 hb).2) (hK' h)
  have hz' : ∀ a ∈ Finset.univ.erase j, z - K a ≠ 0 := fun a _ =>
    sub_ne_zero.2 fun h => hz ⟨a, h.symm⟩
  have hD : ∏ a ∈ Finset.univ.erase j, (z - K a) ≠ 0 := Finset.prod_ne_zero_iff.2 hz'
  rw [Finset.prod_div_distrib, div_eq_div_iff hV' hD]
  unfold LLFPB4_vandermonde
  rw [LLFPB4_aux_split_at j (fun a b => K b - K a),
    LLFPB4_aux_split_at j (fun a b => Function.update K j z b - Function.update K j z a)]
  have hR : ∏ a ∈ Finset.univ.erase j, ∏ b ∈ Finset.univ.erase j,
      (if a < b then Function.update K j z b - Function.update K j z a else 1) =
      ∏ a ∈ Finset.univ.erase j, ∏ b ∈ Finset.univ.erase j, (if a < b then K b - K a else 1) := by
    refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun b hb => ?_
    rw [Function.update_of_ne (Finset.mem_erase.1 ha).1, Function.update_of_ne (Finset.mem_erase.1 hb).1]
  rw [hR]
  have hw : ∏ a ∈ Finset.univ.erase j, ((if a < j then K j - K a else K a - K j) * (z - K a)) =
      ∏ a ∈ Finset.univ.erase j, ((if a < j then
        Function.update K j z j - Function.update K j z a else
        Function.update K j z a - Function.update K j z j) * (K j - K a)) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    have hne : a ≠ j := (Finset.mem_erase.1 ha).1
    rw [Function.update_of_ne hne, Function.update_self]
    split_ifs
    · ring
    · ring
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hw
  linear_combination (∏ a ∈ Finset.univ.erase j, ∏ b ∈ Finset.univ.erase j,
    (if a < b then K b - K a else 1)) * hw



/- B4-0014-06: Nonvanishing of the spectral denominator -/
-- NEW (name proposed); this D_K is a scalar polynomial, not the D operator.
noncomputable def LLFPB4_denominator {n : ℕ} (K : Fin n → ℂ)
    (z : ℂ) : ℂ :=
  ∏ a : Fin n, (z - K a)

theorem LLFPB4_denominator_ne_zero {n : ℕ} (K : Fin n → ℂ)
    (z : ℂ) (hz : z ∉ Set.range K) :
    LLFPB4_denominator K z ≠ 0
  := by
  unfold LLFPB4_denominator
  exact Finset.prod_ne_zero_iff.2 fun a _ => sub_ne_zero.2 fun h => hz ⟨a, h.symm⟩



/- B4-0014-07: Clearing the wanted rational coefficient -/
theorem LLFPB4_clear_wanted {n : ℕ} (K : Fin n → ℂ) (z h : ℂ)
    (hz : z ∉ Set.range K) :
    LLFPB4_denominator K z *
        (∏ a : Fin n, (1 + h / (z - K a))) =
      ∏ a : Fin n, (z - K a + h)
  := by
  unfold LLFPB4_denominator
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have ha : z - K a ≠ 0 := sub_ne_zero.2 fun h => hz ⟨a, h.symm⟩
  field_simp



/- B4-0014-08: Clearing one unwanted rational coefficient -/
theorem LLFPB4_clear_unwanted {n : ℕ} (K : Fin n → ℂ)
    (j : Fin n) (z h : ℂ) (hK : Function.Injective K)
    (hz : z ∉ Set.range K) :
    LLFPB4_denominator K z *
      ((-h / (z - K j)) *
        (∏ a ∈ Finset.univ.erase j,
          (1 + h / (K j - K a))) *
        (∏ a ∈ Finset.univ.erase j,
          (K j - K a) / (z - K a))) =
      -h * ∏ a ∈ Finset.univ.erase j, (K j - K a + h)
  := by
  unfold LLFPB4_denominator
  have hj : z - K j ≠ 0 := sub_ne_zero.2 fun h => hz ⟨j, h.symm⟩
  have hne : ∀ a ∈ Finset.univ.erase j, K j - K a ≠ 0 := fun a ha =>
    sub_ne_zero.2 fun h => (Finset.mem_erase.1 ha).1 (hK h).symm
  have hz' : ∀ a ∈ Finset.univ.erase j, z - K a ≠ 0 := fun a _ =>
    sub_ne_zero.2 fun h => hz ⟨a, h.symm⟩
  have h1 : (∏ a ∈ Finset.univ.erase j, (z - K a)) *
      (∏ a ∈ Finset.univ.erase j, (K j - K a) / (z - K a)) =
      ∏ a ∈ Finset.univ.erase j, (K j - K a) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    have := hz' a ha
    field_simp
  have h2 : (∏ a ∈ Finset.univ.erase j, (K j - K a)) *
      (∏ a ∈ Finset.univ.erase j, (1 + h / (K j - K a))) =
      ∏ a ∈ Finset.univ.erase j, (K j - K a + h) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    have := hne a ha
    field_simp
  have h0 : (z - K j) * (-h / (z - K j)) = -h := by field_simp
  rw [← Finset.mul_prod_erase Finset.univ (fun a => z - K a) (Finset.mem_univ j)]
  calc _
      = ((z - K j) * (-h / (z - K j))) *
          ((∏ a ∈ Finset.univ.erase j, (z - K a)) *
            (∏ a ∈ Finset.univ.erase j, (K j - K a) / (z - K a))) *
          (∏ a ∈ Finset.univ.erase j, (1 + h / (K j - K a))) := by ring
    _ = -h * ((∏ a ∈ Finset.univ.erase j, (K j - K a)) *
          (∏ a ∈ Finset.univ.erase j, (1 + h / (K j - K a)))) := by rw [h0, h1]; ring
    _ = _ := by rw [h2]



/- B4-0014-09: Sign of an explicit adjacent transposition -/
-- NEW (name proposed); swap adjacent INPUT POSITIONS, not root values.
def LLFPB4_adjacentSwap {n : ℕ} (p : Fin n) (hp : p.val + 1 < n) :
    Equiv.Perm (Fin n) :=
  Equiv.swap p ⟨p.val + 1, hp⟩

theorem LLFPB4_adjacentSwap_sign {n : ℕ} (p : Fin n)
    (hp : p.val + 1 < n) :
    (Equiv.Perm.sign (LLFPB4_adjacentSwap p hp) : ℤ) = -1
  := by
  unfold LLFPB4_adjacentSwap
  have hne : p ≠ (⟨p.val + 1, hp⟩ : Fin n) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  rw [Equiv.Perm.sign_swap hne]
  simp



/- B4-0014-10: Adjacent root amplitudes have a common external factor -/
-- RECONCILE Consultations/Batch003/EndpointConfigStatements (statement-only, open): adjacent_swap_coeff (generic CommRing, chamberCoeff; same content).
-- NEW (name proposed). H is a polynomial: no local factor is divided out.
noncomputable def LLFPB4_externalAmp {n : ℕ} (h : ℂ) (K : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) (p : Fin n) (hp : p.val + 1 < n) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ a : Fin n,
      ∏ b ∈ Finset.univ.filter (fun b : Fin n =>
        a < b ∧ ¬ (a = p ∧ b = (⟨p.val + 1, hp⟩ : Fin n))),
        (K (σ b) - K (σ a) - h)

/-- Auxiliary (piece 10): iterated finite product as a product over pairs. -/
theorem LLFPB4_aux_prod_pairs {n : ℕ} (g : Fin n → Fin n → ℂ) :
    ∏ a : Fin n, ∏ b : Fin n, g a b = ∏ x : Fin n × Fin n, g x.1 x.2 :=
  (Fintype.prod_prod_type (fun x : Fin n × Fin n => g x.1 x.2)).symm

/-- Auxiliary (piece 10): the adjacent pair `(p, p+1)` is the only pair removed by `externalAmp`. -/
theorem LLFPB4_aux_pairs_prod {n : ℕ} (p : Fin n) (hp : p.val + 1 < n)
    (f : Fin n → Fin n → ℂ) :
    ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b), f a b =
      f p ⟨p.val + 1, hp⟩ *
        ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n =>
          a < b ∧ ¬ (a = p ∧ b = (⟨p.val + 1, hp⟩ : Fin n))), f a b := by
  have hpq : p < (⟨p.val + 1, hp⟩ : Fin n) := by simp [Fin.lt_def]
  simp only [Finset.prod_filter]
  rw [LLFPB4_aux_prod_pairs, LLFPB4_aux_prod_pairs]
  have hpt : ∀ x : Fin n × Fin n, (if x.1 < x.2 then f x.1 x.2 else 1) =
      (if x = (p, (⟨p.val + 1, hp⟩ : Fin n)) then f x.1 x.2 else 1) *
      (if x.1 < x.2 ∧ ¬ (x.1 = p ∧ x.2 = (⟨p.val + 1, hp⟩ : Fin n)) then f x.1 x.2 else 1) := by
    intro x
    by_cases hx : x = (p, (⟨p.val + 1, hp⟩ : Fin n))
    · have h1 : x.1 = p := by rw [hx]
      have h2 : x.2 = (⟨p.val + 1, hp⟩ : Fin n) := by rw [hx]
      simp [hx, hpq]
    · by_cases hx2 : x.1 = p ∧ x.2 = (⟨p.val + 1, hp⟩ : Fin n)
      · exact absurd (Prod.ext hx2.1 hx2.2) hx
      · simp [hx, hx2]
  rw [Finset.prod_congr rfl (fun x _ => hpt x), Finset.prod_mul_distrib]
  simp

/-- Auxiliary (piece 10): swapping the adjacent positions preserves the remaining pairs. -/
theorem LLFPB4_aux_pairs_swap {n : ℕ} (p : Fin n) (hp : p.val + 1 < n)
    (F : Fin n → Fin n → ℂ) :
    ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n =>
        a < b ∧ ¬ (a = p ∧ b = (⟨p.val + 1, hp⟩ : Fin n))),
      F (Equiv.swap p ⟨p.val + 1, hp⟩ a) (Equiv.swap p ⟨p.val + 1, hp⟩ b) =
    ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n =>
        a < b ∧ ¬ (a = p ∧ b = (⟨p.val + 1, hp⟩ : Fin n))), F a b := by
  simp only [Finset.prod_filter]
  rw [LLFPB4_aux_prod_pairs, LLFPB4_aux_prod_pairs]
  refine Fintype.prod_equiv (Equiv.prodCongr (Equiv.swap p ⟨p.val + 1, hp⟩)
    (Equiv.swap p ⟨p.val + 1, hp⟩)) _ _ (fun x => ?_)
  obtain ⟨a, b⟩ := x
  have key : (a < b ∧ ¬ (a = p ∧ b = (⟨p.val + 1, hp⟩ : Fin n))) ↔
      (Equiv.swap p ⟨p.val + 1, hp⟩ a < Equiv.swap p ⟨p.val + 1, hp⟩ b ∧
        ¬ (Equiv.swap p ⟨p.val + 1, hp⟩ a = p ∧
          Equiv.swap p ⟨p.val + 1, hp⟩ b = (⟨p.val + 1, hp⟩ : Fin n))) := by
    have hqv : (⟨p.val + 1, hp⟩ : Fin n).val = p.val + 1 := rfl
    simp only [Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff]
    split_ifs <;> omega
  simp only [Equiv.prodCongr_apply, Prod.map_apply]
  by_cases h : (a < b ∧ ¬ (a = p ∧ b = (⟨p.val + 1, hp⟩ : Fin n)))
  · simp [h, key.1 h]
  · have h2 : ¬ (Equiv.swap p ⟨p.val + 1, hp⟩ a < Equiv.swap p ⟨p.val + 1, hp⟩ b ∧
        ¬ (Equiv.swap p ⟨p.val + 1, hp⟩ a = p ∧
          Equiv.swap p ⟨p.val + 1, hp⟩ b = (⟨p.val + 1, hp⟩ : Fin n))) := fun h' => h (key.2 h')
    simp only [h, h2, ↓reduceIte]

theorem LLFPB4_adjacent_common_factor {n : ℕ} (h : ℂ)
    (K : Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (p : Fin n) (hp : p.val + 1 < n) :
    let q : Fin n := ⟨p.val + 1, hp⟩
    let H := LLFPB4_externalAmp h K σ p hp
    LLFPB4_amp h K σ = (K (σ q) - K (σ p) - h) * H ∧
    LLFPB4_amp h K ((LLFPB4_adjacentSwap p hp).trans σ) =
      (K (σ q) - K (σ p) + h) * H
  := by
  intro q H
  have hs : ((Equiv.Perm.sign ((LLFPB4_adjacentSwap p hp).trans σ) : ℤ) : ℂ) =
      -((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    rw [Equiv.Perm.sign_trans, Units.val_mul, Int.cast_mul, mul_comm]
    have := LLFPB4_adjacentSwap_sign p hp
    rw [this]
    simp
  constructor
  · unfold LLFPB4_amp
    rw [LLFPB4_aux_pairs_prod p hp (fun a b => K (σ b) - K (σ a) - h)]
    simp only [H, q, LLFPB4_externalAmp]
    ring
  · unfold LLFPB4_amp
    rw [hs, LLFPB4_aux_pairs_prod p hp (fun a b => K (((LLFPB4_adjacentSwap p hp).trans σ) b) -
      K (((LLFPB4_adjacentSwap p hp).trans σ) a) - h)]
    have e := LLFPB4_aux_pairs_swap p hp (fun a b => K (σ b) - K (σ a) - h)
    have hsw : ∀ a, ((LLFPB4_adjacentSwap p hp).trans σ) a =
        σ (Equiv.swap p ⟨p.val + 1, hp⟩ a) := fun a => rfl
    simp only [hsw]
    rw [e]
    simp only [H, q, LLFPB4_externalAmp, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring



/- B4-0014-11: The six local polynomial coefficients sum to zero -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): six_term_cancel (identical ring identity, already proved there).
theorem LLFPB4_six_scalar_cancellation (a b z h H : ℂ) :
    h * (z - b) * ((b - a - h) * H) +
    (-h) * (z - a) * ((b - a - h) * H) +
    (-h ^ 2) * ((b - a - h) * H) +
    h * (z - a) * ((b - a + h) * H) +
    (-h) * (z - b) * ((b - a + h) * H) +
    (-h ^ 2) * ((b - a + h) * H) = 0
  := by
  ring



/- B4-0014-12: Integrability of a complex plane wave on a finite box -/
-- NEW (name proposed)
theorem LLFPB4_planeWave_integrable_box {r : ℕ}
    (c : Fin r → ℂ) (u v : Fin r → ℝ) :
  MeasureTheory.Integrable
    (fun y : Fin r → ℝ => Complex.exp
      (Complex.I * ∑ j : Fin r, c j * (y j : ℂ)))
    (MeasureTheory.Measure.pi fun j : Fin r =>
      (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (u j) (v j)))
  := by
  have hfun : (fun y : Fin r → ℝ => Complex.exp
      (Complex.I * ∑ j : Fin r, c j * (y j : ℂ))) =
      fun y : Fin r → ℝ => ∏ j : Fin r, Complex.exp (Complex.I * (c j * (y j : ℂ))) := by
    funext y
    rw [Finset.mul_sum, Complex.exp_sum]
  rw [hfun]
  refine MeasureTheory.Integrable.fintype_prod (f := fun (j : Fin r) (t : ℝ) =>
    Complex.exp (Complex.I * (c j * (t : ℂ)))) (fun j => ?_)
  exact (Continuous.integrableOn_Icc (by fun_prop))



/- B4-0014-13: Exact epsilon-to-h coefficient conversion -/
-- NEW (name proposed)
theorem LLFPB4_epsilon_to_h (ε : ℝ) (a z : ℂ) (haz : a ≠ z) :
  (ε : ℂ) / (Complex.I * (a-z)) =
    (Complex.I * (ε : ℂ)) / (z-a)
  := by
  have h1 : Complex.I * (a - z) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 haz)
  have h2 : z - a ≠ 0 := sub_ne_zero.2 (Ne.symm haz)
  rw [div_eq_div_iff h1 h2]
  linear_combination ((ε : ℂ) * (z - a)) * Complex.I_sq



/- B4-0014-14: One interval produces its signed endpoint difference -/
-- CORRECTION NOTE (reviewer 01-40, piece 14): proof hint, no statement change: `integral_exp_mul_complex`
-- (Mathlib.Analysis.SpecialFunctions.Integrals.Basic, `{c : ℂ} (hc : c ≠ 0)`) should make this piece S.
-- NEW (name proposed)
theorem LLFPB4_interval_endpoint (ε u v : ℝ) (a z : ℂ)
    (haz : a ≠ z) :
  (ε : ℂ) * (∫ y in u..v,
      Complex.exp (Complex.I * (a-z) * (y : ℂ))) =
    (Complex.I * (ε : ℂ)) / (z-a) *
      (Complex.exp (Complex.I * (a-z) * (v : ℂ)) -
       Complex.exp (Complex.I * (a-z) * (u : ℂ)))
  := by
  have h1 : Complex.I * (a - z) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 haz)
  rw [integral_exp_mul_complex h1]
  calc (ε : ℂ) * ((Complex.exp (Complex.I * (a - z) * (v : ℂ)) -
        Complex.exp (Complex.I * (a - z) * (u : ℂ))) / (Complex.I * (a - z)))
      = (ε : ℂ) / (Complex.I * (a - z)) *
        (Complex.exp (Complex.I * (a - z) * (v : ℂ)) -
          Complex.exp (Complex.I * (a - z) * (u : ℂ))) := by ring
    _ = _ := by rw [LLFPB4_epsilon_to_h ε a z haz]



/- B4-0014-15: Product integration of separated plane waves -/
-- NEW (name proposed)
theorem LLFPB4_box_exponential_product {r : ℕ}
    (ε : ℝ) (z : ℂ) (a : Fin r → ℂ) (u v : Fin r → ℝ)
    (huv : ∀ j, u j ≤ v j) (haz : ∀ j, a j ≠ z) :
  (ε : ℂ)^r *
    (∫ y : Fin r → ℝ,
      (∏ j : Fin r, Complex.exp (Complex.I * (a j-z) * (y j : ℂ)))
      ∂(MeasureTheory.Measure.pi fun j : Fin r =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
          (Set.Icc (u j) (v j)))) =
    ∏ j : Fin r,
      ((Complex.I * (ε : ℂ))/(z-a j) *
        (Complex.exp (Complex.I*(a j-z)*(v j : ℂ)) -
         Complex.exp (Complex.I*(a j-z)*(u j : ℂ))))
  := by
  have key : ∫ y : Fin r → ℝ, (∏ j : Fin r, Complex.exp (Complex.I * (a j - z) * (y j : ℂ)))
      ∂(MeasureTheory.Measure.pi fun j : Fin r =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (u j) (v j))) =
      ∏ j : Fin r, ∫ t : ℝ, Complex.exp (Complex.I * (a j - z) * (t : ℂ))
        ∂((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (u j) (v j))) :=
    MeasureTheory.integral_fintype_prod_eq_prod (𝕜 := ℂ)
      (fun (j : Fin r) (t : ℝ) => Complex.exp (Complex.I * (a j - z) * (t : ℂ)))
  rw [key]
  have hε : (ε : ℂ) ^ r = ∏ _j : Fin r, (ε : ℂ) := by simp
  rw [hε, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (huv j)]
  exact LLFPB4_interval_endpoint ε (u j) (v j) (a j) z (haz j)

end LiebLiniger.FixedPeriod.Quantum
