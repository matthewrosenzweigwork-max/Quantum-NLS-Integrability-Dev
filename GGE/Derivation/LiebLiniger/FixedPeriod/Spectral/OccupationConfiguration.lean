import LiebLiniger.FixedPeriod.Occupations
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The exact finite occupation configuration and its sorted integer modes.
No mode or hierarchy cutoff is imposed. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Spectral

open scoped BigOperators

/-- The literal floor occupations, with finite support proved from physical
mass summability. The all-real epsilon formula includes the vacuum. -/
def occupationConfiguration (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (ε : ℝ) : ℤ →₀ ℕ :=
  Finsupp.ofSupportFinite (occupation ε E) (occupation_finite_support_all E hE hs ε)

@[simp] lemma occupationConfiguration_apply (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (ε : ℝ) (m : ℤ) :
    occupationConfiguration E hE hs ε m = occupation ε E m := rfl

def configurationModes (n : ℤ →₀ ℕ) : List ℤ := n.toMultiset.sort (· ≤ ·)

def configurationSize (n : ℤ →₀ ℕ) : ℕ := (configurationModes n).length

def configurationMode (n : ℤ →₀ ℕ) : Fin (configurationSize n) → ℤ :=
  (configurationModes n).get

def configurationLabels (L : ℝ) (n : ℤ →₀ ℕ) (a : Fin (configurationSize n)) : ℝ :=
  2 * Real.pi * (configurationMode n a : ℝ) / L

lemma configurationMode_monotone (n : ℤ →₀ ℕ) : Monotone (configurationMode n) := by
  exact (List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort n.toMultiset (· ≤ ·))).monotone_get

lemma configurationLabels_monotone (L : ℝ) (hL : 0 < L) (n : ℤ →₀ ℕ) :
    Monotone (configurationLabels L n) := by
  intro a b hab
  have hm : (configurationMode n a : ℝ) ≤ (configurationMode n b : ℝ) := by
    exact_mod_cast configurationMode_monotone n hab
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity)) hL.le

lemma configurationMode_mem_support (n : ℤ →₀ ℕ) (a : Fin (configurationSize n)) :
    configurationMode n a ∈ n.support := by
  apply (Finsupp.mem_toMultiset n _).mp
  apply (Multiset.mem_sort (r := (· ≤ ·))).mp
  exact List.get_mem _ _

lemma configurationSize_eq (n : ℤ →₀ ℕ) :
    configurationSize n = ∑ m ∈ n.support, n m := by
  simp only [configurationSize, configurationModes, Multiset.length_sort,
    Finsupp.card_toMultiset, Finsupp.sum, Function.id_def]

/-- Exact multiplicity-weighted finite sums for the common sorted enumeration. -/
theorem configuration_sum (n : ℤ →₀ ℕ) (F : ℤ → ℝ) :
    (∑ a : Fin (configurationSize n), F (configurationMode n a)) =
      ∑ m ∈ n.support, (n m : ℝ) * F m := by
  calc
    (∑ a : Fin (configurationSize n), F (configurationMode n a)) =
        (List.ofFn (fun a : Fin (configurationSize n) => F (configurationMode n a))).sum :=
      (Fin.sum_ofFn _).symm
    _ = ((configurationModes n).map F).sum := by
      change (List.ofFn (fun a : Fin (configurationModes n).length =>
        F ((configurationModes n).get a))).sum = _
      rw [List.ofFn_comp', List.ofFn_get]
    _ = (n.toMultiset.map F).sum := by
      change (((configurationModes n : List ℤ) : Multiset ℤ).map F).sum = _
      rw [configurationModes, Multiset.sort_eq]
    _ = ∑ m ∈ n.support, (n m : ℝ) * F m := by
      simpa only [Finsupp.toFinset_toMultiset, Finsupp.count_toMultiset, nsmul_eq_mul] using
        Finset.sum_multiset_map_count n.toMultiset F

/-- Exact block multiplicities in the common sorted enumeration. -/
theorem configurationMode_count (n : ℤ →₀ ℕ) (m : ℤ) :
    (Finset.univ.filter (fun a : Fin (configurationSize n) => configurationMode n a = m)).card =
      n m := by
  have hs : (∑ k ∈ n.support, (n k : ℝ) * (if k = m then (1 : ℝ) else 0)) = (n m : ℝ) := by
    calc
      _ = (n m : ℝ) * (if m = m then (1 : ℝ) else 0) := by
        apply Finset.sum_eq_single m
        · intro k hk hkm
          rw [if_neg hkm, mul_zero]
        · intro hm
          rw [Finsupp.notMem_support_iff.mp hm, Nat.cast_zero, zero_mul]
      _ = (n m : ℝ) := by rw [if_pos rfl, mul_one]
  have hh := (configuration_sum n (fun k : ℤ => if k = m then (1 : ℝ) else 0)).trans hs
  simp only [Finset.sum_boole] at hh
  exact_mod_cast hh

lemma configurationLabels_eq_frequency_iff (L : ℝ) (hL : 0 < L) (n : ℤ →₀ ℕ)
    (a : Fin (configurationSize n)) (m : ℤ) :
    configurationLabels L n a = 2 * Real.pi * (m : ℝ) / L ↔ configurationMode n a = m := by
  constructor
  · intro h
    have heq : 2 * Real.pi * (configurationMode n a : ℝ) = 2 * Real.pi * (m : ℝ) :=
      (div_left_inj' hL.ne').mp h
    have hcast : (configurationMode n a : ℝ) = (m : ℝ) :=
      mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) heq
    exact_mod_cast hcast
  · intro h
    change 2 * Real.pi * (configurationMode n a : ℝ) / L = _
    rw [h]

lemma occupationConfigurationSize_eq_particleNumber (E : ℤ → ℝ)
    (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (ε : ℝ) :
    configurationSize (occupationConfiguration E hE hs ε) = particleNumber E hE hs ε := by
  rw [configurationSize_eq]
  rfl

/-- The actual sorted particle mass is the floor occupation mass, hence at
most the physical mass for every positive epsilon. -/
theorem occupationConfiguration_mass_le (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) {ε : ℝ} (hε : 0 < ε) :
    ε * (configurationSize (occupationConfiguration E hE hs ε) : ℝ) ≤ ∑' m : ℤ, E m := by
  rw [occupationConfigurationSize_eq_particleNumber]
  exact occupationMass_le E hE hs hε

/-- Every finite sorted-label moment is exactly its occupation-weighted sum. -/
theorem occupationConfiguration_sum (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (ε : ℝ) (F : ℤ → ℝ) :
    (∑ a : Fin (configurationSize (occupationConfiguration E hE hs ε)),
      F (configurationMode (occupationConfiguration E hE hs ε) a)) =
      ∑' m : ℤ, (occupation ε E m : ℝ) * F m := by
  rw [configuration_sum]
  symm
  apply tsum_eq_sum
  intro m hm
  have hz : occupation ε E m = 0 := by
    have hn : occupationConfiguration E hE hs ε m = 0 := Finsupp.notMem_support_iff.mp hm
    exact hn
  rw [hz, Nat.cast_zero, zero_mul]

/-- The actual finite sorted-label energy is bounded by the physical label
energy; no uniform energy hypothesis is added to the particle construction. -/
theorem occupationConfiguration_energy_le (L : ℝ) (E : ℤ → ℝ)
    (hE : ∀ m, 0 ≤ E m) (hs : Summable E)
    (hH : Summable (fun m : ℤ => (2 * Real.pi * (m : ℝ) / L) ^ 2 * E m))
    {ε : ℝ} (hε : 0 < ε) :
    ε * ∑ a : Fin (configurationSize (occupationConfiguration E hE hs ε)),
      (configurationLabels L (occupationConfiguration E hE hs ε) a) ^ 2 ≤
      ∑' m : ℤ, (2 * Real.pi * (m : ℝ) / L) ^ 2 * E m := by
  have hn : Summable (fun m : ℤ => (occupation ε E m : ℝ) *
      (2 * Real.pi * (m : ℝ) / L) ^ 2) := by
    apply summable_of_hasFiniteSupport
    apply (occupation_finite_support_all E hE hs ε).subset
    intro m hm
    intro hz
    apply hm
    change (occupation ε E m : ℝ) * (2 * Real.pi * (m : ℝ) / L) ^ 2 = 0
    rw [hz, Nat.cast_zero, zero_mul]
  change ε * ∑ a : Fin (configurationSize (occupationConfiguration E hE hs ε)),
    (2 * Real.pi * (configurationMode (occupationConfiguration E hE hs ε) a : ℝ) / L) ^ 2 ≤ _
  rw [occupationConfiguration_sum E hE hs ε
    (fun m : ℤ => (2 * Real.pi * (m : ℝ) / L) ^ 2), ← hn.tsum_mul_left ε]
  apply (hn.mul_left ε).tsum_le_tsum _ hH
  intro m
  calc
    ε * ((occupation ε E m : ℝ) * (2 * Real.pi * (m : ℝ) / L) ^ 2) =
        (2 * Real.pi * (m : ℝ) / L) ^ 2 * (ε * (occupation ε E m : ℝ)) := by ring
    _ ≤ (2 * Real.pi * (m : ℝ) / L) ^ 2 * E m :=
      mul_le_mul_of_nonneg_left (scaled_floor_bounds (hE m) hε).2.1 (sq_nonneg _)

end LiebLiniger.FixedPeriod.Spectral
