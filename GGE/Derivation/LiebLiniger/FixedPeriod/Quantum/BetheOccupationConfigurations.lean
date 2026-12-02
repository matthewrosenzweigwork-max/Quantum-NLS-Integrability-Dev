import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Spectral.OccupationConfiguration
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Sum

/-! Exact finite occupation indexing, using the checked common sorted enumeration.
Each tuple is nondecreasing; its inverse counts every occurrence, including repeated
zero and negative modes. No physical Bethe basis or spectral completeness is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Spectral

/-- Finite occupation configurations of the actual particle number N. -/
abbrev FixedOccupationConfig (N : ℕ) :=
  {n : ℤ →₀ ℕ // configurationSize n = N}

/-- Nondecreasing integer labels, with repeated labels retained. -/
abbrev SortedOccupationModes (N : ℕ) :=
  {m : Fin N → ℤ // Monotone m}

/-- The subtype particle number is exactly the sum of all multiplicities. -/
theorem fixedOccupationConfig_mass {N : ℕ} (n : FixedOccupationConfig N) :
    (∑ m ∈ n.val.support, n.val m) = N :=
  (configurationSize_eq n.val).symm.trans n.property

/-- Recover literal mode multiplicities from the finite tuple. -/
def occupationsOfModes {N : ℕ} (m : Fin N → ℤ) : ℤ →₀ ℕ :=
  ((List.ofFn m : List ℤ) : Multiset ℤ).toFinsupp

@[simp] theorem occupationsOfModes_apply {N : ℕ} (m : Fin N → ℤ) (j : ℤ) :
    occupationsOfModes m j = ((List.ofFn m : List ℤ) : Multiset ℤ).count j := rfl

@[simp] theorem configurationSize_occupationsOfModes {N : ℕ} (m : Fin N → ℤ) :
    configurationSize (occupationsOfModes m) = N := by
  simp only [configurationSize, configurationModes, occupationsOfModes,
    Multiset.toFinsupp_toMultiset, Multiset.length_sort, Multiset.coe_card, List.length_ofFn]

/-- Sorting the counted multiset reconstructs an already nondecreasing tuple. -/
theorem configurationModes_occupationsOfModes {N : ℕ} {m : Fin N → ℤ} (hm : Monotone m) :
    configurationModes (occupationsOfModes m) = List.ofFn m := by
  unfold configurationModes occupationsOfModes
  rw [Multiset.toFinsupp_toMultiset, Multiset.coe_sort]
  exact List.mergeSort_eq_self (· ≤ ·) (List.sortedLE_ofFn_iff.mpr hm).pairwise

/-- The actual checked sorted enumeration, transported only across its length equality. -/
def fixedConfigurationModes {N : ℕ} (n : FixedOccupationConfig N) : SortedOccupationModes N :=
  ⟨fun a => configurationMode n.val (Fin.cast n.property.symm a), by
    intro a b hab
    apply configurationMode_monotone n.val
    change a.val ≤ b.val
    exact hab⟩

/-- The finite tuple lists exactly the checked configurationModes, with no permutation choice. -/
theorem ofFn_fixedConfigurationModes {N : ℕ} (n : FixedOccupationConfig N) :
    List.ofFn (fixedConfigurationModes n).val = configurationModes n.val := by
  rcases n with ⟨n, rfl⟩
  change List.ofFn (configurationModes n).get = configurationModes n
  exact List.ofFn_get _

/-- A nondecreasing tuple gives its finite occurrence-count configuration. -/
def sortedModesConfiguration {N : ℕ} (m : SortedOccupationModes N) : FixedOccupationConfig N :=
  ⟨occupationsOfModes m.val, configurationSize_occupationsOfModes m.val⟩

@[simp] theorem sortedModesConfiguration_fixedConfigurationModes {N : ℕ}
    (n : FixedOccupationConfig N) : sortedModesConfiguration (fixedConfigurationModes n) = n := by
  apply Subtype.ext
  change ((List.ofFn (fixedConfigurationModes n).val : List ℤ) : Multiset ℤ).toFinsupp = n.val
  rw [ofFn_fixedConfigurationModes, configurationModes, Multiset.sort_eq,
    Finsupp.toMultiset_toFinsupp]

@[simp] theorem fixedConfigurationModes_sortedModesConfiguration {N : ℕ}
    (m : SortedOccupationModes N) : fixedConfigurationModes (sortedModesConfiguration m) = m := by
  apply Subtype.ext
  apply List.ofFn_injective
  rw [ofFn_fixedConfigurationModes]
  exact configurationModes_occupationsOfModes m.property

/-- The source sorting/counting bijection, with no factorial or stabilizer weight. -/
def occupationSortedModesEquiv (N : ℕ) : FixedOccupationConfig N ≃ SortedOccupationModes N where
  toFun := fixedConfigurationModes
  invFun := sortedModesConfiguration
  left_inv := sortedModesConfiguration_fixedConfigurationModes
  right_inv := fixedConfigurationModes_sortedModesConfiguration

/-- Every mode occurs with exactly its original occupation multiplicity. -/
theorem count_fixedConfigurationModes {N : ℕ} (n : FixedOccupationConfig N) (j : ℤ) :
    ((List.ofFn (fixedConfigurationModes n).val : List ℤ) : Multiset ℤ).count j = n.val j := by
  have h := congrArg (fun q : FixedOccupationConfig N => q.val j)
    (sortedModesConfiguration_fixedConfigurationModes n)
  exact h

/-- The disjoint union over all particle sectors is precisely the unrestricted Finsupp carrier. -/
def allOccupationConfigsEquiv : (Σ N : ℕ, FixedOccupationConfig N) ≃ (ℤ →₀ ℕ) :=
  Equiv.sigmaFiberEquiv configurationSize

theorem countable_fixedOccupationConfig (N : ℕ) : Countable (FixedOccupationConfig N) := by
  infer_instance

theorem countable_sortedOccupationModes (N : ℕ) : Countable (SortedOccupationModes N) := by
  infer_instance

theorem countable_allOccupationConfigs : Countable (Σ N : ℕ, FixedOccupationConfig N) := by
  infer_instance

theorem countable_allSortedOccupationModes : Countable (Σ N : ℕ, SortedOccupationModes N) := by
  infer_instance

@[simp] theorem configurationSize_zero : configurationSize (0 : ℤ →₀ ℕ) = 0 := by
  simp only [configurationSize, configurationModes, Finsupp.toMultiset_zero,
    Multiset.sort_zero, List.length_nil]

/-- The actual empty occupation configuration, not an extra sector label. -/
def occupationVacuum : FixedOccupationConfig 0 := ⟨0, configurationSize_zero⟩

theorem fixedOccupationConfig_zero_unique (n : FixedOccupationConfig 0) :
    n = occupationVacuum := by
  apply (occupationSortedModesEquiv 0).injective
  exact Subsingleton.elim _ _

theorem fixedOccupationConfig_zero_val (n : FixedOccupationConfig 0) : n.val = 0 := by
  exact congrArg Subtype.val (fixedOccupationConfig_zero_unique n)

instance : Unique (FixedOccupationConfig 0) where
  default := occupationVacuum
  uniq := fixedOccupationConfig_zero_unique


-- Staged successor: requires import Quantum.BetheOccupationLabels after its actual parity gate.
-- Insert before the namespace end only after the sorting/counting prefix's actual check.

/-- The prescribed parity lattice and strictly increasing usual Bethe quantum numbers. -/
abbrev AllowedBetheQuantumNumbers (N : ℕ) :=
  {I : Fin N → ℝ // BetheQuantumParity I ∧ StrictMono I}

/-- The literal source inverse rank shift from nondecreasing integer modes. -/
def sortedModesToBetheQuantum {N : ℕ} (m : SortedOccupationModes N) :
    AllowedBetheQuantumNumbers N :=
  ⟨betheQuantumOfIntegerLabels m.val,
    (bethe_strict_quantum_labels_iff_integer_occupations _).mpr ⟨m.val, m.property, rfl⟩⟩

theorem sortedModesToBetheQuantum_injective (N : ℕ) :
    Function.Injective (sortedModesToBetheQuantum (N := N)) := by
  intro m n h
  apply Subtype.ext
  funext a
  have hI : betheQuantumOfIntegerLabels m.val = betheQuantumOfIntegerLabels n.val :=
    congrArg Subtype.val h
  have hi := congrArg (fun I : Fin N → ℝ => betheOccupationIndex I a) hI
  have hc : (m.val a : ℝ) = (n.val a : ℝ) := by
    simpa only [betheOccupationIndex_quantumOfIntegerLabels] using hi
  exact_mod_cast hc

theorem sortedModesToBetheQuantum_surjective (N : ℕ) :
    Function.Surjective (sortedModesToBetheQuantum (N := N)) := by
  intro I
  obtain ⟨m, hm, hI⟩ :=
    (bethe_strict_quantum_labels_iff_integer_occupations I.val).mp I.property
  refine ⟨⟨m, hm⟩, ?_⟩
  apply Subtype.ext
  exact hI.symm

/-- The source rank-shift bijection. Its inverse is unique by the actual index formula below. -/
def sortedModesBetheQuantumEquiv (N : ℕ) :
    SortedOccupationModes N ≃ AllowedBetheQuantumNumbers N :=
  Equiv.ofBijective sortedModesToBetheQuantum
    ⟨sortedModesToBetheQuantum_injective N, sortedModesToBetheQuantum_surjective N⟩

@[simp] theorem sortedModesBetheQuantumEquiv_apply {N : ℕ} (m : SortedOccupationModes N) :
    (sortedModesBetheQuantumEquiv N m).val = betheQuantumOfIntegerLabels m.val := rfl

/-- The inverse genuinely recovers the integer occupation index of every allowed I. -/
theorem sortedModesBetheQuantumEquiv_symm_index {N : ℕ}
    (I : AllowedBetheQuantumNumbers N) (a : Fin N) :
    (((sortedModesBetheQuantumEquiv N).symm I).val a : ℝ) =
      betheOccupationIndex I.val a := by
  have hI : betheQuantumOfIntegerLabels ((sortedModesBetheQuantumEquiv N).symm I).val = I.val :=
    congrArg Subtype.val ((sortedModesBetheQuantumEquiv N).apply_symm_apply I)
  have hi := congrArg (fun J : Fin N → ℝ => betheOccupationIndex J a) hI
  simpa only [betheOccupationIndex_quantumOfIntegerLabels] using hi

/-- Actual finite occupations and allowed Bethe quantum numbers are in one-to-one correspondence. -/
def occupationBetheIndexEquiv (N : ℕ) :
    FixedOccupationConfig N ≃ AllowedBetheQuantumNumbers N :=
  (occupationSortedModesEquiv N).trans (sortedModesBetheQuantumEquiv N)

/-- Source F0-002: this is an earned equivalence, without a permutation multiplicity factor. -/
theorem occupation_bethe_index_equiv (N : ℕ) :
    Nonempty (FixedOccupationConfig N ≃ AllowedBetheQuantumNumbers N) :=
  ⟨occupationBetheIndexEquiv N⟩

/-- The forward value is exactly I=m+(a+1)−(N+1)/2, not a selected abstract index. -/
theorem occupationBetheIndexEquiv_apply {N : ℕ} (n : FixedOccupationConfig N) (a : Fin N) :
    (occupationBetheIndexEquiv N n).val a =
      ((fixedConfigurationModes n).val a : ℝ) + (a.val : ℝ) + 1 - ((N : ℝ) + 1) / 2 := rfl

/-- The inverse counts occurrences of the uniquely recovered nondecreasing integer modes. -/
theorem occupationBetheIndexEquiv_symm_apply {N : ℕ} (I : AllowedBetheQuantumNumbers N) (j : ℤ) :
    ((occupationBetheIndexEquiv N).symm I).val j =
      ((List.ofFn ((sortedModesBetheQuantumEquiv N).symm I).val : List ℤ) : Multiset ℤ).count j := rfl

/-- The bijection preserves particle sectors in the disjoint union. -/
def allOccupationBetheIndicesEquiv :
    (Σ N : ℕ, FixedOccupationConfig N) ≃ (Σ N : ℕ, AllowedBetheQuantumNumbers N) :=
  Equiv.sigmaCongrRight occupationBetheIndexEquiv

theorem countable_allowedBetheQuantumNumbers (N : ℕ) :
    Countable (AllowedBetheQuantumNumbers N) :=
  Countable.of_equiv (SortedOccupationModes N) (sortedModesBetheQuantumEquiv N)

theorem countable_allAllowedBetheQuantumNumbers :
    Countable (Σ N : ℕ, AllowedBetheQuantumNumbers N) :=
  Countable.of_equiv (Σ N : ℕ, FixedOccupationConfig N) allOccupationBetheIndicesEquiv

/-- The allowed zero-sector label is the image of the actual zero occupation configuration. -/
def betheQuantumVacuum : AllowedBetheQuantumNumbers 0 :=
  occupationBetheIndexEquiv 0 occupationVacuum

theorem allowedBetheQuantumNumbers_zero_unique (I : AllowedBetheQuantumNumbers 0) :
    I = betheQuantumVacuum :=
  Subsingleton.elim _ _

instance : Unique (AllowedBetheQuantumNumbers 0) where
  default := betheQuantumVacuum
  uniq := allowedBetheQuantumNumbers_zero_unique

end LiebLiniger.FixedPeriod.Quantum
