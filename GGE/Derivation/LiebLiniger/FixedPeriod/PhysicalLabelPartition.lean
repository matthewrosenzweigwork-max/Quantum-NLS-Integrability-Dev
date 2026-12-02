import LiebLiniger.FixedPeriod.PhysicalQuantileCore

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
open LiebLiniger.FixedPeriod.CellAveragingCandidate

lemma scaled_occupation_tendsto (D : Actions) (m : ℤ) :
    Tendsto (fun ε : ℝ => ε * (occupation ε D.E m : ℝ)) (𝓝[>] 0) (𝓝 (D.E m)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq, occupation] using scaled_floor_error_tendsto (D.nonnegative m)

/-- Actual source cumulative mass on an arbitrary fixed set of integer modes. -/
def restrictedMass (D : Actions) (P : ℤ → Prop) [DecidablePred P] : ℝ :=
  ∑' m : ℤ, if P m then D.E m else 0

def restrictedQuantumMass (D : Actions) (P : ℤ → Prop) [DecidablePred P] (ε : ℝ) : ℝ :=
  ∑' m : ℤ, if P m then ε * (occupation ε D.E m : ℝ) else 0

lemma restrictedMass_summable (D : Actions) (P : ℤ → Prop) [DecidablePred P] :
    Summable (fun m : ℤ => if P m then D.E m else 0) := by
  apply D.mass_summable.of_nonneg_of_le
  · intro m
    split_ifs
    · exact D.nonnegative m
    · exact le_rfl
  · intro m
    split_ifs
    · exact le_rfl
    · exact D.nonnegative m

lemma restrictedQuantumMass_summable (D : Actions) (P : ℤ → Prop) [DecidablePred P]
    (ε : ℝ) : Summable (fun m : ℤ => if P m then ε * (occupation ε D.E m : ℝ) else 0) := by
  apply summable_of_hasFiniteSupport
  apply (occupation_finite_support_all D.E D.nonnegative D.mass_summable ε).subset
  intro m hm
  exact fun hz => hm (by
    change (if P m then ε * (occupation ε D.E m : ℝ) else 0) = 0
    split_ifs <;> simp only [hz, Nat.cast_zero, mul_zero])

lemma restrictedQuantumMass_tendsto (D : Actions) (P : ℤ → Prop) [DecidablePred P] :
    Tendsto (D.restrictedQuantumMass P) (𝓝[>] (0 : ℝ)) (𝓝 (D.restrictedMass P)) := by
  apply tendsto_tsum_of_dominated_convergence (D.restrictedMass_summable P)
  · intro m
    by_cases hm : P m
    · simpa only [if_pos hm] using D.scaled_occupation_tendsto m
    · simpa only [if_neg hm] using (tendsto_const_nhds (x := (0 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with ε hε m
    by_cases hm : P m
    · simp only [if_pos hm, Real.norm_eq_abs]
      change |ε * (⌊D.E m / ε⌋₊ : ℝ)| ≤ D.E m
      rw [abs_of_nonneg (scaled_floor_bounds (D.nonnegative m) hε).1]
      exact (scaled_floor_bounds (D.nonnegative m) hε).2.1
    · simp only [if_neg hm, norm_zero, le_refl]

/-- Literal left/right endpoints of the source label blocks. -/
def leftEndpoint (D : Actions) (m : ℤ) : ℝ := D.restrictedMass (fun l => l < m) / D.mass

def rightEndpoint (D : Actions) (m : ℤ) : ℝ := D.restrictedMass (fun l => l ≤ m) / D.mass

def leftQuantumEndpoint (D : Actions) (ε : ℝ) (m : ℤ) : ℝ :=
  D.restrictedQuantumMass (fun l => l < m) ε / D.quantumMass ε

def rightQuantumEndpoint (D : Actions) (ε : ℝ) (m : ℤ) : ℝ :=
  D.restrictedQuantumMass (fun l => l ≤ m) ε / D.quantumMass ε

/-- S3-003's two endpoint limits, for the full positive-epsilon family. -/
theorem label_endpoint_tendsto (D : Actions) (hM : 0 < D.mass) (m : ℤ) :
    Tendsto (fun ε : ℝ => (D.leftQuantumEndpoint ε m, D.rightQuantumEndpoint ε m))
      (𝓝[>] 0) (𝓝 (D.leftEndpoint m, D.rightEndpoint m)) := by
  exact ((D.restrictedQuantumMass_tendsto (fun l => l < m)).div D.quantumMass_tendsto hM.ne').prodMk_nhds
    ((D.restrictedQuantumMass_tendsto (fun l => l ≤ m)).div D.quantumMass_tendsto hM.ne')

lemma restrictedMass_nonneg (D : Actions) (P : ℤ → Prop) [DecidablePred P] :
    0 ≤ D.restrictedMass P := by
  apply tsum_nonneg
  intro m
  split_ifs
  · exact D.nonnegative m
  · exact le_rfl

lemma restrictedMass_mono (D : Actions) (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ m, P m → Q m) : D.restrictedMass P ≤ D.restrictedMass Q := by
  apply (D.restrictedMass_summable P).tsum_le_tsum _ (D.restrictedMass_summable Q)
  intro m
  by_cases hp : P m
  · simp only [if_pos hp, if_pos (hPQ m hp), le_refl]
  · simp only [if_neg hp]
    split_ifs
    · exact D.nonnegative m
    · exact le_rfl

lemma restrictedMass_le_mass (D : Actions) (P : ℤ → Prop) [DecidablePred P] :
    D.restrictedMass P ≤ D.mass := by
  apply (D.restrictedMass_summable P).tsum_le_tsum _ D.mass_summable
  intro m
  split_ifs
  · exact le_rfl
  · exact D.nonnegative m

lemma cumulativeMass_split (D : Actions) (m : ℤ) :
    D.restrictedMass (fun l => l ≤ m) = D.restrictedMass (fun l => l < m) + D.E m := by
  have hpoint (l : ℤ) : (if l ≤ m then D.E l else 0) =
      (if l < m then D.E l else 0) + (if l = m then D.E m else 0) := by
    by_cases heq : l = m
    · subst l
      simp only [le_refl, if_true, lt_self_iff_false, if_false, zero_add]
    by_cases hlt : l < m
    · simp only [if_pos hlt.le, if_pos hlt, if_neg heq, add_zero]
    · have hnle : ¬ l ≤ m := by omega
      simp only [if_neg hnle, if_neg hlt, if_neg heq, zero_add]
  change (∑' l : ℤ, if l ≤ m then D.E l else 0) = _
  rw [tsum_congr hpoint,
    (D.restrictedMass_summable (fun l => l < m)).tsum_add (hasSum_ite_eq m (D.E m)).summable,
    (hasSum_ite_eq m (D.E m)).tsum_eq]
  rfl

/-- The literal ordered classical label blocks; zero actions give empty blocks. -/
def labelBlock (D : Actions) (m : ℤ) : Set ℝ := Ioo (D.leftEndpoint m) (D.rightEndpoint m)

lemma labelBlock_length (D : Actions) (m : ℤ) :
    D.rightEndpoint m - D.leftEndpoint m = D.E m / D.mass := by
  unfold rightEndpoint leftEndpoint
  rw [← sub_div, D.cumulativeMass_split]
  congr 1
  ring

lemma labelBlock_ordered (D : Actions) (hM : 0 < D.mass) {m n : ℤ} (hmn : m < n) :
    D.rightEndpoint m ≤ D.leftEndpoint n := by
  apply div_le_div_of_nonneg_right _ hM.le
  exact D.restrictedMass_mono (fun l => l ≤ m) (fun l => l < n)
    (fun l hl => hl.trans_lt hmn)

lemma labelBlocks_pairwise_disjoint (D : Actions) (hM : 0 < D.mass) :
    Pairwise (fun m n : ℤ => Disjoint (D.labelBlock m) (D.labelBlock n)) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro t htm htn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact (not_lt_of_ge (D.labelBlock_ordered hM hlt)) (htn.1.trans htm.2)
  · exact (not_lt_of_ge (D.labelBlock_ordered hM hgt)) (htm.1.trans htn.2)

lemma labelBlock_subset_unit (D : Actions) (hM : 0 < D.mass) (m : ℤ) :
    D.labelBlock m ⊆ Ioo (0 : ℝ) 1 := by
  intro t ht
  have hl : 0 ≤ D.leftEndpoint m := div_nonneg (D.restrictedMass_nonneg _) hM.le
  have hr : D.rightEndpoint m ≤ 1 := by
    exact (div_le_one hM).mpr (D.restrictedMass_le_mass _)
  exact ⟨hl.trans_lt ht.1, ht.2.trans_le hr⟩

/-- Source S2-008's exact block lengths, with all physical actions retained. -/
lemma labelBlock_volume (D : Actions) (m : ℤ) :
    volume (D.labelBlock m) = ENNReal.ofReal (D.E m / D.mass) := by
  rw [labelBlock, Real.volume_Ioo, D.labelBlock_length]

/-- The ordered source label intervals have total measure one. -/
lemma labelBlocks_volume (D : Actions) (hM : 0 < D.mass) :
    volume (⋃ m : ℤ, D.labelBlock m) = 1 := by
  rw [measure_iUnion (D.labelBlocks_pairwise_disjoint hM) (fun _ => measurableSet_Ioo)]
  simp_rw [D.labelBlock_volume]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => div_nonneg (D.nonnegative m) hM.le)
    (D.mass_summable.div_const D.mass), tsum_div_const]
  change ENNReal.ofReal (D.mass / D.mass) = 1
  rw [div_self hM.ne', ENNReal.ofReal_one]

/-- The actual infinite block partition covers the source interval almost everywhere. -/
theorem ae_mem_labelBlock (D : Actions) (hM : 0 < D.mass) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∃ m : ℤ, t ∈ D.labelBlock m := by
  have hsubset : (⋃ m : ℤ, D.labelBlock m) ⊆ Ioo (0 : ℝ) 1 :=
    iUnion_subset (D.labelBlock_subset_unit hM)
  have heq : (⋃ m : ℤ, D.labelBlock m) =ᵐ[volume] Ioo (0 : ℝ) 1 :=
    ae_eq_of_subset_of_measure_ge hsubset
      (by rw [D.labelBlocks_volume hM, Real.volume_Ioo]; norm_num)
      (MeasurableSet.iUnion (fun _ => measurableSet_Ioo)).nullMeasurableSet
      (by rw [Real.volume_Ioo]; finiteness)
  filter_upwards [heq.filter_mono ae_restrict_le, ae_restrict_mem measurableSet_Ioo] with t he ht
  exact mem_iUnion.mp (he.mpr ht)

/-- The source classical label step function on the actual ordered
    action-mass blocks. Its null exceptional representative is zero. -/
def classicalLabel (D : Actions) (hM : 0 < D.mass) (t : ℝ) : ℝ :=
  ∑' m : ℤ, (D.labelBlock m).indicator (fun _ => D.frequency m) t

lemma classicalLabel_on_block (D : Actions) (hM : 0 < D.mass) (m : ℤ)
    {t : ℝ} (ht : t ∈ D.labelBlock m) : D.classicalLabel hM t = D.frequency m := by
  classical
  change (∑' n : ℤ, (D.labelBlock n).indicator (fun _ => D.frequency n) t) = _
  rw [tsum_eq_single m]
  · exact Set.indicator_of_mem ht _
  · intro n hnm
    apply Set.indicator_of_notMem
    intro htn
    exact Set.disjoint_left.mp (D.labelBlocks_pairwise_disjoint hM hnm) htn ht


end LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
