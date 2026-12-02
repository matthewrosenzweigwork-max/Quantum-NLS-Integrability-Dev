import LiebLiniger.FixedPeriod.PhysicalLabelPartition

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal Classical

namespace LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
open LiebLiniger.FixedPeriod.CellAveragingCandidate

/-- Exact nonnegative test-moment estimate on the actual positive-mass tail. -/
theorem labelQuantile_test_integral_le (D : Actions) (hM : 0 < D.mass)
    (ε : D.GoodEpsilon) (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ F x)
    (hs : Summable (fun m : ℤ => F (D.frequency m) * D.E m)) :
    (∫ t, F (D.labelQuantile hM ε t) ∂unitMeasure) ≤
      (2 / D.mass) * ∑' m : ℤ, F (D.frequency m) * D.E m := by
  have hN := D.goodEpsilon_count_pos hM ε
  have hQ : 0 < D.quantumMass ε.1 := (half_pos hM).trans_le ε.2.2
  have hsum := D.scaled_labels_sum_le ε.2.1 F hF hs
  have hnonneg : 0 ≤ ∑' m : ℤ, F (D.frequency m) * D.E m :=
    tsum_nonneg (fun m => mul_nonneg (hF _) (D.nonnegative m))
  calc
    (∫ t, F (D.labelQuantile hM ε t) ∂unitMeasure) =
        (ε.1 * ∑ a : Fin (D.count ε.1), F (D.labels ε.1 a)) / D.quantumMass ε.1 := by
      change (∫ t, F (step (D.labels ε.1) t) ∂unitMeasure) = _
      rw [integral_step_comp hN, D.quantumMass_eq]
      have hεne := ε.2.1.ne'
      have hNne : (D.count ε.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      field_simp
    _ ≤ (∑' m : ℤ, F (D.frequency m) * D.E m) / D.quantumMass ε.1 :=
      div_le_div_of_nonneg_right hsum hQ.le
    _ ≤ (∑' m : ℤ, F (D.frequency m) * D.E m) / (D.mass / 2) :=
      div_le_div_of_nonneg_left hnonneg (half_pos hM) ε.2.2
    _ = (2 / D.mass) * ∑' m : ℤ, F (D.frequency m) * D.E m := by field_simp

lemma label_tail_summable (D : Actions) (r : ℝ) (hr : 0 ≤ r) (R : ℝ) :
    Summable (fun m : ℤ => if R < |D.frequency m| then |D.frequency m| ^ r * D.E m else 0) := by
  apply (D.absolute_power_summable r hr).of_nonneg_of_le
  · intro m
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (D.nonnegative m)
    · exact le_rfl
  · intro m
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (D.nonnegative m)

/-- S3-004's literal summable label-tail bound, uniform over every good epsilon. -/
theorem labelQuantile_moment_tail (D : Actions) (hM : 0 < D.mass)
    (ε : D.GoodEpsilon) (r : ℝ) (hr : 0 ≤ r) (R : ℝ) :
    (∫ t in {t | R < |D.labelQuantile hM ε t|}, |D.labelQuantile hM ε t| ^ r ∂unitMeasure) ≤
      (2 / D.mass) * ∑' m : ℤ,
        if R < |D.frequency m| then |D.frequency m| ^ r * D.E m else 0 := by
  classical
  have hp : Measurable (D.labelQuantile hM ε) := by
    change Measurable (fun t => ∑ i : Fin (D.count ε.1),
      (cell (D.count ε.1) i).indicator (fun _ => D.labels ε.1 i) t)
    exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Ioc)
  have hA : MeasurableSet {t | R < |D.labelQuantile hM ε t|} :=
    measurableSet_lt measurable_const hp.abs
  rw [← integral_indicator hA]
  have hs : Summable (fun m : ℤ =>
      (if R < |D.frequency m| then |D.frequency m| ^ r else 0) * D.E m) := by
    simpa only [ite_mul, zero_mul] using D.label_tail_summable r hr R
  have htest := D.labelQuantile_test_integral_le hM ε
    (fun x => if R < |x| then |x| ^ r else 0)
    (fun x => by split_ifs <;> positivity) hs
  simpa only [Set.indicator, Set.mem_ofPred_eq, ite_mul, zero_mul] using htest

/-- The source all-mode tail tends to zero, with actual summability established first. -/
theorem label_moment_tail_tendsto_zero (D : Actions) (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun R : ℝ => ∑' m : ℤ,
      if R < |D.frequency m| then |D.frequency m| ^ r * D.E m else 0)
      atTop (𝓝 (0 : ℝ)) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℝ))
    (D.absolute_power_summable r hr)
    (g := fun _ : ℤ => (0 : ℝ))
    (f := fun R : ℝ => fun m : ℤ =>
      if R < |D.frequency m| then |D.frequency m| ^ r * D.E m else 0) ?_ ?_
  · simpa only [tsum_zero] using h
  · intro m
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop |D.frequency m|] with R hR
    simp only [not_lt.mpr hR.le, ite_false]
  · apply Filter.Eventually.of_forall
    intro R m
    split_ifs
    · rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (D.nonnegative m))]
    · exact (norm_zero : ‖(0 : ℝ)‖ = 0).trans_le
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (D.nonnegative m))

/-- Every actual quantum cumulative fraction equals the literal sorted-mode
    count fraction; finite support is discharged before either real sum. -/
lemma quantum_fraction_eq_card (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon)
    (P : ℤ → Prop) [DecidablePred P] :
    D.restrictedQuantumMass P ε.1 / D.quantumMass ε.1 =
      ((Finset.univ.filter (fun a : Fin (D.count ε.1) =>
        P (Spectral.configurationMode (D.configuration ε.1) a))).card : ℝ) /
          (D.count ε.1 : ℝ) := by
  rcases ε with ⟨e, he⟩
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
  have hεne := he.1.ne'
  have hN : 0 < Spectral.configurationSize (D.configuration e) := by
    simpa only [count] using D.goodEpsilon_count_pos hM ⟨e, he⟩
  have hNne : (Spectral.configurationSize (D.configuration e) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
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

/-- The actual sorted finite labels take frequency m throughout its open
    normalized occupation block. This identifies cells with cumulative masses. -/
theorem labelQuantile_on_quantumBlock (D : Actions) (hM : 0 < D.mass)
    (ε : D.GoodEpsilon) (m : ℤ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hblock : t ∈ Ioo (D.leftQuantumEndpoint ε.1 m) (D.rightQuantumEndpoint ε.1 m)) :
    D.labelQuantile hM ε t = D.frequency m := by
  classical
  have hN := D.goodEpsilon_count_pos hM ε
  have hNr : (0 : ℝ) < D.count ε.1 := Nat.cast_pos.mpr hN
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_cells hN).symm ▸ ht)
  change step (D.labels ε.1) t = _
  rw [step_on_cell hN _ i hi]
  have hilow := hi.1
  have hiupper := hi.2
  have hbleft := hblock.1
  have hbright := hblock.2
  let v : Fin (D.count ε.1) → ℤ := Spectral.configurationMode (D.configuration ε.1)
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
          Finset.univ.filter (fun a : Fin (D.count ε.1) =>
            Spectral.configurationMode (D.configuration ε.1) a < m) =
          Finset.univ.filter (fun a : Fin (D.count ε.1) => v a < m) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
      have he : D.leftQuantumEndpoint ε.1 m =
          ((Finset.univ.filter (fun a : Fin (D.count ε.1) => v a < m)).card : ℝ) /
            (D.count ε.1 : ℝ) := by
        unfold leftQuantumEndpoint
        simpa only [hfilter] using D.quantum_fraction_eq_card hM ε (fun l => l < m)
      change t ≤ ((i : ℕ) + 1 : ℝ) / (D.count ε.1 : ℝ) at hiupper
      change t < D.rightQuantumEndpoint ε.1 m at hbright
      change D.leftQuantumEndpoint ε.1 m < t at hbleft
      change ((i : ℕ) + 1 : ℝ) / (D.count ε.1 : ℝ) ≤ _ at hbound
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
          Finset.univ.filter (fun a : Fin (D.count ε.1) =>
            Spectral.configurationMode (D.configuration ε.1) a ≤ m) =
          Finset.univ.filter (fun a : Fin (D.count ε.1) => v a ≤ m) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
      have he : D.rightQuantumEndpoint ε.1 m =
          ((Finset.univ.filter (fun a : Fin (D.count ε.1) => v a ≤ m)).card : ℝ) /
            (D.count ε.1 : ℝ) := by
        unfold rightQuantumEndpoint
        simpa only [hfilter] using D.quantum_fraction_eq_card hM ε (fun l => l ≤ m)
      change (i : ℝ) / (D.count ε.1 : ℝ) < t at hilow
      linarith only [hilow, hbound, he, hbright]
  change 2 * Real.pi * (v i : ℝ) / D.L = D.frequency m
  rw [heq]
  rfl

/-- S3-003: away from a null set, the actual finite sorted labels eventually
    equal the classical labels for the full positive-epsilon family. The
    existential certificate records the already proved nonempty-tail condition. -/
theorem labelQuantile_eventually_eq_ae (D : Actions) (hM : 0 < D.mass) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ hgood : 0 < ε ∧ D.mass / 2 ≤ D.quantumMass ε,
        D.labelQuantile hM ⟨ε, hgood⟩ t = D.classicalLabel hM t := by
  filter_upwards [D.ae_mem_labelBlock hM, ae_restrict_mem measurableSet_Ioo] with t htm ht
  obtain ⟨m, hm⟩ := htm
  have hleftLimit : Tendsto (fun ε : ℝ => D.leftQuantumEndpoint ε m)
      (𝓝[>] 0) (𝓝 (D.leftEndpoint m)) :=
    (continuous_fst.tendsto (D.leftEndpoint m, D.rightEndpoint m)).comp
      (D.label_endpoint_tendsto hM m)
  have hrightLimit : Tendsto (fun ε : ℝ => D.rightQuantumEndpoint ε m)
      (𝓝[>] 0) (𝓝 (D.rightEndpoint m)) :=
    (continuous_snd.tendsto (D.leftEndpoint m, D.rightEndpoint m)).comp
      (D.label_endpoint_tendsto hM m)
  have hleft := hleftLimit.eventually_lt_const hm.1
  have hright := hrightLimit.eventually_const_lt hm.2
  filter_upwards [D.eventually_goodEpsilon hM, hleft, hright] with ε hgood hl hr
  refine ⟨hgood, ?_⟩
  rw [D.classicalLabel_on_block hM m hm]
  exact D.labelQuantile_on_quantumBlock hM ⟨ε, hgood⟩ m ⟨ht.1, ht.2.le⟩ ⟨hl, hr⟩

/-- S3-004: actual label powers are uniformly integrable, using the earned
    complete 2r action moment and no uniform-integrability premise. -/
theorem labelQuantile_power_uniformIntegrable (D : Actions) (hM : 0 < D.mass)
    (r : ℝ) (hr : 1 ≤ r) :
    UniformIntegrable (fun ε : D.GoodEpsilon => fun t => |D.labelQuantile hM ε t| ^ r)
      1 unitMeasure := by
  classical
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  let K : ℝ := (2 / D.mass) * D.labelMoment (2 * r)
  have hK : 0 ≤ K := by
    exact mul_nonneg (div_nonneg (by norm_num) hM.le) (D.labelMoment_nonneg (2 * r))
  apply uniformIntegrable_of (by norm_num) (by norm_num)
  · intro ε
    exact (step_comp_memLp (D.goodEpsilon_count_pos hM ε) (D.labels ε.1)
      (fun x => |x| ^ r) 1).aestronglyMeasurable
  · intro η hη
    by_cases hηtop : η = ∞
    · subst η
      exact ⟨0, fun _ => le_top⟩
    have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
    let C : ℝ := K / η.toReal + 1
    have hC : 0 < C := by dsimp [C]; positivity
    let cn : ℝ≥0 := ⟨C, hC.le⟩
    refine ⟨cn, ?_⟩
    intro ε
    let g : ℝ → ℝ := fun t => |D.labelQuantile hM ε t| ^ r
    let A : Set ℝ := {t | cn ≤ ‖g t‖₊}
    have hgnonneg (t : ℝ) : 0 ≤ g t := Real.rpow_nonneg (abs_nonneg _) r
    have hgm : MemLp g 2 unitMeasure :=
      step_comp_memLp (D.goodEpsilon_count_pos hM ε) (D.labels ε.1) (fun x => |x| ^ r) 2
    have hhm : MemLp (A.indicator g) 1 unitMeasure := by
      change MemLp (fun t => if cn ≤ ‖(|D.labelQuantile hM ε t| ^ r : ℝ)‖₊ then
        |D.labelQuantile hM ε t| ^ r else 0) 1 unitMeasure
      exact step_comp_memLp (D.goodEpsilon_count_pos hM ε) (D.labels ε.1)
        (fun x => if cn ≤ ‖(|x| ^ r : ℝ)‖₊ then |x| ^ r else 0) 1
    have hh_nonneg (t : ℝ) : 0 ≤ A.indicator g t := by
      by_cases ht : t ∈ A
      · rw [Set.indicator_of_mem ht]
        exact hgnonneg t
      · simp only [Set.indicator_of_notMem ht, le_refl]
    have hsq : (∫ t, g t ^ 2 ∂unitMeasure) ≤ K := by
      have heq : (∫ t, g t ^ 2 ∂unitMeasure) =
          ∫ t, |D.labelQuantile hM ε t| ^ (2 * r) ∂unitMeasure := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro t
        simpa only [g, Real.rpow_two, mul_comm] using
          (Real.rpow_mul (abs_nonneg (D.labelQuantile hM ε t)) r (2 : ℝ)).symm
      rw [heq]
      exact D.labelQuantile_power_integral_le hM ε (2 * r) (by positivity)
    have htail : (∫ t, A.indicator g t ∂unitMeasure) ≤ η.toReal := by
      have hi : C * (∫ t, A.indicator g t ∂unitMeasure) ≤ ∫ t, g t ^ 2 ∂unitMeasure := by
        rw [← integral_const_mul]
        apply integral_mono ((hhm.integrable (by norm_num)).const_mul C) hgm.integrable_sq
        intro t
        change C * A.indicator g t ≤ g t ^ 2
        by_cases ht : t ∈ A
        · rw [Set.indicator_of_mem ht]
          have ht' : cn ≤ ‖g t‖₊ := ht
          have htg : C ≤ g t := by
            have hh : C ≤ ‖g t‖ := by exact_mod_cast ht'
            simpa only [Real.norm_eq_abs, abs_of_nonneg (hgnonneg t)] using hh
          simpa only [pow_two] using mul_le_mul_of_nonneg_right htg (hgnonneg t)
        · rw [Set.indicator_of_notMem ht, mul_zero]
          exact sq_nonneg _
      have hKC : K ≤ C * η.toReal := by
        dsimp [C]
        rw [add_mul, div_mul_cancel₀ K hηr.ne', one_mul]
        exact le_add_of_nonneg_right hηr.le
      exact (mul_le_mul_iff_right₀ hC).mp ((hi.trans hsq).trans hKC)
    change eLpNorm (A.indicator g) 1 unitMeasure ≤ η
    rw [← ofReal_lpNorm hhm, lpNorm_one_eq_integral_norm hhm.aestronglyMeasurable]
    have hnorm : (∫ t, ‖A.indicator g t‖ ∂unitMeasure) = ∫ t, A.indicator g t ∂unitMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by
        change ‖A.indicator g t‖ = A.indicator g t
        rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg t)])
    rw [hnorm]
    exact (ENNReal.ofReal_le_ofReal htail).trans_eq (ENNReal.ofReal_toReal hηtop)



end LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
