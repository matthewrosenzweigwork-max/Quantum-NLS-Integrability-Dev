import LiebLiniger.FixedPeriod.Spectral.OccupationConfiguration
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.CellAveraging
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Actual occupation-label/root quantile reconstruction. UNCOMPILED.
    Only literal source admissibility is stored in the action carrier.
    Moment and uniform-integrability conclusions are proved, never fields. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace LiebLiniger.FixedPeriod.PhysicalQuantiles

/-- The source deterministic action data, retaining the full hierarchy weight. -/
structure Actions where
  L : ℝ
  period_pos : 0 < L
  c : ℕ → ℝ
  bounds : NlsGge.CoefficientBounds c
  E : ℤ → ℝ
  nonnegative : ∀ m, 0 ≤ E m
  admissible : Summable (fun m : ℤ =>
    NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))

namespace Actions

lemma mass_summable (D : Actions) : Summable D.E :=
  (Spectral.admissible_mass_energy_summable D.bounds D.L D.period_pos
    D.E D.nonnegative D.admissible).1

def mass (D : Actions) : ℝ := ∑' m : ℤ, D.E m

def frequency (D : Actions) (m : ℤ) : ℝ := 2 * Real.pi * (m : ℝ) / D.L

lemma polynomial_summable (D : Actions) (s : ℝ) :
    Summable (fun m : ℤ => (1 + D.frequency m ^ 2) ^ s * D.E m) :=
  Spectral.admissible_polynomial_moments D.bounds D.L D.period_pos
    D.E D.nonnegative D.admissible s


/-- Reuse the one shared actual finite configuration. -/
def configuration (D : Actions) (ε : ℝ) : ℤ →₀ ℕ :=
  Spectral.occupationConfiguration D.E D.nonnegative D.mass_summable ε

def count (D : Actions) (ε : ℝ) : ℕ := Spectral.configurationSize (D.configuration ε)

lemma count_eq_particleNumber (D : Actions) (ε : ℝ) :
    D.count ε = particleNumber D.E D.nonnegative D.mass_summable ε :=
  Spectral.occupationConfigurationSize_eq_particleNumber D.E D.nonnegative D.mass_summable ε

/-- The actual finite mass, with summability discharged by source admissibility. -/
def quantumMass (D : Actions) (ε : ℝ) : ℝ :=
  occupationMass D.E D.nonnegative D.mass_summable ε

lemma quantumMass_eq (D : Actions) (ε : ℝ) :
    D.quantumMass ε = ε * (D.count ε : ℝ) := by
  rw [quantumMass, occupationMass, count_eq_particleNumber]

lemma quantumMass_le (D : Actions) {ε : ℝ} (hε : 0 < ε) :
    D.quantumMass ε ≤ D.mass :=
  occupationMass_le D.E D.nonnegative D.mass_summable hε

lemma quantumMass_tendsto (D : Actions) :
    Tendsto D.quantumMass (𝓝[>] (0 : ℝ)) (𝓝 D.mass) :=
  occupationMass_tendsto D.E D.nonnegative D.mass_summable


/-- Source labels are the common sorted repeated physical frequencies. -/
def labels (D : Actions) (ε : ℝ) : Fin (D.count ε) → ℝ :=
  Spectral.configurationLabels D.L (D.configuration ε)

lemma labels_monotone (D : Actions) (ε : ℝ) : Monotone (D.labels ε) :=
  Spectral.configurationLabels_monotone D.L D.period_pos (D.configuration ε)

/-- Genuine canonical ordered roots, using the proved S1-010 construction. -/
def roots (D : Actions) (ε : ℝ) (hε : 0 < ε) : Fin (D.count ε) → ℝ :=
  Spectral.auxiliaryRoots D.L ε D.period_pos hε (D.labels ε) (D.labels_monotone ε)

lemma roots_spec (D : Actions) (ε : ℝ) (hε : 0 < ε) :
    StrictMono (D.roots ε hε) ∧ ∀ a,
      Spectral.betheResidual D.L ε (D.labels ε) (D.roots ε hε) a = 0 :=
  Spectral.auxiliaryRoots_spec D.L ε D.period_pos hε (D.labels ε) (D.labels_monotone ε)


/-- Exact finite sum from the shared mode carrier, with every source multiplicity. -/
theorem labels_sum (D : Actions) (ε : ℝ) (F : ℝ → ℝ) :
    (∑ a : Fin (D.count ε), F (D.labels ε a)) =
      ∑' m : ℤ, (occupation ε D.E m : ℝ) * F (D.frequency m) :=
  Spectral.occupationConfiguration_sum D.E D.nonnegative D.mass_summable ε
    (fun m => F (D.frequency m))

lemma absolute_power_summable (D : Actions) (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun m : ℤ => |D.frequency m| ^ r * D.E m) := by
  apply (D.polynomial_summable r).of_nonneg_of_le
    (fun m => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (D.nonnegative m))
  intro m
  apply mul_le_mul_of_nonneg_right _ (D.nonnegative m)
  apply Real.rpow_le_rpow (abs_nonneg _) _ hr
  nlinarith only [sq_nonneg (|D.frequency m| - 1), sq_abs (D.frequency m)]


/-- Every nonnegative test moment is bounded by its actual summable action moment. -/
theorem scaled_labels_sum_le (D : Actions) {ε : ℝ} (hε : 0 < ε)
    (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ F x)
    (hFs : Summable (fun m : ℤ => F (D.frequency m) * D.E m)) :
    ε * ∑ a : Fin (D.count ε), F (D.labels ε a) ≤
      ∑' m : ℤ, F (D.frequency m) * D.E m := by
  have hn : Summable (fun m : ℤ => (occupation ε D.E m : ℝ) * F (D.frequency m)) := by
    apply summable_of_hasFiniteSupport
    apply (occupation_finite_support_all D.E D.nonnegative D.mass_summable ε).subset
    intro m hm
    exact fun hz => hm (by
      change (occupation ε D.E m : ℝ) * F (D.frequency m) = 0
      rw [hz, Nat.cast_zero, zero_mul])
  rw [D.labels_sum ε F, ← hn.tsum_mul_left ε]
  apply (hn.mul_left ε).tsum_le_tsum _ hFs
  intro m
  have hm := mul_le_mul_of_nonneg_right
    (scaled_floor_bounds (D.nonnegative m) hε).2.1 (hF (D.frequency m))
  simpa only [occupation, mul_assoc, mul_comm, mul_left_comm] using hm

/-- The source complete even/root-label moment includes zero modes and every action. -/
theorem scaled_label_power_le (D : Actions) {ε : ℝ} (hε : 0 < ε)
    (r : ℝ) (hr : 0 ≤ r) :
    ε * ∑ a : Fin (D.count ε), |D.labels ε a| ^ r ≤
      ∑' m : ℤ, |D.frequency m| ^ r * D.E m :=
  D.scaled_labels_sum_le hε (fun x => |x| ^ r)
    (fun x => Real.rpow_nonneg (abs_nonneg x) r) (D.absolute_power_summable r hr)

lemma roots_global_displacement (D : Actions) (ε : ℝ) (hε : 0 < ε) (a : Fin (D.count ε)) :
    |D.roots ε hε a - D.labels ε a| ≤ 2 * Real.sqrt (D.mass / D.L) := by
  have hb := (Spectral.auxiliary_root_localization D.L ε D.period_pos hε
    (D.labels ε) (D.labels_monotone ε)).1 a
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ D.period_pos.le
  rw [← D.quantumMass_eq]
  exact D.quantumMass_le hε

/-- The source vacuum branch precedes any normalized interval/quantile object. -/
theorem vacuum_count_zero (D : Actions) (hM : D.mass = 0) (ε : ℝ) : D.count ε = 0 := by
  rw [D.count_eq_particleNumber]
  exact (occupation_vacuum_of_mass_zero D.E D.nonnegative D.mass_summable hM).2.2.1 ε


/-- The actually realized small-epsilon tail, expressed without assigning
    normalized quantiles to a zero-particle configuration. -/
def GoodEpsilon (D : Actions) := {ε : ℝ // 0 < ε ∧ D.mass / 2 ≤ D.quantumMass ε}

lemma eventually_goodEpsilon (D : Actions) (hM : 0 < D.mass) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ D.mass / 2 ≤ D.quantumMass ε := by
  have hhalf := occupationMass_eventually_ge_half D.E D.nonnegative D.mass_summable hM
  filter_upwards [self_mem_nhdsWithin, hhalf] with ε hε hmass
  exact ⟨hε, hmass⟩

lemma goodEpsilon_count_pos (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon) :
    0 < D.count ε.1 := by
  have hp : 0 < D.quantumMass ε.1 := (half_pos hM).trans_le ε.2.2
  by_contra hn
  have hz : D.count ε.1 = 0 := Nat.eq_zero_of_not_pos hn
  rw [D.quantumMass_eq, hz, Nat.cast_zero, mul_zero] at hp
  exact lt_irrefl _ hp

end Actions

open LiebLiniger.FixedPeriod.CellAveragingCandidate

/-- The actual common-space equal-cell step representative. Interior endpoint
    values are chosen from the cell on their left, preserving monotonicity. -/
def step {N : ℕ} (v : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin N, (cell N i).indicator (fun _ => v i) t

lemma step_on_cell {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ)
    (i : Fin N) {t : ℝ} (ht : t ∈ cell N i) : step v t = v i := by
  classical
  rw [step, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem ht _
  · intro j _ hji
    apply Set.indicator_of_notMem
    intro htj
    exact Set.disjoint_left.mp (cells_pairwise_disjoint hN hji) htj ht
  · simp

lemma step_memLp {N : ℕ} (v : Fin N → ℝ) (p : ℝ≥0∞) :
    MemLp (step v) p unitMeasure := by
  classical
  simpa only [step] using! memLp_finsetSum (p := p) (μ := unitMeasure) Finset.univ
    (fun i _ => (memLp_const (v i)).indicator (by exact measurableSet_Ioc))

lemma step_comp_ae {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (F : ℝ → ℝ) :
    (fun t => F (step v t)) =ᵐ[unitMeasure] step (fun i => F (v i)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_cells hN).symm ▸ ht)
  rw [step_on_cell hN v i hi, step_on_cell hN (fun i => F (v i)) i hi]

lemma step_comp_memLp {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ)
    (F : ℝ → ℝ) (p : ℝ≥0∞) : MemLp (fun t => F (step v t)) p unitMeasure :=
  (step_memLp (fun i => F (v i)) p).ae_eq (step_comp_ae hN v F).symm

lemma integral_step {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    (∫ t, step v t ∂unitMeasure) = (1 / (N : ℝ)) * ∑ i, v i := by
  have hsum := integral_iUnion_fintype (s := cell N)
    (fun _ => measurableSet_Ioc) (cells_pairwise_disjoint hN)
    (fun i => integrableOn_cell hN ((step_memLp v 1).integrable (by norm_num)) i)
  rw [iUnion_cells hN] at hsum
  change (∫ t in Ioc (0 : ℝ) 1, step v t) = _
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [setIntegral_congr_fun (s := cell N i) (μ := volume) measurableSet_Ioc (fun t ht => step_on_cell hN v i ht),
    setIntegral_const, cell_length hN i, smul_eq_mul]

/-- Integrability of every finite step composition is proved before this exact identity. -/
lemma integral_step_comp {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (F : ℝ → ℝ) :
    (∫ t, F (step v t) ∂unitMeasure) = (1 / (N : ℝ)) * ∑ i, F (v i) := by
  rw [integral_congr_ae (step_comp_ae hN v F), integral_step hN]

lemma step_monotoneOn {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (hv : Monotone v) :
    MonotoneOn (step v) (Ioc (0 : ℝ) 1) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro x hx y hy hxy
  obtain ⟨i, hxi⟩ := mem_iUnion.mp ((iUnion_cells hN).symm ▸ hx)
  obtain ⟨j, hyj⟩ := mem_iUnion.mp ((iUnion_cells hN).symm ▸ hy)
  rw [step_on_cell hN v i hxi, step_on_cell hN v j hyj]
  apply hv
  by_contra hij
  have hji : j < i := lt_of_not_ge hij
  have hreal : ((j : ℕ) + 1 : ℝ) ≤ i := by exact_mod_cast Nat.succ_le_of_lt hji
  have hupper := hyj.2.trans ((div_le_div_iff_of_pos_right hNr).mpr hreal)
  exact (not_lt_of_ge hxy) (lt_of_le_of_lt hupper hxi.1)

namespace Actions

/-- The source label quantile on its actually nonempty equal-cell partition. -/
def labelQuantile (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon) : ℝ → ℝ :=
  step (D.labels ε.1)

/-- The source Bethe-root quantile uses the SAME canonical root vector as the
    finite spectral theorem, on the SAME actual cells as the labels. -/
def rootQuantile (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon) : ℝ → ℝ :=
  step (D.roots ε.1 ε.2.1)

lemma labelQuantile_memLp (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon)
    (p : ℝ≥0∞) : MemLp (D.labelQuantile hM ε) p unitMeasure := step_memLp _ _

lemma rootQuantile_memLp (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon)
    (p : ℝ≥0∞) : MemLp (D.rootQuantile hM ε) p unitMeasure := step_memLp _ _

lemma labelQuantile_monotoneOn (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon) :
    MonotoneOn (D.labelQuantile hM ε) (Ioo (0 : ℝ) 1) :=
  (step_monotoneOn (D.goodEpsilon_count_pos hM ε) _ (D.labels_monotone ε.1)).mono
    Ioo_subset_Ioc_self

lemma rootQuantile_monotoneOn (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon) :
    MonotoneOn (D.rootQuantile hM ε) (Ioo (0 : ℝ) 1) :=
  (step_monotoneOn (D.goodEpsilon_count_pos hM ε) _ (D.roots_spec ε.1 ε.2.1).1.monotone).mono
    Ioo_subset_Ioc_self

/-- The exact complete finite label moment, with actual normalization. -/
theorem labelQuantile_integral (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon)
    (F : ℝ → ℝ) :
    (∫ t, F (D.labelQuantile hM ε t) ∂unitMeasure) =
      (1 / (D.quantumMass ε.1)) * ∑' m : ℤ,
        ε.1 * (occupation ε.1 D.E m : ℝ) * F (D.frequency m) := by
  have hn : Summable (fun m : ℤ => (occupation ε.1 D.E m : ℝ) * F (D.frequency m)) := by
    apply summable_of_hasFiniteSupport
    apply (occupation_finite_support_all D.E D.nonnegative D.mass_summable ε.1).subset
    intro m hm
    exact fun hz => hm (by
      change (occupation ε.1 D.E m : ℝ) * F (D.frequency m) = 0
      rw [hz, Nat.cast_zero, zero_mul])
  change (∫ t, F (step (D.labels ε.1) t) ∂unitMeasure) = _
  rw [integral_step_comp (D.goodEpsilon_count_pos hM ε), D.labels_sum ε.1 F]
  have hsum : (∑' m : ℤ, ε.1 * (occupation ε.1 D.E m : ℝ) * F (D.frequency m)) =
      ε.1 * ∑' m : ℤ, (occupation ε.1 D.E m : ℝ) * F (D.frequency m) := by
    simpa only [mul_assoc] using hn.tsum_mul_left ε.1
  rw [hsum, D.quantumMass_eq]
  have hεne := ε.2.1.ne'
  have hNne : (D.count ε.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (D.goodEpsilon_count_pos hM ε))
  field_simp

/-- The source global shift holds pointwise on the actual interval for the
    chosen monotone representatives, hence also almost everywhere. -/
theorem rootQuantile_global_bound (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon) :
    ∀ t ∈ Ioc (0 : ℝ) 1,
      |D.rootQuantile hM ε t - D.labelQuantile hM ε t| ≤ 2 * Real.sqrt (D.mass / D.L) := by
  intro t ht
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_cells (D.goodEpsilon_count_pos hM ε)).symm ▸ ht)
  change |step (D.roots ε.1 ε.2.1) t - step (D.labels ε.1) t| ≤ _
  rw [step_on_cell (D.goodEpsilon_count_pos hM ε) _ i hi,
    step_on_cell (D.goodEpsilon_count_pos hM ε) _ i hi]
  exact D.roots_global_displacement ε.1 ε.2.1 i


/-- Every fixed label moment is an actually summable source action moment. -/
def labelMoment (D : Actions) (r : ℝ) : ℝ := ∑' m : ℤ, |D.frequency m| ^ r * D.E m

lemma labelMoment_nonneg (D : Actions) (r : ℝ) : 0 ≤ D.labelMoment r :=
  tsum_nonneg (fun m => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (D.nonnegative m))

/-- Source S3-004's full-moment bound, before taking tails or limits. -/
theorem labelQuantile_power_integral_le (D : Actions) (hM : 0 < D.mass)
    (ε : D.GoodEpsilon) (r : ℝ) (hr : 0 ≤ r) :
    (∫ t, |D.labelQuantile hM ε t| ^ r ∂unitMeasure) ≤
      (2 / D.mass) * D.labelMoment r := by
  have hN : 0 < D.count ε.1 := D.goodEpsilon_count_pos hM ε
  have hQ : 0 < D.quantumMass ε.1 := (half_pos hM).trans_le ε.2.2
  have hsum := D.scaled_label_power_le ε.2.1 r hr
  change ε.1 * ∑ a : Fin (D.count ε.1), |D.labels ε.1 a| ^ r ≤ D.labelMoment r at hsum
  calc
    (∫ t, |D.labelQuantile hM ε t| ^ r ∂unitMeasure) =
        (ε.1 * ∑ a : Fin (D.count ε.1), |D.labels ε.1 a| ^ r) / D.quantumMass ε.1 := by
      change (∫ t, (fun x : ℝ => |x| ^ r) (step (D.labels ε.1) t) ∂unitMeasure) = _
      rw [integral_step_comp hN (D.labels ε.1) (fun x : ℝ => |x| ^ r), D.quantumMass_eq]
      have hεne := ε.2.1.ne'
      have hNne : (D.count ε.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      field_simp
    _ ≤ D.labelMoment r / D.quantumMass ε.1 := div_le_div_of_nonneg_right hsum hQ.le
    _ ≤ D.labelMoment r / (D.mass / 2) :=
      div_le_div_of_nonneg_left (D.labelMoment_nonneg r) (half_pos hM) ε.2.2
    _ = (2 / D.mass) * D.labelMoment r := by field_simp

/-- A scalar consequence of the exact source shift; the harmless auxiliary
    factor 2^r gives the same full-moment/tail argument as the source. -/
lemma abs_rpow_le_of_abs_sub_le {x y C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hxy : |x - y| ≤ C) : |x| ^ r ≤ (2 : ℝ) ^ r * (|y| ^ r + C ^ r) := by
  have hx : |x| ≤ |y| + C := by
    have h := abs_add_le (x - y) y
    rw [sub_add_cancel] at h
    linarith only [h, hxy]
  by_cases hCy : C ≤ |y|
  · have hp : |x| ^ r ≤ (2 * |y|) ^ r :=
      Real.rpow_le_rpow (abs_nonneg _) (by linarith only [hx, hCy]) hr
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg y)] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_nonneg hC r)) (by positivity))
  · have hyC : |y| ≤ C := (lt_of_not_ge hCy).le
    have hp : |x| ^ r ≤ (2 * C) ^ r :=
      Real.rpow_le_rpow (abs_nonneg _) (by linarith only [hx, hyC]) hr
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hC] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg y) r)) (by positivity))

/-- Explicit source-derived bound, independent of epsilon on the actual small-epsilon tail. -/
def rootMomentBound (D : Actions) (r : ℝ) : ℝ :=
  (2 : ℝ) ^ r * ((2 / D.mass) * D.labelMoment r +
    (2 * Real.sqrt (D.mass / D.L)) ^ r)

lemma rootMomentBound_nonneg (D : Actions) (hM : 0 < D.mass) (r : ℝ) :
    0 ≤ D.rootMomentBound r := by
  apply mul_nonneg (by positivity)
  exact add_nonneg (mul_nonneg (div_nonneg (by norm_num) hM.le) (D.labelMoment_nonneg r))
    (Real.rpow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) _)

/-- Actual all-order root moments, with no Lp-bound or moment estimate assumed. -/
theorem rootQuantile_power_integral_le (D : Actions) (hM : 0 < D.mass)
    (ε : D.GoodEpsilon) (r : ℝ) (hr : 0 ≤ r) :
    (∫ t, |D.rootQuantile hM ε t| ^ r ∂unitMeasure) ≤ D.rootMomentBound r := by
  have hN := D.goodEpsilon_count_pos hM ε
  have hqr := (step_comp_memLp hN (D.roots ε.1 ε.2.1) (fun x => |x| ^ r) 1).integrable (by norm_num)
  have hpr := (step_comp_memLp hN (D.labels ε.1) (fun x => |x| ^ r) 1).integrable (by norm_num)
  let C : ℝ := 2 * Real.sqrt (D.mass / D.L)
  have hpoint : ∀ᵐ t ∂unitMeasure,
      |D.rootQuantile hM ε t| ^ r ≤
        (2 : ℝ) ^ r * (|D.labelQuantile hM ε t| ^ r + C ^ r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact abs_rpow_le_of_abs_sub_le (by dsimp [C]; positivity) hr
      (D.rootQuantile_global_bound hM ε t ht)
  have hi := integral_mono_ae hqr ((hpr.add (integrable_const (C ^ r))).const_mul ((2 : ℝ) ^ r)) hpoint
  rw [integral_const_mul] at hi
  simp only [Pi.add_apply] at hi
  rw [integral_add hpr (integrable_const (C ^ r)), integral_const] at hi
  simp only [probReal_univ, one_smul] at hi
  apply hi.trans
  have hadd : (∫ t, |D.labelQuantile hM ε t| ^ r ∂unitMeasure) + C ^ r ≤
      (2 / D.mass) * D.labelMoment r + C ^ r :=
    add_le_add (D.labelQuantile_power_integral_le hM ε r hr) (le_refl (C ^ r))
  simpa only [C, labelQuantile, rootMomentBound] using
    mul_le_mul_of_nonneg_left hadd (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)

/-- The actual uniform L2 bound required by the root compactness construction. -/
theorem rootQuantile_L2_bound (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon) :
    lpNorm (D.rootQuantile hM ε) 2 unitMeasure ≤ Real.sqrt (D.rootMomentBound 2) := by
  rw [lpNorm_two_eq_sqrt_integral_sq (D.rootQuantile_memLp hM ε 2)]
  apply Real.sqrt_le_sqrt
  simpa only [Real.rpow_two, sq_abs] using D.rootQuantile_power_integral_le hM ε 2 (by norm_num)



end Actions
end LiebLiniger.FixedPeriod.PhysicalQuantiles
