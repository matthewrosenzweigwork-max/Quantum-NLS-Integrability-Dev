/-
LLFP-S2-009, generic quantile layer (CONDITIONAL node, support-only, no ledger credit): for ANY Borel probability
measure `mu` on `R`, the increasing quantile `q = F_mu^{-1}` on `(0,1)` pushes Lebesgue measure on `(0,1)` to `mu`, and
Lebesgue measure on the cumulative interval `(mu(-oo,lo), mu(-oo,hi])` to `mu` restricted to `[lo,hi]`.
Mentions no spectral object and no contract.  Frozen source SHA-256
25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561 (l.433-437, `sp:eq:labelinterval`).
Aux names `LLFPCond_aux_S2009_*`, headlines `LLFPS2009_*`.
-/
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped ENNReal

/-- The increasing quantile `q : (0,1) -> R` of `mu`: the generalized inverse `q(t) = inf {r | t <= F_mu(r)}` of the
distribution function (junk value `0` off `(0,1)`; every statement integrates over `(0,1)` only). -/
def LLFPS2009Quantile (μ : Measure ℝ) (t : ℝ) : ℝ :=
  if t ∈ Ioo (0 : ℝ) 1 then sInf {r : ℝ | t ≤ cdf μ r} else 0

section Quantile

set_option linter.unusedSectionVars false

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The Galois property of the generalized inverse: for `t in (0,1)`, `q(t) <= r <-> t <= F(r)`. -/
theorem LLFPS2009_quantile_le_iff {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    LLFPS2009Quantile μ t ≤ r ↔ t ≤ cdf μ r := by
  unfold LLFPS2009Quantile
  simp only [ht, ↓reduceIte]
  have hS : {x | t ≤ cdf μ x}.Nonempty := by
    obtain ⟨x, hx⟩ := ((tendsto_order.1 (tendsto_cdf_atTop μ)).1 t ht.2).exists
    exact ⟨x, hx.le⟩
  have hB : BddBelow {x | t ≤ cdf μ x} := by
    obtain ⟨a, ha⟩ := eventually_atBot.1 ((tendsto_order.1 (tendsto_cdf_atBot μ)).2 t ht.1)
    refine ⟨a, fun x hx => ?_⟩
    by_contra hlt
    exact absurd (ha x (not_le.1 hlt).le) (not_lt.2 hx)
  have hmem : t ≤ cdf μ (sInf {x | t ≤ cdf μ x}) := by
    set c := sInf {x | t ≤ cdf μ x} with hc
    have hcont : Tendsto (cdf μ) (𝓝[>] c) (𝓝 (cdf μ c)) :=
      ((cdf μ).right_continuous c).mono Ioi_subset_Ici_self
    refine ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun x hx => ?_)
    obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hS hx
    exact hs.trans (monotone_cdf μ hsx.le)
  constructor
  · intro h
    exact hmem.trans (monotone_cdf μ h)
  · intro h
    exact csInf_le hB h

theorem LLFPS2009_quantile_measurable : Measurable (LLFPS2009Quantile μ) := by
  refine measurable_of_Iic fun r => ?_
  have h : LLFPS2009Quantile μ ⁻¹' Iic r =
      (Ioo (0 : ℝ) 1 ∩ Iic (cdf μ r)) ∪ ((Ioo (0 : ℝ) 1)ᶜ ∩ {_t | 0 ≤ r}) := by
    ext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, ht, true_and, mem_compl_iff,
        not_true_eq_false, false_and, or_false]
      exact LLFPS2009_quantile_le_iff μ ht r
    · simp [LLFPS2009Quantile, ht]
  rw [h]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

/-- `q` is nondecreasing on `(0,1)`. -/
theorem LLFPS2009_quantile_monotoneOn : MonotoneOn (LLFPS2009Quantile μ) (Ioo (0 : ℝ) 1) := by
  intro t ht t' ht' htt'
  rw [LLFPS2009_quantile_le_iff μ ht]
  exact htt'.trans ((LLFPS2009_quantile_le_iff μ ht' _).1 le_rfl)

theorem LLFPCond_aux_S2009_volume_Ioo_inter_Iic (a b c : ℝ) :
    volume (Ioo a b ∩ Iic c) = ENNReal.ofReal (min c b - a) := by
  by_cases hcb : b ≤ c
  · have : Ioo a b ∩ Iic c = Ioo a b := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_Iic, and_iff_left_iff_imp]
      intro h
      exact (h.2.le).trans hcb
    rw [this, Real.volume_Ioo, min_eq_right hcb]
  · have hcb' : c < b := not_le.1 hcb
    have : Ioo a b ∩ Iic c = Ioc a c := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3.trans_lt hcb'⟩, h3⟩
    rw [this, Real.volume_Ioc, min_eq_left hcb'.le]

/-- Measure of a sublevel set of `q` inside `(a,b) ⊂ (0,1)`: `|{t in (a,b) | q(t) <= r}| = (min(F(r),b) - a)^+`. -/
theorem LLFPCond_aux_S2009_preimage_volume {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (r : ℝ) :
    volume (LLFPS2009Quantile μ ⁻¹' Iic r ∩ Ioo a b) = ENNReal.ofReal (min (cdf μ r) b - a) := by
  rw [← LLFPCond_aux_S2009_volume_Ioo_inter_Iic]
  congr 1
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, (LLFPS2009_quantile_le_iff μ ⟨ha.trans_lt h2.1, h2.2.trans_le hb⟩ r).1 h1⟩
  · rintro ⟨h2, h1⟩
    exact ⟨(LLFPS2009_quantile_le_iff μ ⟨ha.trans_lt h2.1, h2.2.trans_le hb⟩ r).2 h1, h2⟩

/-- **The quantile pushes Lebesgue measure on `(0,1)` to `mu`.** -/
theorem LLFPS2009_quantile_map :
    Measure.map (LLFPS2009Quantile μ) (volume.restrict (Ioo (0 : ℝ) 1)) = μ := by
  have hq := LLFPS2009_quantile_measurable μ
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  refine Measure.ext_of_Iic _ _ fun r => ?_
  rw [Measure.map_apply hq measurableSet_Iic, Measure.restrict_apply (hq measurableSet_Iic),
    LLFPCond_aux_S2009_preimage_volume μ le_rfl le_rfl r, min_eq_left (cdf_le_one μ r), sub_zero,
    ofReal_cdf]

/-- **The quantile pushes Lebesgue measure on the cumulative interval `(mu(-oo,lo), mu(-oo,hi])` to `mu` restricted to
`[lo,hi]`** (`lo <= hi`; `a = mu(-oo,lo)`, `b = mu(-oo,hi]`). -/
theorem LLFPS2009_quantile_map_Icc {lo hi a b : ℝ} (hlohi : lo ≤ hi)
    (ha : (μ (Iio lo)).toReal = a) (hb : (μ (Iic hi)).toReal = b) :
    Measure.map (LLFPS2009Quantile μ) (volume.restrict (Ioo a b)) = μ.restrict (Icc lo hi) := by
  have hq := LLFPS2009_quantile_measurable μ
  have ha0 : 0 ≤ a := ha ▸ ENNReal.toReal_nonneg
  have hb1 : b ≤ 1 := hb ▸ (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
  have hfin : ∀ s : Set ℝ, μ s ≠ ⊤ := fun s => measure_ne_top μ s
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  have hcdf : ∀ s : ℝ, cdf μ s = (μ (Iic s)).toReal := fun s => cdf_eq_real μ s
  refine Measure.ext_of_Iic _ _ fun r => ?_
  rw [Measure.map_apply hq measurableSet_Iic, Measure.restrict_apply (hq measurableSet_Iic),
    LLFPCond_aux_S2009_preimage_volume μ ha0 hb1 r, Measure.restrict_apply measurableSet_Iic]
  by_cases hr : r < lo
  · have h0 : Iic r ∩ Icc lo hi = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hx hlo
      exact absurd (hx.trans_lt hr) (not_lt.2 hlo)
    rw [h0, measure_empty]
    refine ENNReal.ofReal_eq_zero.2 ?_
    have : cdf μ r ≤ a := by
      rw [hcdf, ← ha]
      exact ENNReal.toReal_mono (hfin _) (measure_mono fun x hx => lt_of_le_of_lt hx hr)
    have := min_le_left (cdf μ r) b
    linarith
  · have hlr : lo ≤ r := not_lt.1 hr
    set s := min r hi with hs
    have hlos : lo ≤ s := le_min hlr hlohi
    have hset : Iic r ∩ Icc lo hi = Icc lo s := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, hs, le_min_iff]
      tauto
    have hunion : Iio lo ∪ Icc lo s = Iic s := by
      ext x
      simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]
      constructor
      · rintro (h | h)
        · exact (h.trans_le hlos).le
        · exact h.2
      · intro h
        by_cases hx : x < lo
        · exact Or.inl hx
        · exact Or.inr ⟨not_lt.1 hx, h⟩
    have hdisj : Disjoint (Iio lo) (Icc lo s) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact absurd hx' (not_and_of_not_left _ (not_le.2 hx))
    have hsum : μ (Iic s) = μ (Iio lo) + μ (Icc lo s) := by
      rw [← hunion, measure_union hdisj measurableSet_Icc]
    have hcs : cdf μ s = min (cdf μ r) b := by
      rw [hs, (monotone_cdf μ).map_min, hcdf hi, hb]
    have hreal : (μ (Icc lo s)).toReal = cdf μ s - a := by
      rw [hcdf s, ← ha, hsum, ENNReal.toReal_add (hfin _) (hfin _)]
      ring
    rw [hset, ← hcs, ← hreal, ENNReal.ofReal_toReal (hfin _)]

/-- `q(t)` lies in `[lo,hi]` for a.e. `t` in the cumulative interval of `[lo,hi]`. -/
theorem LLFPS2009_quantile_ae_mem_Icc {lo hi a b : ℝ} (hlohi : lo ≤ hi)
    (ha : (μ (Iio lo)).toReal = a) (hb : (μ (Iic hi)).toReal = b) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)), LLFPS2009Quantile μ t ∈ Icc lo hi := by
  have hq := LLFPS2009_quantile_measurable μ
  have hmap := LLFPS2009_quantile_map_Icc μ hlohi ha hb
  rw [ae_iff]
  have h0 : (volume.restrict (Ioo a b)) (LLFPS2009Quantile μ ⁻¹' (Icc lo hi)ᶜ) = 0 := by
    rw [← Measure.map_apply hq measurableSet_Icc.compl, hmap, Measure.restrict_apply measurableSet_Icc.compl]
    simp
  exact h0

end Quantile

end LiebLiniger.FixedPeriod.Conditional
