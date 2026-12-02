/-
LLFP-S2-009, provider-free core (CONDITIONAL node, support-only, no ledger credit): the quantile pushforwards and
the individual gap restrictions of the normalized reflected spectral measure, for an ARBITRARY `u in L^2(T_L)` whose
gap masses are `sigma_u(G_m) = E_m` and whose density has a finite second moment.  Source l.433-437 (`sp:eq:labelinterval`,
`sp:prop:minimizer`); frozen SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.

This module mentions no Birkhoff map and no contract.  Spectral input: F0-005/F0-012 (labelled gaps are the level sets
`Re k = n pi / L` of the monotone real part of the quasimomentum, so the labelled gaps are strictly ordered), F0-012
(`sigma_u(R) = sum_m sigma_u(G_m)`, mass-free bands), S2-003 (density bookkeeping).
Aux names `LLFPCond_aux_S2009_*`, headlines `LLFPS2009_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2003Density
import LiebLiniger.FixedPeriod.Conditional.S2009Quantile

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling

/-! ### Objects of the node -/

section Defs

variable (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))

/-- The probability measure `rho dr` with `rho(r) = (L/(pi M)) v_u(-r/2)` (`LLFPS2003Density`). -/
def LLFPS2009Rho (M : ℝ) : Measure ℝ :=
  volume.withDensity fun r => ENNReal.ofReal (LLFPS2003Density L u M r)

/-- The increasing quantile `q : (0,1) -> R` of `rho dr`. -/
def LLFPS2009Q (M : ℝ) : ℝ → ℝ := LLFPS2009Quantile (LLFPS2009Rho L u M)

end Defs

/-- The cumulative label intervals `J_m = (M^{-1} sum_{l<m} E_l, M^{-1} sum_{l<=m} E_l)` (source `sp:eq:labelinterval`),
`M = sum_m E_m`. -/
def LLFPS2009J (E : ℤ → ℝ) (m : ℤ) : Set ℝ :=
  Ioo ((∑' k : ℤ, E k)⁻¹ * ∑' l : Iio m, E l) ((∑' k : ℤ, E k)⁻¹ * ∑' l : Iic m, E l)

/-- The conclusion of the node for the field `u` and the labels `E` (`M = sum_m E_m`, `q` the increasing quantile of
`rho dr`, `G_m` the reflected gaps, `sigma = reflectedGapMeasure`):
1. `rho dr` is a probability measure; `q` is measurable and nondecreasing on `(0,1)`;
2. `q` pushes Lebesgue measure on `(0,1)` to `rho dr`, and `q in L^2(0,1)`;
3. for every `m`, `q` pushes Lebesgue measure on `J_m` to `M^{-1} sigma|_{G_m}`;
4. for every `m`, `q(t)` lies in the closure of `G_m` for a.e. `t in J_m`. -/
def LLFPS2009Conclusion (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ) : Prop :=
  IsProbabilityMeasure (LLFPS2009Rho L u (∑' k : ℤ, E k)) ∧
  Measurable (LLFPS2009Q L u (∑' k : ℤ, E k)) ∧
  MonotoneOn (LLFPS2009Q L u (∑' k : ℤ, E k)) (Ioo (0 : ℝ) 1) ∧
  Measure.map (LLFPS2009Q L u (∑' k : ℤ, E k)) (volume.restrict (Ioo (0 : ℝ) 1)) =
    LLFPS2009Rho L u (∑' k : ℤ, E k) ∧
  MemLp (LLFPS2009Q L u (∑' k : ℤ, E k)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
  (∀ m : ℤ, Measure.map (LLFPS2009Q L u (∑' k : ℤ, E k)) (volume.restrict (LLFPS2009J E m)) =
    ENNReal.ofReal (∑' k : ℤ, E k)⁻¹ • (reflectedGapMeasure L u).restrict (reflectedGap L u m)) ∧
  (∀ m : ℤ, ∀ᵐ t ∂(volume.restrict (LLFPS2009J E m)),
    LLFPS2009Q L u (∑' k : ℤ, E k) t ∈ closure (reflectedGap L u m))

/-! ### Ordering of the labelled gaps -/

section Order

variable (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))

/-- Reflected gaps are strictly ordered by their labels: `m < m'`, `r in G_m`, `r' in G_{m'}` give `r < r'`
(`Re k = n pi / L` on `g_n`, `Re k` nondecreasing, and the reflection `lambda -> -2 lambda` reverses the order). -/
theorem LLFPS2009_reflectedGap_lt {m m' : ℤ} (h : m < m') {r r' : ℝ}
    (hr : r ∈ reflectedGap L u m) (hr' : r' ∈ reflectedGap L u m') : r < r' := by
  have hL : 0 < L := Fact.out
  have hr1 : -r / 2 ∈ rescaledPeriodGap L u (-m) := by
    rwa [LLFPCond_aux_F12_reflectedGap_eq_preimage] at hr
  have hr2 : -r' / 2 ∈ rescaledPeriodGap L u (-m') := by
    rwa [LLFPCond_aux_F12_reflectedGap_eq_preimage] at hr'
  have h1 := rescaledPeriodRealPart_on_gap L u (-m) _ hr1
  have h2 := rescaledPeriodRealPart_on_gap L u (-m') _ hr2
  by_contra hle
  have hle' : -r / 2 ≤ -r' / 2 := by linarith [not_lt.1 hle]
  have h3 := rescaledPeriodRealPart_monotone L u hle'
  rw [h1, h2] at h3
  have hmm : (m : ℝ) < m' := by exact_mod_cast h
  have h4 : (((-m : ℤ) : ℝ)) * Real.pi ≤ (((-m' : ℤ) : ℝ)) * Real.pi := by
    have := mul_le_mul_of_nonneg_right h3 hL.le
    rwa [div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne'] at this
  push_cast at h4
  nlinarith [Real.pi_pos]

/-- Every reflected gap is a nonempty closed interval `[lo,hi]`. -/
theorem LLFPS2009_reflectedGap_Icc (m : ℤ) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ reflectedGap L u m = Icc lo hi := by
  refine ⟨_, _, ?_, LLFPF0012_reflectedGap_eq_Icc L u m⟩
  obtain ⟨x, hx⟩ := rescaledPeriodGap_nonempty L u (-m)
  have : -2 * x ∈ reflectedGap L u m := ⟨x, hx, rfl⟩
  rw [LLFPF0012_reflectedGap_eq_Icc] at this
  exact this.1.trans this.2

theorem LLFPCond_aux_S2009_measure_zero_off_gaps :
    reflectedGapMeasure L u (⋃ m : ℤ, reflectedGap L u m)ᶜ = 0 := by
  have hU : MeasurableSet (⋃ m : ℤ, reflectedGap L u m) :=
    MeasurableSet.iUnion (measurableSet_reflectedGap L u)
  rw [reflectedGapMeasure, withDensity_apply _ hU.compl]
  rw [setLIntegral_congr_fun hU.compl (g := fun _ => 0)]
  · simp
  · intro r hr
    simp only [LLFPCond_aux_F12_height_zero_off_gaps L u r hr, mul_zero, ENNReal.ofReal_zero]

end Order

/-! ### Measure of a union of gaps -/

/-- A measure that vanishes off the disjoint measurable sets `G_m` assigns to a measurable `s` the sum of the masses of
the gaps `G_l`, `l in I`, if `G_l ⊂ s` for `l in I` and `G_l ∩ s = ∅` for `l ∉ I`. -/
theorem LLFPCond_aux_S2009_measure_eq_tsum {μ : Measure ℝ} {G : ℤ → Set ℝ} (hG : ∀ m, MeasurableSet (G m))
    (hd : Pairwise (Function.onFun Disjoint G)) (hzero : μ (⋃ m, G m)ᶜ = 0) (I : Set ℤ) (s : Set ℝ)
    (h1 : ∀ l ∈ I, G l ⊆ s) (h2 : ∀ l ∉ I, Disjoint (G l) s) :
    μ s = ∑' l : I, μ (G l) := by
  have hdI : Pairwise (Function.onFun Disjoint fun l : I => G l) :=
    fun a b hab => hd (fun h => hab (Subtype.ext h))
  have hU : μ (⋃ l : I, G l) = ∑' l : I, μ (G l) := measure_iUnion hdI (fun l => hG l)
  refine le_antisymm ?_ ?_
  · calc μ s ≤ μ ((⋃ l : I, G l) ∪ (⋃ m, G m)ᶜ) := by
          refine measure_mono fun x hx => ?_
          by_cases hx' : x ∈ ⋃ m, G m
          · obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
            by_cases hlI : l ∈ I
            · exact Or.inl (mem_iUnion.2 ⟨⟨l, hlI⟩, hl⟩)
            · exact absurd hx ((Set.disjoint_left.1 (h2 l hlI)) hl)
          · exact Or.inr hx'
      _ ≤ μ (⋃ l : I, G l) + μ (⋃ m, G m)ᶜ := measure_union_le _ _
      _ = ∑' l : I, μ (G l) := by rw [hzero, add_zero, hU]
  · rw [← hU]
    exact measure_mono (iUnion_subset fun l => h1 l l.2)

/-! ### The core -/

section Core

variable (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))

theorem LLFPCond_aux_S2009_rho_eq_smul {M : ℝ} (hM : 0 < M) :
    LLFPS2009Rho L u M = ENNReal.ofReal M⁻¹ • reflectedGapMeasure L u := by
  have hm : Measurable fun r : ℝ => ENNReal.ofReal ((L / Real.pi) * rescaledPeriodHeight L u (-r / 2)) :=
    (continuous_const.mul ((LLFPCond_aux_F12_height_continuous L u).comp
      ((continuous_neg).div_const 2))).measurable.ennreal_ofReal
  unfold LLFPS2009Rho reflectedGapMeasure
  rw [← withDensity_smul _ hm]
  congr 1
  funext r
  rw [LLFPCond_aux_S2003_density_eq, ENNReal.ofReal_mul (inv_nonneg.2 hM.le)]
  rfl

/-- The total mass of `sigma_u` from the gap masses. -/
theorem LLFPCond_aux_S2009_total_mass {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m)) :
    reflectedGapMeasure L u univ = ENNReal.ofReal (∑' m : ℤ, E m) := by
  rw [LLFPF0012_total_mass, tsum_congr hgap, ENNReal.ofReal_tsum_of_nonneg hE hs]

theorem LLFPCond_aux_S2009_isProb {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E)
    (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m)) :
    IsProbabilityMeasure (LLFPS2009Rho L u (∑' m : ℤ, E m)) := by
  refine ⟨?_⟩
  rw [LLFPS2009Rho, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact LLFPCond_aux_S2003_lintegral_density hM (LLFPCond_aux_S2009_total_mass L u hE hs hgap)

/-- Mass of `rho dr` on the gap `G_m`: `E_m / M`. -/
theorem LLFPCond_aux_S2009_rho_gap {E : ℤ → ℝ} (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (hE : ∀ m, 0 ≤ E m) (m : ℤ) :
    LLFPS2009Rho L u (∑' k : ℤ, E k) (reflectedGap L u m) =
      ENNReal.ofReal ((∑' k : ℤ, E k)⁻¹ * E m) := by
  rw [LLFPCond_aux_S2009_rho_eq_smul L u hM, Measure.smul_apply, hgap, smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.2 hM.le)]

/-- `rho dr(-oo, lo)` and `rho dr(-oo, hi]` are the cumulative label sums, for `G_m = [lo,hi]`. -/
theorem LLFPCond_aux_S2009_cumulative {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E)
    (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (m : ℤ) {lo hi : ℝ} (hlohi : lo ≤ hi) (hG : reflectedGap L u m = Icc lo hi) :
    (LLFPS2009Rho L u (∑' k : ℤ, E k) (Iio lo)).toReal = (∑' k : ℤ, E k)⁻¹ * ∑' l : Iio m, E l ∧
    (LLFPS2009Rho L u (∑' k : ℤ, E k) (Iic hi)).toReal = (∑' k : ℤ, E k)⁻¹ * ∑' l : Iic m, E l := by
  have hM0 : 0 ≤ (∑' k : ℤ, E k)⁻¹ := inv_nonneg.2 hM.le
  have hpd : Pairwise (Function.onFun Disjoint fun m : ℤ => reflectedGap L u m) :=
    fun a b h => LLFPF0012_reflectedGap_disjoint L u h
  have hzero : LLFPS2009Rho L u (∑' k : ℤ, E k) (⋃ m : ℤ, reflectedGap L u m)ᶜ = 0 := by
    rw [LLFPCond_aux_S2009_rho_eq_smul L u hM, Measure.smul_apply,
      LLFPCond_aux_S2009_measure_zero_off_gaps, smul_zero]
  have hlo : lo ∈ reflectedGap L u m := by rw [hG]; exact ⟨le_rfl, hlohi⟩
  have hhi : hi ∈ reflectedGap L u m := by rw [hG]; exact ⟨hlohi, le_rfl⟩
  have key : ∀ (I : Set ℤ) (s : Set ℝ), (∀ l ∈ I, reflectedGap L u l ⊆ s) →
      (∀ l ∉ I, Disjoint (reflectedGap L u l) s) →
      (LLFPS2009Rho L u (∑' k : ℤ, E k) s).toReal = (∑' k : ℤ, E k)⁻¹ * ∑' l : I, E l := by
    intro I s h1 h2
    rw [LLFPCond_aux_S2009_measure_eq_tsum (measurableSet_reflectedGap L u) hpd hzero I s h1 h2,
      tsum_congr fun l : I => LLFPCond_aux_S2009_rho_gap L u hM hgap hE l,
      ← ENNReal.ofReal_tsum_of_nonneg (fun l : I => mul_nonneg hM0 (hE l))
        ((hs.subtype I).mul_left _),
      ENNReal.toReal_ofReal (tsum_nonneg fun l : I => mul_nonneg hM0 (hE l)), tsum_mul_left]
  constructor
  · refine key (Iio m) (Iio lo) (fun l hl x hx => ?_) (fun l hl => ?_)
    · exact LLFPS2009_reflectedGap_lt L u hl hx hlo
    · rw [Set.disjoint_left]
      intro x hx hxlo
      rcases (not_lt.1 (by simpa using hl) : m ≤ l).eq_or_lt with h | h
      · subst h
        rw [hG] at hx
        exact absurd hxlo (not_lt.2 hx.1)
      · exact absurd (LLFPS2009_reflectedGap_lt L u h hlo hx) (not_lt.2 hxlo.le)
  · refine key (Iic m) (Iic hi) (fun l hl x hx => ?_) (fun l hl => ?_)
    · rcases (show l ≤ m from hl).eq_or_lt with h | h
      · subst h
        rw [hG] at hx
        exact hx.2
      · exact (LLFPS2009_reflectedGap_lt L u h hx hhi).le
    · rw [Set.disjoint_left]
      intro x hx hxhi
      exact absurd (LLFPS2009_reflectedGap_lt L u (not_le.1 hl) hhi hx) (not_lt.2 hxhi)

/-- **The core** (contract-free).  For `u in L^2(T_L)`, nonnegative summable labels `E` with `M = sum E > 0`, gap masses
`sigma_u(G_m) = E_m` and finite second moment of `rho`, every clause of `LLFP-S2-009` holds. -/
theorem LLFPS2009_core {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (hint : Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u (∑' m : ℤ, E m) r)) :
    LLFPS2009Conclusion L u E := by
  have hP := LLFPCond_aux_S2009_isProb L u hE hs hM hgap
  have hq := LLFPS2009_quantile_measurable (LLFPS2009Rho L u (∑' k : ℤ, E k))
  have hmap := LLFPS2009_quantile_map (LLFPS2009Rho L u (∑' k : ℤ, E k))
  refine ⟨hP, hq, LLFPS2009_quantile_monotoneOn _, hmap, ?_, ?_, ?_⟩
  · have hid : MemLp (fun r : ℝ => r) 2 (LLFPS2009Rho L u (∑' k : ℤ, E k)) := by
      rw [memLp_two_iff_integrable_sq (f := fun r : ℝ => r) measurable_id.aestronglyMeasurable]
      exact (LLFPCond_aux_S2003_withDensity_integral (LLFPCond_aux_S2003_density_nonneg hM)
        (LLFPCond_aux_S2003_density_continuous _) (fun r => r ^ 2)).1.2
        (by simpa only [mul_comm] using hint)
    have hid' : MemLp (fun r : ℝ => r) 2
        (Measure.map (LLFPS2009Quantile (LLFPS2009Rho L u (∑' k : ℤ, E k)))
          (volume.restrict (Ioo (0 : ℝ) 1))) := by
      rw [hmap]; exact hid
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hq.aemeasurable).1 hid'
  · intro m
    obtain ⟨lo, hi, hlohi, hG⟩ := LLFPS2009_reflectedGap_Icc L u m
    obtain ⟨ha, hb⟩ := LLFPCond_aux_S2009_cumulative L u hE hs hM hgap m hlohi hG
    have h := LLFPS2009_quantile_map_Icc (LLFPS2009Rho L u (∑' k : ℤ, E k)) hlohi ha hb
    rw [← hG] at h
    rw [LLFPS2009J]
    exact h.trans (by rw [LLFPCond_aux_S2009_rho_eq_smul L u hM, Measure.restrict_smul])
  · intro m
    obtain ⟨lo, hi, hlohi, hG⟩ := LLFPS2009_reflectedGap_Icc L u m
    obtain ⟨ha, hb⟩ := LLFPCond_aux_S2009_cumulative L u hE hs hM hgap m hlohi hG
    have h := LLFPS2009_quantile_ae_mem_Icc (LLFPS2009Rho L u (∑' k : ℤ, E k)) hlohi ha hb
    rw [← hG] at h
    rw [LLFPS2009J]
    filter_upwards [h] with t ht
    exact subset_closure ht

end Core

end LiebLiniger.FixedPeriod.Conditional
