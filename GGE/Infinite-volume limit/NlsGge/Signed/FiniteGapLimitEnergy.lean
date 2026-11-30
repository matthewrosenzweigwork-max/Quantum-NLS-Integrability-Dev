import NlsGge.Signed.EnsembleTransportSpectral
import NlsGge.Atomic.I.I038FiniteGap
import NlsGge.Measure.FiniteGaussian
import NlsGge.Measure.ActualCountableGaussianFiniteRestriction
import NlsGge.Spectral.ActualSpectralRemainderE02_38
import NlsGge.Birkhoff.S03Measure38b

/-! CP7 FP-04 (M2): the finite-gap energy identity `E_{S,L}(Φ_L⁻¹ z) = ∑_{n∈Λ} S(2πn/L)|z_n|² + R_{S,L}` on the actual
finite-gap chart fields, and the resulting identification of the finite-gap normalizers.  No FP-03 input: finite-gap
fields have finitely many nondegenerate gaps. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.Signed.Periodic.FiniteGap CP7PhysicalPeriodProbe

/-- Physical spectral remainder `R_{S,L}` through the unit class `w` of the physical field:
`(2/(πL)) ∑ₙ ∫_{g_n}[S(2x/L) − S(2πn/L)] v(x) dx`. -/
def remainderTermFP (S : ℝ → ℝ) (L : ℝ) (w : PhysicalL2) (n : ℤ) : ℝ :=
  (2 / (Real.pi * L)) *
    ∫ x in (actualGapLowerAllE02_38 w n)..(actualGapUpperAllE02_38 w n),
      (S (2 * x / L) - S (2 * Real.pi * n / L)) * actualGapHeightE02_38 w x

/-- `R_{S,L}(w) = ∑ₙ remainderTermFP`; a genuine sum only where the theorem asserts summability. -/
def remainderLFP (S : ℝ → ℝ) (L : ℝ) (w : PhysicalL2) : ℝ := ∑' n : ℤ, remainderTermFP S L w n

/-- Relative finite-gap normalizer `Z^{fg}_{S;S,L,Λ} = Z^{fg}_{S,L,Λ} / ∏_{n∈Λ}(π/S(2πn/L))`. -/
def finiteGapRelNorm (σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (hE : FiniteGapEnergySummable σ L hL Λ) : ℝ :=
  (finiteGapPartition σ L hL Λ hE).toReal / ∏ n ∈ Λ, (Real.pi / evenSeries σ (2 * Real.pi * n / L))

theorem action_formula (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (n : ℤ) :
    physicalAction L u n = (2 / (Real.pi * L)) *
      ∫ x in (actualGapLowerAllE02_38 (unitL2 L u) n)..(actualGapUpperAllE02_38 (unitL2 L u) n),
        actualGapHeightE02_38 (unitL2 L u) x := by
  obtain ⟨-, h⟩ := physical_gap_action L hL u n
  rw [h]
  unfold gapLower gapUpper
  have hLne : L ≠ 0 := hL.ne'
  have hc : ∫ x in (actualGapLowerAllE02_38 (unitL2 L u) n / L)..(actualGapUpperAllE02_38 (unitL2 L u) n / L),
      physicalHeight L u x = L⁻¹ * (L⁻¹ * ∫ y in (actualGapLowerAllE02_38 (unitL2 L u) n)..
        (actualGapUpperAllE02_38 (unitL2 L u) n), actualGapHeightE02_38 (unitL2 L u) y) := by
    simp_rw [physicalHeight_eq_unit_height L hL u]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun y => actualGapHeightE02_38 (unitL2 L u) y) hLne,
      mul_div_cancel₀ _ hLne, mul_div_cancel₀ _ hLne]
    simp
  rw [hc]
  field_simp

theorem remainderTerm_eq (S : ℝ → ℝ) (hS : Continuous S) (L : ℝ) (w : PhysicalL2) (n : ℤ) :
    remainderTermFP S L w n =
      (2 / (Real.pi * L)) * (∫ x in (actualGapLowerAllE02_38 w n)..(actualGapUpperAllE02_38 w n),
          S (2 * x / L) * actualGapHeightE02_38 w x) -
      S (2 * Real.pi * n / L) * ((2 / (Real.pi * L)) *
        ∫ x in (actualGapLowerAllE02_38 w n)..(actualGapUpperAllE02_38 w n), actualGapHeightE02_38 w x) := by
  have hh := continuous_actualGapHeightE02_38 w
  have h1 : Continuous (fun x : ℝ => S (2 * x / L) * actualGapHeightE02_38 w x) :=
    (hS.comp (by fun_prop)).mul hh
  have h2 : Continuous (fun x : ℝ => S (2 * Real.pi * n / L) * actualGapHeightE02_38 w x) :=
    continuous_const.mul hh
  unfold remainderTermFP
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  ring

theorem continuous_evenSeries_convex {p b : ℝ} {σ : ℕ → ℝ} (hp : 0 < p) (hσ : IsConvexReference p b σ) :
    Continuous (evenSeries σ) := by
  obtain ⟨B, η, hW⟩ := hσ
  exact (contDiff_evenSeries σ (NlsGge.Signed.summable_abs_mul_pow_of_bound hp σ hW.2.2.1)).continuous

/-- `E_{S,L}(u) = (2/(πL)) ∫ S(2x/L) v(x) dx` for finite-gap fields (unit height `v`). -/
theorem energyOf_eq_unit_integral {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (hfg : NlsGge.ThirdConsultation.finiteGap (unitL2 L u)) :
    energyOf σ L u = (2 / (Real.pi * L)) *
      ∫ x : ℝ, evenSeries σ (2 * x / L) * actualGapHeightE02_38 (unitL2 L u) x := by
  obtain ⟨B, η, hW⟩ := hσ
  have hs := finiteGap_absSummable hp L hL u hfg σ B hW.2.2.1
  obtain ⟨-, -, hE⟩ := spectral_energy_of_summable hp hb L hL u σ B hW.2.2.1 hs
  rw [hE]
  have hpi := Real.pi_pos
  have hc : 0 < 2 * L / Real.pi := by positivity
  have hemb : MeasurableEmbedding (fun lam : ℝ => 2 * lam) :=
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).measurableEmbedding
  have hmeas : Measurable (fun lam : ℝ => ENNReal.ofReal ((2 * L / Real.pi) * physicalHeight L u lam)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul (continuous_physicalHeight L hL u)).measurable
  have hsm : ∀ lam, (ENNReal.ofReal ((2 * L / Real.pi) * physicalHeight L u lam)).toReal =
      (2 * L / Real.pi) * physicalHeight L u lam := fun lam =>
    ENNReal.toReal_ofReal (mul_nonneg hc.le (physicalHeight_nonneg L hL u lam))
  unfold spectralMeasure
  rw [hemb.integral_map, integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [hsm, smul_eq_mul]
  set g : ℝ → ℝ := fun x => evenSeries σ (2 * x / L) * actualGapHeightE02_38 (unitL2 L u) x with hg
  have hcomp := Measure.integral_comp_mul_left g L
  have hpt : ∀ lam : ℝ, (2 * L / Real.pi * physicalHeight L u lam) * evenSeries σ (2 * lam) =
      (2 / Real.pi) * g (L * lam) := by
    intro lam
    simp only [hg, physicalHeight_eq_unit_height L hL u]
    have : 2 * (L * lam) / L = 2 * lam := by field_simp
    rw [this]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, hcomp, abs_of_pos (inv_pos.mpr hL), smul_eq_mul]
  field_simp

theorem chart_action (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) (n : ℤ) :
    physicalAction L (finiteGapChart L hL Λ z) n = ‖extZeroFun Λ z n‖ ^ 2 := by
  unfold physicalAction physicalPhi
  rw [chart_unitL2, chart_coordinates L hL Λ z n]

/-- The spectral remainder of a finite-gap chart field: genuinely summable, and equal to
`E_{S,L}(Φ_L⁻¹ z) − ∑_{n∈Λ} S(2πn/L)|z_n|²`. -/
theorem remainder_identity {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) :
    Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L (unitChartL2 L Λ z) n|) ∧
    remainderLFP (evenSeries σ) L (unitChartL2 L Λ z) =
      energyOf σ L (finiteGapChart L hL Λ z) - ∑ i : Λ, evenSeries σ (2 * Real.pi * (i : ℤ) / L) * ‖z i‖ ^ 2 := by
  have hSc := continuous_evenSeries_convex (by linarith : 0 < p) hσ
  set u := finiteGapChart L hL Λ z with hu
  have hwu : unitChartL2 L Λ z = unitL2 L u := (chart_unitL2 L hL Λ z).symm
  rw [hwu]
  have hfg : NlsGge.ThirdConsultation.finiteGap (unitL2 L u) := chart_finiteGap L hL Λ z
  have hfin' : {n : ℤ | actualGapLowerAllE02_38 (unitL2 L u) n ≠ actualGapUpperAllE02_38 (unitL2 L u) n}.Finite :=
    hfg
  have hlt : {n : ℤ | actualGapLowerAllE02_38 (unitL2 L u) n < actualGapUpperAllE02_38 (unitL2 L u) n}.Finite :=
    hfin'.subset fun n hn => ne_of_lt hn
  set F := hlt.toFinset with hF
  have hdeg : ∀ n ∉ F, actualGapLowerAllE02_38 (unitL2 L u) n = actualGapUpperAllE02_38 (unitL2 L u) n := by
    intro n hn
    have : ¬ (actualGapLowerAllE02_38 (unitL2 L u) n < actualGapUpperAllE02_38 (unitL2 L u) n) :=
      fun h => hn ((Set.Finite.mem_toFinset hlt).mpr h)
    exact le_antisymm (NlsGge.Birkhoff.actualGapLower_le_upper38' _ n) (not_lt.mp this)
  have hzero : ∀ n ∉ F, remainderTermFP (evenSeries σ) L (unitL2 L u) n = 0 := by
    intro n hn
    unfold remainderTermFP
    rw [hdeg n hn, intervalIntegral.integral_same, mul_zero]
  have hact0 : ∀ n ∉ F, physicalAction L u n = 0 := by
    intro n hn
    rw [action_formula L hL u n, hdeg n hn, intervalIntegral.integral_same, mul_zero]
  refine ⟨summable_of_ne_finset_zero (s := F) fun n hn => by simp [hzero n hn], ?_⟩
  unfold remainderLFP
  rw [tsum_eq_sum (s := F) hzero]
  have hpi := Real.pi_pos
  -- gap integrals sum to the full integral
  set W : ℝ → ℝ := fun y => evenSeries σ (y / L) with hW
  have hWc : Continuous W := hSc.comp (continuous_id.div_const L)
  have hsum := NlsGge.ThirdConsultation.I038F.sum_gapInt_eq W hWc (unitL2 L u) hlt
  have hI : ∑ n ∈ F, (2 / (Real.pi * L)) * ∫ x in (actualGapLowerAllE02_38 (unitL2 L u) n)..
      (actualGapUpperAllE02_38 (unitL2 L u) n), evenSeries σ (2 * x / L) * actualGapHeightE02_38 (unitL2 L u) x
      = energyOf σ L u := by
    rw [energyOf_eq_unit_integral hp hb hσ L hL u hfg]
    unfold NlsGge.Birkhoff.gapIntW38 at hsum
    rw [← Finset.mul_sum]
    have h2 : ∑ n ∈ F, ∫ x in (actualGapLowerAllE02_38 (unitL2 L u) n)..(actualGapUpperAllE02_38 (unitL2 L u) n),
        evenSeries σ (2 * x / L) * actualGapHeightE02_38 (unitL2 L u) x =
        ∫ l : ℝ, evenSeries σ (2 * l / L) * actualGapHeightE02_38 (unitL2 L u) l := by
      rw [← Finset.mul_sum] at hsum
      exact (mul_right_injective₀ (by positivity : (2 / Real.pi) ≠ 0)) hsum
    rw [h2]
  have hS : ∑ n ∈ F, evenSeries σ (2 * Real.pi * n / L) * physicalAction L u n =
      ∑ i : Λ, evenSeries σ (2 * Real.pi * (i : ℤ) / L) * ‖z i‖ ^ 2 := by
    have hext : ∀ n, physicalAction L u n = ‖extZeroFun Λ z n‖ ^ 2 := chart_action L hL Λ z
    simp_rw [hext]
    have h1 : ∑ n ∈ F, evenSeries σ (2 * Real.pi * n / L) * ‖extZeroFun Λ z n‖ ^ 2 =
        ∑ n ∈ F ∪ Λ, evenSeries σ (2 * Real.pi * n / L) * ‖extZeroFun Λ z n‖ ^ 2 := by
      refine Finset.sum_subset Finset.subset_union_left fun n hn hnF => ?_
      have := hact0 n hnF
      rw [hext] at this
      rw [this, mul_zero]
    have h2 : ∑ n ∈ Λ, evenSeries σ (2 * Real.pi * n / L) * ‖extZeroFun Λ z n‖ ^ 2 =
        ∑ n ∈ F ∪ Λ, evenSeries σ (2 * Real.pi * n / L) * ‖extZeroFun Λ z n‖ ^ 2 := by
      refine Finset.sum_subset Finset.subset_union_right fun n hn hnΛ => ?_
      have : extZeroFun Λ z n = 0 := by simp [extZeroFun, hnΛ]
      rw [this]; simp
    rw [h1, ← h2, ← Finset.sum_coe_sort Λ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [extZeroFun, i.2]
  have hterm : ∀ n ∈ F, remainderTermFP (evenSeries σ) L (unitL2 L u) n =
      (2 / (Real.pi * L)) * (∫ x in (actualGapLowerAllE02_38 (unitL2 L u) n)..
        (actualGapUpperAllE02_38 (unitL2 L u) n), evenSeries σ (2 * x / L) * actualGapHeightE02_38 (unitL2 L u) x) -
      evenSeries σ (2 * Real.pi * n / L) * physicalAction L u n := by
    intro n _
    rw [remainderTerm_eq _ hSc, action_formula L hL u n]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hI, hS]

end NlsGge.Signed.Periodic
