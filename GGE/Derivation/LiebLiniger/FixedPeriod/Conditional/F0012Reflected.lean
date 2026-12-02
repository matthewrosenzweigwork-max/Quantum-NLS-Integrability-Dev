/-
LLFP-F0-012, spectral core (support-only, no ledger credit): the reflected gap measure
`sigma_u(dr) = (L/pi) v_u(-r/2) dr` and the reflected gaps `G_m = -2 g_{-m}` (source l.102-111,
`sp:eq:sigma`), for an ARBITRARY `u in L^2(T_L)`.  This module mentions no Birkhoff map and no contract:

* `LLFPF0012_gap_measure`   : `sigma_u(G_m) = ofReal ((2L/pi) * int_{g_{-m}} v_u)` (the height formula of F0-007);
* `LLFPF0012_total_mass`    : `sigma_u(R) = sum_m sigma_u(G_m)` (gaps disjoint, `v_u = 0` off the gaps);
* `LLFPF0012_reflectedGap_eq_Icc` : the reflection reverses the endpoint order, `G_m = [-2 hi, -2 lo]`.

Objects: the F0-005 period-`L` height `rescaledPeriodHeight` (= `Im` of the upper boundary value of the
period-`L` quasimomentum, `rescaledPeriodBoundary_im`) and the closed labelled gaps `rescaledPeriodGap`.
Frozen source SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.
-/
import LiebLiniger.FixedPeriod.Quantum.PeriodMonodromyRescalingWhole
import NlsGge.Spectral.ActualGapHeightHolderE02_38
import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling

section Spectral

variable (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))

/-- The reflected gap measure `sigma_u(dr) = (L/pi) v_u(-r/2) dr` on `R` (source `sp:eq:sigma`).  The density is
nonnegative (`v_u >= 0`), so the `ofReal` is the identity on it. -/
def reflectedGapMeasure : Measure ℝ :=
  volume.withDensity (fun r => ENNReal.ofReal ((L / Real.pi) * rescaledPeriodHeight L u (-r / 2)))

/-- The reflected gap `G_m = -2 g_{-m}`: the image of the closed labelled gap `g_{-m}` under `lambda |-> -2 lambda`
(source `sp:eq:sigma`; hazard: the index is `-m` and the endpoints are reversed). -/
def reflectedGap (m : ℤ) : Set ℝ :=
  (fun x : ℝ => -2 * x) '' rescaledPeriodGap L u (-m)

theorem LLFPCond_aux_F12_height_eq :
    rescaledPeriodHeight L u =
      fun x => actualGapHeightE02_38 (periodRescaledPhysicalPotential L u) (L * x) / L := by
  funext x
  exact rescaledPeriodHeight_eq_unit L u x

theorem LLFPCond_aux_F12_height_continuous : Continuous (rescaledPeriodHeight L u) := by
  rw [LLFPCond_aux_F12_height_eq]
  exact ((continuous_actualGapHeightE02_38 _).comp (continuous_const.mul continuous_id)).div_const L

theorem LLFPCond_aux_F12_height_nonneg (x : ℝ) : 0 ≤ rescaledPeriodHeight L u x := by
  rw [rescaledPeriodHeight_eq_unit]
  exact div_nonneg (actualGapHeightE02_38_nonneg _ _) (Fact.out : 0 < L).le

theorem LLFPCond_aux_F12_reflectedGap_eq_preimage (m : ℤ) :
    reflectedGap L u m = (fun r : ℝ => -r / 2) ⁻¹' rescaledPeriodGap L u (-m) := by
  ext r
  simp only [reflectedGap, mem_image, mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    convert hx using 2
    ring
  · intro h
    exact ⟨-r / 2, h, by ring⟩

theorem LLFPCond_aux_F12_measurableSet_gap (n : ℤ) : MeasurableSet (rescaledPeriodGap L u n) := by
  unfold rescaledPeriodGap
  exact measurableSet_Icc

theorem measurableSet_reflectedGap (m : ℤ) : MeasurableSet (reflectedGap L u m) := by
  rw [LLFPCond_aux_F12_reflectedGap_eq_preimage]
  exact (measurable_id.neg.div_const 2) (LLFPCond_aux_F12_measurableSet_gap L u (-m))

/-- Endpoint reversal: `G_m = [-2 hi_{-m}, -2 lo_{-m}]`, where `lo_n/L, hi_n/L` are the endpoints of the
period-`L` gap `g_n`.  The order of the endpoints is reversed by the reflection. -/
theorem LLFPF0012_reflectedGap_eq_Icc (m : ℤ) :
    reflectedGap L u m =
      Icc (-2 * (actualGapUpperAllE02_38 (periodRescaledPhysicalPotential L u) (-m) / L))
        (-2 * (actualGapLowerAllE02_38 (periodRescaledPhysicalPotential L u) (-m) / L)) := by
  rw [LLFPCond_aux_F12_reflectedGap_eq_preimage]
  ext r
  simp only [mem_preimage, rescaledPeriodGap, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- Distinct labels give disjoint reflected gaps (the labelled gaps are the level sets `Re k = n pi / L`). -/
theorem LLFPF0012_reflectedGap_disjoint {m m' : ℤ} (h : m ≠ m') :
    Disjoint (reflectedGap L u m) (reflectedGap L u m') := by
  rw [Set.disjoint_left]
  intro r hr hr'
  rw [LLFPCond_aux_F12_reflectedGap_eq_preimage] at hr hr'
  have h1 := rescaledPeriodRealPart_on_gap L u (-m) _ hr
  have h2 := rescaledPeriodRealPart_on_gap L u (-m') _ hr'
  rw [h1] at h2
  have hL : 0 < L := Fact.out
  have h3 : ((-m : ℤ) : ℝ) = ((-m' : ℤ) : ℝ) := by
    have := Real.pi_pos
    field_simp at h2
    exact h2
  exact h (by exact_mod_cast neg_injective (by exact_mod_cast h3))

/-- Off the union of the reflected gaps the density of `sigma_u` vanishes (`v_u = 0` on bands and at endpoints). -/
theorem LLFPCond_aux_F12_height_zero_off_gaps (r : ℝ) (hr : r ∉ ⋃ m : ℤ, reflectedGap L u m) :
    rescaledPeriodHeight L u (-r / 2) = 0 := by
  by_contra hne
  have hL : 0 < L := Fact.out
  set q := periodRescaledPhysicalPotential L u with hq
  have hH : actualGapHeightE02_38 q (L * (-r / 2)) ≠ 0 := by
    intro h0
    apply hne
    rw [rescaledPeriodHeight_eq_unit, h0, zero_div]
  obtain ⟨n, hn⟩ := actualGapHeight_mem_gap_of_ne_zero_E02_38 q _ hH
  apply hr
  refine mem_iUnion.mpr ⟨-n, ?_⟩
  rw [LLFPCond_aux_F12_reflectedGap_eq_preimage, mem_preimage, neg_neg]
  unfold rescaledPeriodGap
  constructor
  · exact (div_le_iff₀ hL).mpr (by linarith [hn.1])
  · exact (le_div_iff₀ hL).mpr (by linarith [hn.2])

/-- `sigma_u(G_m) = ofReal ((2L/pi) int_{g_{-m}} v_u)`: the change of variables `r = -2 lambda` (absolute
Jacobian `2`) in the positive measure integral. -/
theorem LLFPF0012_gap_measure (m : ℤ) :
    reflectedGapMeasure L u (reflectedGap L u m) =
      ENNReal.ofReal ((2 * L / Real.pi) * ∫ x in rescaledPeriodGap L u (-m), rescaledPeriodHeight L u x) := by
  have hpi := Real.pi_pos
  have hL : 0 < L := Fact.out
  set g := rescaledPeriodGap L u (-m) with hg
  have hgm : MeasurableSet g := LLFPCond_aux_F12_measurableSet_gap L u (-m)
  rw [reflectedGapMeasure, withDensity_apply _ (measurableSet_reflectedGap L u m)]
  unfold reflectedGap
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x : ℝ => -2 * x) (f' := fun _ => -2) hgm
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul (-2 : ℝ)).hasDerivWithinAt)
    (fun x _ y _ hxy => by simpa using hxy)]
  have hcongr : ∀ x ∈ g, ENNReal.ofReal |(-2 : ℝ)| *
      ENNReal.ofReal ((L / Real.pi) * rescaledPeriodHeight L u (-(-2 * x) / 2)) =
        ENNReal.ofReal ((2 * L / Real.pi) * rescaledPeriodHeight L u x) := by
    intro x _
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    have : -(-2 * x) / 2 = x := by ring
    rw [this, abs_neg, abs_two]
    field_simp
  rw [setLIntegral_congr_fun hgm hcongr]
  have hint : IntegrableOn (fun x => (2 * L / Real.pi) * rescaledPeriodHeight L u x) g volume := by
    have : g = Icc _ _ := rfl
    rw [this]
    exact ((LLFPCond_aux_F12_height_continuous L u).const_smul (2 * L / Real.pi)).continuousOn.integrableOn_Icc
  rw [← integral_const_mul]
  rw [ofReal_integral_eq_lintegral_ofReal hint]
  exact Filter.Eventually.of_forall fun x => by
    have := LLFPCond_aux_F12_height_nonneg L u x
    simp only [Pi.zero_apply]
    positivity

/-- **Total mass, spectral side**: `sigma_u(R) = sum_m sigma_u(G_m)` (an equality in `[0, oo]`).  The gaps are
pairwise disjoint and the density vanishes off their union, so no mass sits on bands or endpoints. -/
theorem LLFPF0012_total_mass :
    reflectedGapMeasure L u univ = ∑' m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) := by
  have hmeas : ∀ m : ℤ, MeasurableSet (reflectedGap L u m) := measurableSet_reflectedGap L u
  have hU : MeasurableSet (⋃ m : ℤ, reflectedGap L u m) := MeasurableSet.iUnion hmeas
  have hdisj : Pairwise (Function.onFun Disjoint (fun m : ℤ => reflectedGap L u m)) :=
    fun m m' h => LLFPF0012_reflectedGap_disjoint L u h
  have hzero : reflectedGapMeasure L u (⋃ m : ℤ, reflectedGap L u m)ᶜ = 0 := by
    rw [reflectedGapMeasure, withDensity_apply _ hU.compl]
    rw [setLIntegral_congr_fun hU.compl (g := fun _ => 0)]
    · simp
    · intro r hr
      simp only [LLFPCond_aux_F12_height_zero_off_gaps L u r hr, mul_zero, ENNReal.ofReal_zero]
  rw [← measure_add_measure_compl hU, hzero, add_zero, measure_iUnion hdisj hmeas]

end Spectral

end LiebLiniger.FixedPeriod.Conditional
