import NlsGge.Signed.PhysicalPeriod
import NlsGge.Signed.EnsembleTransportSeries
import NlsGge.Signed.PhysicalPeriodPartitionsUnit
import NlsGge.Signed.FiniteGapChart
import NlsGge.Signed.FiniteGapChartDensity
import NlsGge.Atomic.G6.G6029
import NlsGge.Measure.FiniteGaussian
import NlsGge.Signed.BirkhoffInterfaceBridge

/-! CP7 FP-02 support: the literal spectral measure `σ_{u,L}` and energy `energyOf` of the approved probe, the
moment identities for every smooth field, and the interchange `E = ∫ W dσ` under absolute summability.
Only compiled physical-period theorems are used. -/
set_option autoImplicit false
open MeasureTheory
open NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal
noncomputable section
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe
open NlsGge.HierarchyRiccati.Core

/-- Energy of a smooth `L`-periodic field: the complete signed charge series (totalized `tsum`; every
use below is accompanied by summability). -/
def energyOf (β : ℕ → ℝ) (L : ℝ) (u : SmoothPeriodic L) : ℝ :=
  ∑' j : ℕ, β j * periodCharge j L u.val.toFun

/-- The positive spectral measure `σ_{u,L}`: pushforward of `(2L/π) v_L(λ) dλ` under `λ ↦ 2λ`. -/
def spectralMeasure (L : ℝ) (u : SmoothPeriodic L) : Measure ℝ :=
  Measure.map (fun lam : ℝ => 2 * lam)
    (volume.withDensity fun lam => ENNReal.ofReal ((2 * L / Real.pi) * physicalHeight L u lam))

theorem physicalHeight_nonneg (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (x : ℝ) :
    0 ≤ physicalHeight L u x := by
  rw [physicalHeight_eq_unit_height L hL]
  exact mul_nonneg (inv_nonneg.2 hL.le) (actualGapHeightE02_38_nonneg _ _)

theorem continuous_physicalHeight (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    Continuous (physicalHeight L u) := by
  have hh : Continuous (fun x : ℝ => actualGapHeightE02_38 (unitL2 L u) (L * x)) :=
    (continuous_actualGapHeightE02_38 (unitL2 L u)).comp (continuous_const.mul continuous_id)
  have : physicalHeight L u = fun x => L⁻¹ * actualGapHeightE02_38 (unitL2 L u) (L * x) :=
    funext (physicalHeight_eq_unit_height L hL u)
  rw [this]; exact continuous_const.mul hh

theorem spectral_moments (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (j : ℕ) :
    Integrable (fun r : ℝ => r ^ (2 * j)) (spectralMeasure L u) ∧
      ∫ r, r ^ (2 * j) ∂(spectralMeasure L u) = periodCharge j L u.val.toFun := by
  have hpi := Real.pi_pos
  have hc : 0 < 2 * L / Real.pi := by positivity
  have hemb : MeasurableEmbedding (fun lam : ℝ => 2 * lam) :=
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).measurableEmbedding
  have hmeas : Measurable (fun lam : ℝ => ENNReal.ofReal ((2 * L / Real.pi) * physicalHeight L u lam)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul (continuous_physicalHeight L hL u)).measurable
  obtain ⟨hI, hQ⟩ := physical_spectral_moment L hL u j
  have hnn : ∀ lam, 0 ≤ (2 * L / Real.pi) * physicalHeight L u lam :=
    fun lam => mul_nonneg hc.le (physicalHeight_nonneg L hL u lam)
  have hsm : ∀ lam, (ENNReal.ofReal ((2 * L / Real.pi) * physicalHeight L u lam)).toReal =
      (2 * L / Real.pi) * physicalHeight L u lam := fun lam => ENNReal.toReal_ofReal (hnn lam)
  have hint : Integrable (fun lam : ℝ => (2 * lam) ^ (2 * j)) (volume.withDensity
      fun lam => ENNReal.ofReal ((2 * L / Real.pi) * physicalHeight L u lam)) := by
    rw [integrable_withDensity_iff hmeas (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have := hI.const_mul (2 * L / Real.pi)
    refine this.congr (Filter.Eventually.of_forall fun lam => ?_)
    simp only [hsm]
    ring
  refine ⟨?_, ?_⟩
  · unfold spectralMeasure
    rw [hemb.integrable_map_iff]
    exact hint
  · unfold spectralMeasure
    rw [hemb.integral_map, integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [hsm, smul_eq_mul]
    rw [hQ, ← integral_const_mul]
    congr 1; funext lam; ring

theorem periodCharge_nonneg (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (j : ℕ) :
    0 ≤ periodCharge j L u.val.toFun := by
  rw [← (spectral_moments L hL u j).2]
  exact integral_nonneg fun r => by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg r) _

theorem integrable_tsum_measure {μ : Measure ℝ} {F : ℕ → ℝ → ℝ}
    (hint : ∀ j, Integrable (F j) μ)
    (hsum : Summable fun j => ∫ t, ‖F j t‖ ∂μ)
    (hpt : ∀ t, Summable fun j => ‖F j t‖) :
    Integrable (fun t => ∑' j, F j t) μ := by
  have hpt' : ∀ t, Summable fun j => F j t := fun t => (hpt t).of_norm
  have hmeas : AEStronglyMeasurable (fun t => ∑' j, F j t) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop)
      (f := fun N t => ∑ j ∈ Finset.range N, F j t) (fun N => ?_) ?_
    · have := Finset.aestronglyMeasurable_sum (Finset.range N) fun j _ => (hint j).1
      convert this using 1
      funext t; simp
    · exact Filter.Eventually.of_forall fun t => (hpt' t).hasSum.tendsto_sum_nat
  refine ⟨hmeas, ?_⟩
  have h1 : ∀ t, ‖∑' j, F j t‖ₑ ≤ ∑' j, ‖F j t‖ₑ := fun t => enorm_tsum_le_tsum_enorm
  have h2 : ∫⁻ t, ∑' j, ‖F j t‖ₑ ∂μ = ∑' j, ENNReal.ofReal (∫ t, ‖F j t‖ ∂μ) := by
    rw [lintegral_tsum (fun j => (hint j).1.enorm)]
    congr 1; funext j
    rw [ofReal_integral_norm_eq_lintegral_enorm (hint j)]
  have h3 : ∑' j, ENNReal.ofReal (∫ t, ‖F j t‖ ∂μ) = ENNReal.ofReal (∑' j, ∫ t, ‖F j t‖ ∂μ) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg fun t => norm_nonneg _) hsum).symm
  show ∫⁻ t, ‖∑' j, F j t‖ₑ ∂μ < ⊤
  calc ∫⁻ t, ‖∑' j, F j t‖ₑ ∂μ ≤ ∫⁻ t, ∑' j, ‖F j t‖ₑ ∂μ := lintegral_mono h1
    _ = _ := by rw [h2, h3]
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem spectral_energy_of_summable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) (β : ℕ → ℝ) (B : ℝ) (hβ : ∀ j, |β j| ≤ B * factorialWeight p b j)
    (hs : Summable fun j : ℕ => |β j| * periodCharge j L u.val.toFun) :
    Summable (fun j : ℕ => β j * periodCharge j L u.val.toFun) ∧
    Integrable (evenSeries β) (spectralMeasure L u) ∧
    energyOf β L u = ∫ r, evenSeries β r ∂(spectralMeasure L u) := by
  set μ := spectralMeasure L u with hμ
  have hmom := fun j => spectral_moments L hL u j
  have hF : ∀ j, Integrable (fun r : ℝ => β j * r ^ (2 * j)) μ := fun j => (hmom j).1.const_mul _
  have hnorm : ∀ j, ∫ r, ‖β j * r ^ (2 * j)‖ ∂μ = |β j| * periodCharge j L u.val.toFun := by
    intro j
    have : (fun r : ℝ => ‖β j * r ^ (2 * j)‖) = fun r => |β j| * r ^ (2 * j) := by
      funext r
      have h0 : 0 ≤ r ^ (2 * j) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    rw [this, integral_const_mul, (hmom j).2]
  have hsum : Summable fun j => ∫ r, ‖β j * r ^ (2 * j)‖ ∂μ := by simpa only [hnorm] using hs
  have hpt : ∀ r : ℝ, Summable fun j => ‖β j * r ^ (2 * j)‖ := by
    intro r
    have := evenSeries_summable_of_bound (by linarith : 0 < p) hβ r
    exact this.abs.congr (fun j => by rw [Real.norm_eq_abs])
  have hs' : Summable fun j : ℕ => |β j * periodCharge j L u.val.toFun| :=
    hs.congr fun j => by rw [abs_mul, abs_of_nonneg (periodCharge_nonneg L hL u j)]
  refine ⟨hs'.of_abs, ?_, ?_⟩
  · have := integrable_tsum_measure (μ := μ) (F := fun j r => β j * r ^ (2 * j)) hF hsum hpt
    exact this
  · have := integral_tsum_of_summable_integral_norm (μ := μ) (F := fun j r => β j * r ^ (2 * j)) hF hsum
    have h2 : ∀ j, ∫ r, β j * r ^ (2 * j) ∂μ = β j * periodCharge j L u.val.toFun := fun j => by
      rw [integral_const_mul, (hmom j).2]
    simp only [h2] at this
    unfold energyOf evenSeries
    exact this

/-- Finite-gap fields have compactly supported spectral density: `Q_j ≤ R^{2j} Q_0`. -/
theorem finiteGap_charge_bound (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (hfg : NlsGge.ThirdConsultation.finiteGap (unitL2 L u)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j : ℕ,
      periodCharge j L u.val.toFun ≤ R ^ (2 * j) * periodCharge 0 L u.val.toFun := by
  have hfg' : {n : ℤ | actualGapLowerAllE02_38 (unitL2 L u) n ≠
      actualGapUpperAllE02_38 (unitL2 L u) n}.Finite := hfg
  set S : ℝ := ∑ n ∈ hfg'.toFinset, (|actualGapLowerAllE02_38 (unitL2 L u) n| +
    |actualGapUpperAllE02_38 (unitL2 L u) n|) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨2 * S / L, by positivity, fun j => ?_⟩
  have hsupp : ∀ x : ℝ, physicalHeight L u x ≠ 0 → |2 * x| ≤ 2 * S / L := by
    intro x hx
    have hx' : actualGapHeightE02_38 (unitL2 L u) (L * x) ≠ 0 := by
      intro h0
      apply hx
      rw [physicalHeight_eq_unit_height L hL, h0, mul_zero]
    obtain ⟨n, hn⟩ := actualGapHeight_mem_gap_of_ne_zero_E02_38 (unitL2 L u) (L * x) hx'
    have hnF : n ∈ hfg'.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact (hn.1.trans hn.2).ne
    have h1 : |actualGapLowerAllE02_38 (unitL2 L u) n| + |actualGapUpperAllE02_38 (unitL2 L u) n| ≤ S :=
      Finset.single_le_sum (f := fun n => |actualGapLowerAllE02_38 (unitL2 L u) n| +
        |actualGapUpperAllE02_38 (unitL2 L u) n|) (fun n _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hnF
    have h2 : |L * x| ≤ S := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (actualGapLowerAllE02_38 (unitL2 L u) n), abs_nonneg (actualGapUpperAllE02_38 (unitL2 L u) n), hn.1]
      · linarith [le_abs_self (actualGapUpperAllE02_38 (unitL2 L u) n), abs_nonneg (actualGapLowerAllE02_38 (unitL2 L u) n), hn.2]
    rw [abs_mul, abs_of_pos hL] at h2
    rw [abs_mul, abs_two, le_div_iff₀ hL]
    nlinarith
  obtain ⟨hI, hQ⟩ := physical_spectral_moment L hL u j
  obtain ⟨hI0, hQ0⟩ := physical_spectral_moment L hL u 0
  have hpt : ∀ x : ℝ, (2 * x) ^ (2 * j) * physicalHeight L u x ≤
      (2 * S / L) ^ (2 * j) * ((2 * x) ^ (2 * 0) * physicalHeight L u x) := by
    intro x
    simp only [mul_zero, pow_zero, one_mul]
    by_cases h0 : physicalHeight L u x = 0
    · simp [h0]
    · have h3 := hsupp x h0
      have h4 : (2 * x) ^ (2 * j) ≤ (2 * S / L) ^ (2 * j) := by
        rw [pow_mul, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _)
          (sq_le_sq.mpr (h3.trans_eq (abs_of_nonneg (by positivity)).symm)) j
      exact mul_le_mul_of_nonneg_right h4 (physicalHeight_nonneg L hL u x)
  have hm := integral_mono hI (hI0.const_mul ((2 * S / L) ^ (2 * j))) hpt
  rw [integral_const_mul] at hm
  have hc : 0 < 2 * L / Real.pi := by have := Real.pi_pos; positivity
  rw [hQ, hQ0]
  calc 2 * L / Real.pi * ∫ x : ℝ, (2 * x) ^ (2 * j) * physicalHeight L u x
      ≤ 2 * L / Real.pi * ((2 * S / L) ^ (2 * j) * ∫ a : ℝ, (2 * a) ^ (2 * 0) * physicalHeight L u a) :=
        mul_le_mul_of_nonneg_left hm hc.le
    _ = _ := by ring

/-- Absolute summability of the charge series on finite-gap fields (compact spectral support). -/
theorem finiteGap_absSummable {p b : ℝ} (hp : 2 < p) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (hfg : NlsGge.ThirdConsultation.finiteGap (unitL2 L u)) (c : ℕ → ℝ) (B : ℝ)
    (hc : ∀ j, |c j| ≤ B * factorialWeight p b j) :
    Summable fun j : ℕ => |c j| * periodCharge j L u.val.toFun := by
  obtain ⟨R, hR, hQ⟩ := finiteGap_charge_bound L hL u hfg
  have hp0 : 0 < p := by linarith
  have hsum := (NlsGge.Signed.EnsembleAux.summable_pow_div_factorial_rpow ((b * R) ^ 2) p hp0).mul_left
    (B * periodCharge 0 L u.val.toFun)
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (periodCharge_nonneg L hL u j))
    (fun j => ?_) hsum
  have h1 : |c j| * periodCharge j L u.val.toFun ≤
      (B * factorialWeight p b j) * (R ^ (2 * j) * periodCharge 0 L u.val.toFun) :=
    mul_le_mul (hc j) (hQ j) (periodCharge_nonneg L hL u j)
      ((abs_nonneg _).trans (hc j))
  refine h1.trans_eq ?_
  unfold factorialWeight
  have : ((b * R) ^ 2) ^ j = b ^ (2 * j) * R ^ (2 * j) := by
    ring
  rw [this]; ring

/-- Physical Fourier planes: the `M`-test, via the exact scaling to the unit plane. -/
theorem plane_bound_physical {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (L : ℝ) (hL : 0 < L)
    (c : ℕ → ℝ) (B : ℝ) (hc : ∀ j, |c j| ≤ B * factorialWeight p b j) (N : ℕ) (R : ℝ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ z : Plane N, ∑ i, ‖z i‖ ≤ R → ∀ j : ℕ,
      |c j * periodCharge j L (planeField L N z)| ≤ M j := by
  have hLb : 0 < b / L := div_pos hb hL
  have hc' : ∀ j, |scaledCoefficients L c j| ≤ (B / L) * factorialWeight p (b / L) j := by
    intro j
    have hLj : 0 < L ^ (2 * j + 1) := pow_pos hL _
    have : (B / L) * factorialWeight p (b / L) j = B * factorialWeight p b j / L ^ (2 * j + 1) := by
      unfold factorialWeight
      rw [div_pow, pow_succ]
      field_simp
    rw [this]
    unfold scaledCoefficients
    rw [abs_div, abs_of_pos hLj]
    exact div_le_div_of_nonneg_right (hc j) hLj.le
  obtain ⟨M, hM, hMb⟩ := NlsGge.Signed.EnsembleAux.plane_energy_bound hp hLb (scaledCoefficients L c)
    (B / L) hc' N (Real.sqrt L * R)
  refine ⟨M, hM, fun z hz j => ?_⟩
  have hz' : ∑ i, ‖(Real.sqrt L • z) i‖ ≤ Real.sqrt L * R := by
    have : ∑ i, ‖(Real.sqrt L • z) i‖ = Real.sqrt L * ∑ i, ‖z i‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [norm_smul, abs_of_nonneg (Real.sqrt_nonneg L)]
    rw [this]
    exact mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg L)
  have h := hMb (Real.sqrt L • z) hz' j
  have he : localCharge38 (NlsGge.Pilot.planeReal N (Real.sqrt L • z)) j =
      periodCharge j 1 (planeField 1 N (Real.sqrt L • z)) := by
    rw [planeField_one_eq, plane_localCharge_eq_periodCharge]
  rw [he, plane_energy_term_scaling L hL c N z j] at h
  exact h

theorem plane_absSummable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (L : ℝ) (hL : 0 < L)
    (c : ℕ → ℝ) (B : ℝ) (hc : ∀ j, |c j| ≤ B * factorialWeight p b j) (N : ℕ) (z : Plane N)
    (u : SmoothPeriodic L) (hu : u.val.toFun = planeField L N z) :
    Summable fun j : ℕ => |c j| * periodCharge j L u.val.toFun := by
  obtain ⟨M, hM, hb'⟩ := plane_bound_physical hp hb L hL c B hc N (∑ i, ‖z i‖)
  have hQn : ∀ j, 0 ≤ periodCharge j L (planeField L N z) := fun j => by
    have := periodCharge_nonneg L hL u j
    rwa [hu] at this
  rw [hu]
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (hQn j)) (fun j => ?_) hM
  have := hb' z le_rfl j
  rw [abs_mul, abs_of_nonneg (hQn j)] at this
  exact this

/-- `η Q_0 ≤ E_S` whenever the series converges absolutely. -/
theorem energy_ge_eta_mass {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} {B η : ℝ}
    (hW : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (hs : Summable fun j : ℕ => |σ j| * periodCharge j L u.val.toFun) :
    η * periodCharge 0 L u.val.toFun ≤ energyOf σ L u := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hB, hη, hbd, -, -⟩ := id hW
  obtain ⟨-, hInt, hEq⟩ := spectral_energy_of_summable hp hb L hL u σ B hbd hs
  have hSη : ∀ r : ℝ, η ≤ evenSeries σ r := fun r => by
    have h1 := factorialSymbol_one_le (b := b) hp0 r
    have h2 := IsConvexReferenceWith.le_evenSeries hp0 hW r
    nlinarith
  obtain ⟨h0I, h0E⟩ := spectral_moments L hL u 0
  simp only [mul_zero, pow_zero] at h0I h0E
  have hm := integral_mono (h0I.const_mul η) hInt (fun r => by simpa using hSη r)
  rw [integral_const_mul, h0E] at hm
  rw [hEq]; exact hm

/-- Absolute convergence of every `|c_j| ≤ B ω_j` series against the charges of `u`. -/
def AbsOK (p b : ℝ) (L : ℝ) (u : SmoothPeriodic L) : Prop :=
  ∀ (c : ℕ → ℝ) (B : ℝ), (∀ j, |c j| ≤ B * factorialWeight p b j) →
    Summable fun j : ℕ => |c j| * periodCharge j L u.val.toFun

/-- Coercivity `E_{σ+P}(u) ≥ c Q_0(u) − C` on every field with absolutely convergent charge series
(IN-CHARGE-INTERPOLATION absorbs the polynomial tilt; the reserved coefficient keeps `c > 0`). -/
theorem energy_coercive_generic {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ u : SmoothPeriodic L, AbsOK p b L u →
      c * periodCharge 0 L u.val.toFun - C ≤ energyOf (fun j => σ j + P j) L u := by
  classical
  obtain ⟨B, η, hσW⟩ := hσ
  let m := P.support.sup id
  let k := m + 1
  let ε := η / 2
  have hε : 0 < ε := half_pos hσW.2.1
  have hω : 0 < factorialWeight p b k := factorialWeight_pos hb k
  obtain ⟨hdec, -⟩ := (admissible_finite_perturbation hp hb).2 σ B η hσW k ε hε le_rfl
  let δ : ℕ → ℝ := fun j => σ j - if j = k then ε * factorialWeight p b k else 0
  let t : Fin (m + 1) → ℝ := fun j => |P j|
  obtain ⟨C, hC, hAbs⟩ := charge_interpolation.2 m t (fun j => abs_nonneg _) k
    (Nat.lt_succ_self m) (ε * factorialWeight p b k) (mul_pos hε hω)
  obtain ⟨Bβ, hβ⟩ := NlsGge.Signed.EnsembleAux.exists_coeff_bound_convex_add_poly hb ⟨B, η, hσW⟩ P
  refine ⟨η - ε, C * L, by dsimp [ε]; linarith [hσW.2.1], mul_nonneg hC hL.le, fun u hu => ?_⟩
  let Q : ℕ → ℝ := fun j => periodCharge j L u.val.toFun
  have hQnn : ∀ j, 0 ≤ Q j := fun j => periodCharge_nonneg L hL u j
  have hσs := hu σ B hσW.2.2.1
  have hσsum : Summable fun j => σ j * Q j :=
    (hσs.congr fun j => by rw [abs_mul, abs_of_nonneg (hQnn j)]).of_abs
  have hPsum : Summable (fun j => P j * Q j) :=
    summable_of_ne_finset_zero (s := P.support) (fun j hj => by simp [Finsupp.notMem_support_iff.mp hj])
  have hDsum : Summable (fun j => (if j = k then ε * factorialWeight p b k else 0) * Q j) :=
    summable_of_ne_finset_zero (s := {k}) (fun j hj => by simp_all)
  have hsplit : (∑' j, (σ j + P j) * Q j) = (∑' j, σ j * Q j) + ∑' j, P j * Q j := by
    simp_rw [add_mul]
    exact hσsum.tsum_add hPsum
  have hreserve : (η - ε) * Q 0 ≤ (∑' j, σ j * Q j) - ε * factorialWeight p b k * Q k := by
    have h := energy_ge_eta_mass hp hb hdec L hL u (hu δ (B + ε) hdec.2.2.1)
    change (η - ε) * Q 0 ≤ ∑' j, δ j * Q j at h
    dsimp only [δ] at h
    simp_rw [sub_mul] at h
    rw [hσsum.tsum_sub hDsum] at h
    have he : (∑' j, (if j = k then ε * factorialWeight p b k else 0) * Q j) =
        ε * factorialWeight p b k * Q k := by
      rw [tsum_eq_single k] <;> simp_all
    rw [he] at h
    simpa only [sub_mul] using h
  have hAbs' := hAbs L hL u
  change (∑ j : Fin (m + 1), |P j| * periodCharge j.val L u.val.toFun) ≤
    ε * factorialWeight p b k * periodCharge k L u.val.toFun + C * L at hAbs'
  have htilt : -(∑ j : Fin (m + 1), |P j| * Q j) ≤ ∑' j, P j * Q j := by
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · rw [← Fin.sum_univ_eq_sum_range]
      have h := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin (m + 1)) _ =>
        mul_le_mul_of_nonneg_right (neg_abs_le (P j)) (hQnn j))
      simpa only [neg_mul, Finset.sum_neg_distrib] using h
    · intro j hj
      have hjm : m < j := by simpa using hj
      have hjP : j ∉ P.support := by
        intro hmem
        have := Finset.le_sup (f := id) hmem
        exact (not_le.mpr hjm) this
      simp [Finsupp.notMem_support_iff.mp hjP]
  change (η - ε) * Q 0 - C * L ≤ ∑' j, (σ j + P j) * Q j
  rw [hsplit]
  linarith only [hreserve, htilt, hAbs']

section Chart
open NlsGge.Signed.Periodic.FiniteGap

theorem chart_unitL2 (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) :
    unitL2 L (finiteGapChart L hL Λ z) = unitChartL2 L Λ z :=
  toLp_unitize_finiteGapChart L hL Λ z (periodUnitize L (finiteGapChart L hL Λ z)) (fun y => rfl)

theorem chart_finiteGap (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) :
    NlsGge.ThirdConsultation.finiteGap (unitL2 L (finiteGapChart L hL Λ z)) := by
  rw [chart_unitL2]
  refine ((NlsGge.Signed.Periodic.OpusBridge.support_finite_iff_finiteGap _)).mp ?_
  rw [physicalBirkhoff_unitChartL2]
  refine (extZeroFun_support_finite Λ z).subset fun n hn => ?_
  intro h0
  apply hn
  show (Real.sqrt L : ℂ) * extZeroFun Λ z n = 0
  rw [h0, mul_zero]

theorem chart_mass (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) :
    periodCharge 0 L (finiteGapChart L hL Λ z).val.toFun = ∑ i : Λ, ‖z i‖ ^ 2 := by
  have h := physical_mass_hasSum L hL (finiteGapChart L hL Λ z)
  have hφ : ∀ n, physicalAction L (finiteGapChart L hL Λ z) n = ‖extZeroFun Λ z n‖ ^ 2 := by
    intro n
    unfold physicalAction physicalPhi
    rw [chart_unitL2, chart_coordinates L hL Λ z n]
  have hz : ∀ n ∉ Λ, ‖extZeroFun Λ z n‖ ^ 2 = 0 := fun n hn => by
    simp [extZeroFun, hn]
  have h2 : HasSum (fun n : ℤ => ‖extZeroFun Λ z n‖ ^ 2) (∑ n ∈ Λ, ‖extZeroFun Λ z n‖ ^ 2) :=
    hasSum_sum_of_ne_finset_zero hz
  have h' : HasSum (fun n : ℤ => ‖extZeroFun Λ z n‖ ^ 2)
      (periodCharge 0 L (finiteGapChart L hL Λ z).val.toFun) := by
    convert h using 1
    funext n; exact (hφ n).symm
  rw [h'.unique h2, ← Finset.sum_coe_sort Λ]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [extZeroFun, i.2]

theorem chart_absOK {p b : ℝ} (hp : 2 < p) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) :
    AbsOK p b L (finiteGapChart L hL Λ z) :=
  fun c B hc => finiteGap_absSummable hp L hL _ (chart_finiteGap L hL Λ z) c B hc

theorem summable_of_absSummable (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (c : ℕ → ℝ)
    (hs : Summable fun j : ℕ => |c j| * periodCharge j L u.val.toFun) :
    Summable fun j : ℕ => c j * periodCharge j L u.val.toFun :=
  (hs.congr fun j => by rw [abs_mul, abs_of_nonneg (periodCharge_nonneg L hL u j)]).of_abs

theorem finiteGap_partition_pos_finite {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) :
    ∃ hE : FiniteGapEnergySummable (fun j => σ j + P j) L hL Λ,
      0 < finiteGapPartition (fun j => σ j + P j) L hL Λ hE ∧
      finiteGapPartition (fun j => σ j + P j) L hL Λ hE < ⊤ := by
  obtain ⟨Bβ, hβ⟩ := NlsGge.Signed.EnsembleAux.exists_coeff_bound_convex_add_poly hb hσ P
  have hE : FiniteGapEnergySummable (fun j => σ j + P j) L hL Λ := fun z =>
    summable_of_absSummable L hL _ _ (chart_absOK hp L hL Λ z _ Bβ hβ)
  refine ⟨hE, ?_, ?_⟩
  · unfold finiteGapPartition
    rw [lintegral_pos_iff_support (measurable_finiteGapDensity_ofReal _ L hL Λ hE)]
    have : Function.support (fun z => ENNReal.ofReal (finiteGapDensity (fun j => σ j + P j) L hL Λ hE z)) =
        Set.univ := by
      ext z
      simp [finiteGapDensity, Real.exp_pos]
    rw [this]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  · obtain ⟨c, C, hc, hC, hcoer⟩ := energy_coercive_generic hp hb σ hσ P L hL
    have hbound : ∀ z : Λ → ℂ, finiteGapDensity (fun j => σ j + P j) L hL Λ hE z ≤
        Real.exp C * ∏ i : Λ, Real.exp (-c * ‖z i‖ ^ 2) := by
      intro z
      have h1 := hcoer _ (chart_absOK hp L hL Λ z)
      rw [chart_mass] at h1
      unfold finiteGapDensity
      rw [← Real.exp_sum, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : finiteGapEnergy (fun j => σ j + P j) L hL Λ hE z =
          energyOf (fun j => σ j + P j) L (finiteGapChart L hL Λ z) := rfl
      rw [this, Finset.mul_sum] at *
      simp only [neg_mul, Finset.sum_neg_distrib]
      linarith
    have hint : Integrable (fun z : Λ → ℂ => Real.exp C * ∏ i : Λ, Real.exp (-c * ‖z i‖ ^ 2)) volume :=
      (NlsGge.Measure.integrable_finiteComplexGaussianKernel (fun _ : Λ => c) (fun _ => hc)).const_mul _
    unfold finiteGapPartition
    refine lt_of_le_of_lt (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hbound z)) ?_
    exact hint.lintegral_lt_top

end Chart

end NlsGge.Signed.Periodic
