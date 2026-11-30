import NlsGge.InfiniteVolume.Moments.ReferenceReservesEnergyDecomposition
import NlsGge.Signed.FourierPartitionBoundSchurCharge

/-! Charge-to-spectral bridges. Signed series integrability is derived from
absolute charge summability using the existing charge interchange theorems.
Only the explicitly named Birkhoff consequence assumes that complete interface.
These are supporting results, not certification of FP-03 or MO-13. -/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff NlsGge.GKDefinitionDesign
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Hierarchy.Positive
open CP7PhysicalPeriodProbe
namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- The actual positive spectral measure has the exact unit-density integral
at every physical period. Measurability of the pushforward and its density,
and integrability of the rescaled density, precede the real integral identity. -/
theorem spectral_measure_unit_integral (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) (hi : Integrable S (spectralMeasure L u)) :
    Integrable (fun x : ℝ => S (2 * x / L) * actualGapHeightE02_38
      (CP7PhysicalPeriodProbe.unitL2 L u) x) ∧
    (∫ r, S r ∂spectralMeasure L u) = (2 / (Real.pi * L)) *
      ∫ x : ℝ, S (2 * x / L) * actualGapHeightE02_38 (CP7PhysicalPeriodProbe.unitL2 L u) x := by
  have hc : 0 < 2 * L / Real.pi := by positivity
  have hemb : MeasurableEmbedding (fun lam : ℝ => 2 * lam) :=
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).measurableEmbedding
  have hmeas : Measurable (fun lam : ℝ => ENNReal.ofReal ((2 * L / Real.pi) * physicalHeight L u lam)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul (continuous_physicalHeight L hL u)).measurable
  have hsm : ∀ lam, (ENNReal.ofReal ((2 * L / Real.pi) * physicalHeight L u lam)).toReal =
      (2 * L / Real.pi) * physicalHeight L u lam := fun lam =>
    ENNReal.toReal_ofReal (mul_nonneg hc.le (physicalHeight_nonneg L hL u lam))
  let g : ℝ → ℝ := fun x => S (2 * x / L) *
    actualGapHeightE02_38 (CP7PhysicalPeriodProbe.unitL2 L u) x
  have hpt (lam : ℝ) :
      (2 * L / Real.pi * physicalHeight L u lam) * S (2 * lam) =
        (2 / Real.pi) * g (L * lam) := by
    simp only [g, physicalHeight_eq_unit_height L hL u]
    have : 2 * (L * lam) / L = 2 * lam := by field_simp
    rw [this]
    field_simp
  have hgi : Integrable (fun lam => (2 / Real.pi) * g (L * lam)) := by
    unfold spectralMeasure at hi
    rw [hemb.integrable_map_iff, integrable_withDensity_iff hmeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    simp only [Function.comp_def, hsm] at hi
    exact hi.congr (Eventually.of_forall fun lam => by
      calc S (2 * lam) * ((2 * L / Real.pi) * physicalHeight L u lam) =
          ((2 * L / Real.pi) * physicalHeight L u lam) * S (2 * lam) := mul_comm _ _
        _ = (2 / Real.pi) * g (L * lam) := hpt lam)
  have hunit : Integrable g := by
    apply (integrable_comp_mul_left_iff g hL.ne').mp
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
      (by positivity : (2 / Real.pi : ℝ) ≠ 0)) _).mp hgi
  refine ⟨hunit, ?_⟩
  unfold spectralMeasure
  rw [hemb.integral_map, integral_withDensity_eq_integral_toReal_smul hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [hsm, smul_eq_mul, hpt]
  rw [integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hL), smul_eq_mul]
  change (2 / Real.pi) * (L⁻¹ * ∫ x, g x) = (2 / (Real.pi * L)) * ∫ x, g x
  field_simp

/-- The complete signed physical charge series equals its nonnegative
reference spectral energy whenever its absolute charge energy is finite.
No Fourier-plane, finite-gap or assumed energy identity is a premise. -/
theorem absolute_charge_energy_eq_spectral {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (habs : Summable (fun j : ℕ => |σ j| * periodCharge j L u.val.toFun)) :
    Summable (fun j : ℕ => σ j * periodCharge j L u.val.toFun) ∧
    ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) *
        actualGapHeightE02_38 (CP7PhysicalPeriodProbe.unitL2 L u) x)) =
      ENNReal.ofReal (energyOf σ L u) := by
  obtain ⟨B, η, hW⟩ := hσ
  obtain ⟨hs, hi, hE⟩ := spectral_energy_of_summable hp hb L hL u σ B hW.2.2.1 habs
  obtain ⟨hgi, hmap⟩ := spectral_measure_unit_integral (evenSeries σ) L hL u hi
  have hpos (x : ℝ) : 0 ≤ evenSeries σ (2 * x / L) *
      actualGapHeightE02_38 (CP7PhysicalPeriodProbe.unitL2 L u) x :=
    mul_nonneg ((IsConvexReference.evenSeries_pos (lt_trans zero_lt_two hp) ⟨B, η, hW⟩ _).le)
      (actualGapHeightE02_38_nonneg _ _)
  refine ⟨hs, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hpos),
    ← ENNReal.ofReal_mul (by positivity), hE, hmap]

/-- Full physical charge/action/remainder identity on every finite-absolute-
charge-energy smooth field. No H¹ or finite-gap premise is added; the spectral
identity and every infinite sum are justified in the proof. -/
theorem physical_absolute_charge_energy_identity_conditional
    (hBirkhoff : type_of% actual_birkhoff_interface)
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (habs : Summable (fun j : ℕ => |σ j| * periodCharge j L u.val.toFun)) :
    Summable (fun n : ℤ => evenSeries σ (2 * Real.pi * n / L) * physicalAction L u n) ∧
    Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L (CP7PhysicalPeriodProbe.unitL2 L u) n|) ∧
    energyOf σ L u =
      (∑' n : ℤ, evenSeries σ (2 * Real.pi * n / L) * physicalAction L u n) +
        remainderLFP (evenSeries σ) L (CP7PhysicalPeriodProbe.unitL2 L u) := by
  have he := (absolute_charge_energy_eq_spectral hp hb hσ L hL u habs).2
  have h := physical_energy_identity_birkhoff_l2_conditional hBirkhoff hp hb hσ L hL
    (CP7PhysicalPeriodProbe.unitL2 L u) (by rw [he]; exact ENNReal.ofReal_ne_top)
  have hE0 : 0 ≤ energyOf σ L u := by
    obtain ⟨B, η, hW⟩ := hσ
    obtain ⟨_, hi, hE⟩ := spectral_energy_of_summable hp hb L hL u σ B hW.2.2.1 habs
    rw [hE]
    exact integral_nonneg (fun r => (IsConvexReference.evenSeries_pos
      (lt_trans zero_lt_two hp) ⟨B, η, hW⟩ r).le)
  simpa only [he, ENNReal.toReal_ofReal hE0, ← physicalAction_eq_unit_action L hL u] using h

/-- Direct reuse of the signed FP-13 charge interchange on an actual L²
class with all Sobolev levels. Integrability and the spectral finiteness needed
by the gap decomposition are conclusions; no Birkhoff identity is used. -/
theorem chargeFn_reference_energy_identity {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ) (u : PhysicalL2)
    (hall : ∀ m : ℕ, SobolevSquareSummable (m : ℝ) (physicalFourier u))
    (hs : Summable (fun j : ℕ => |σ j * chargeFn38 (j + 2) j u|)) :
    Integrable (fun x : ℝ => evenSeries σ (2 * x) * actualGapHeightE02_38 u x) ∧
    Summable (fun n : ℤ => evenSeries σ (2 * Real.pi * n) * actualGapActionAllE02_38 u n) ∧
    Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) 1 u n|) ∧
    (∑' j : ℕ, σ j * chargeFn38 (j + 2) j u) =
      (∑' n : ℤ, evenSeries σ (2 * Real.pi * n) * actualGapActionAllE02_38 u n) +
        remainderLFP (evenSeries σ) 1 u := by
  obtain ⟨B, η, hW⟩ := hσ
  have hσ : IsConvexReference p b σ := ⟨B, η, hW⟩
  obtain ⟨hi, hsum⟩ := hasSum_charge_signed (evenSeries σ) σ
    (fun r => (evenSeries_summable_of_bound (lt_trans zero_lt_two hp) hW.2.2.1 r).hasSum)
    u hall hs
  have hn (x : ℝ) : 0 ≤ evenSeries σ (2 * x) * actualGapHeightE02_38 u x :=
    mul_nonneg ((IsConvexReference.evenSeries_pos (lt_trans zero_lt_two hp) hσ _).le)
      (actualGapHeightE02_38_nonneg u x)
  have he : ENNReal.ofReal (2 / Real.pi) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x) * actualGapHeightE02_38 u x)) =
      ENNReal.ofReal (NlsGge.Atomic.I010.spectralEnergy (evenSeries σ) u) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),
      ← ENNReal.ofReal_mul (by positivity)]
    rfl
  obtain ⟨hA, hR, hEq⟩ := convex_reference_energy_identity_l2 hp hb hσ u
    (he ▸ ENNReal.ofReal_ne_top)
  have hE0 : 0 ≤ NlsGge.Atomic.I010.spectralEnergy (evenSeries σ) u :=
    mul_nonneg (by positivity) (integral_nonneg hn)
  rw [he, ENNReal.toReal_ofReal hE0] at hEq
  exact ⟨hi, hA, hR, hsum.tsum_eq.trans hEq⟩

/-- Every physical charge is the corresponding extended spectral moment.
No absolute-energy finiteness is needed to establish the term identity. -/
theorem physical_charge_extended_moment (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) (j : ℕ) :
    ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal ((2 * x / L) ^ (2 * j) *
        actualGapHeightE02_38 (unitL2 L u) x)) =
      ENNReal.ofReal (periodCharge j L u.val.toFun) := by
  obtain ⟨hi, he⟩ := spectral_measure_unit_integral (fun r : ℝ => r ^ (2 * j))
    L hL u (spectral_moments L hL u j).1
  have hn (x : ℝ) : 0 ≤ (2 * x / L) ^ (2 * j) *
      actualGapHeightE02_38 (unitL2 L u) x :=
    mul_nonneg (by rw [pow_mul]; positivity) (actualGapHeightE02_38_nonneg _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),
    ← ENNReal.ofReal_mul (by positivity), ← he, (spectral_moments L hL u j).2]

/-- Tonelli identifies the FULL extended absolute-charge series and absolute
spectral energy before either is known finite. Every j, including zero, is
retained, and the physical factor is 2/(πL). -/
theorem absolute_charge_extended_energy_eq_spectral {p b : ℝ} (hp : 2 < p)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries (fun j => |σ j|) (2 * x / L) *
        actualGapHeightE02_38 (unitL2 L u) x)) =
      ∑' j : ℕ, ENNReal.ofReal (|σ j| * periodCharge j L u.val.toFun) := by
  rw [absolute_spectral_energy_eq_tsum hp hσ L hL]
  apply tsum_congr
  intro j
  rw [physical_charge_extended_moment L hL, ENNReal.ofReal_mul (abs_nonneg _)]

/-- On the genuine smooth physical carrier, finite absolute spectral energy
is equivalent to absolute-charge summability, rather than an added premise. -/
theorem absolute_charge_summable_iff_spectral {p b : ℝ} (hp : 2 < p)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    Summable (fun j : ℕ => |σ j| * periodCharge j L u.val.toFun) ↔
      ENNReal.ofReal (2 / (Real.pi * L)) *
        (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries (fun j => |σ j|) (2 * x / L) *
          actualGapHeightE02_38 (unitL2 L u) x)) ≠ ⊤ := by
  rw [absolute_charge_extended_energy_eq_spectral hp hσ L hL]
  have hn (j : ℕ) : 0 ≤ |σ j| * periodCharge j L u.val.toFun :=
    mul_nonneg (abs_nonneg _) (NlsGge.Hierarchy.Positive.periodCharge_nonneg j L hL.le _)
  constructor
  · intro h
    rw [← ENNReal.ofReal_tsum_of_nonneg hn h]
    exact ENNReal.ofReal_ne_top
  · intro h
    exact (ENNReal.summable_toReal h).congr (fun j => ENNReal.toReal_ofReal (hn j))

/-- The full physical charge/action/remainder identity with actual gap
actions, on every smooth field of finite absolute charge energy. No Birkhoff
interface, prior H¹ assumption, Fourier cutoff or finite-gap support is used. -/
theorem physical_absolute_charge_gap_identity {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (habs : Summable (fun j : ℕ => |σ j| * periodCharge j L u.val.toFun)) :
    Summable (fun n : ℤ => evenSeries σ (2 * Real.pi * n / L) *
      (L⁻¹ * actualGapActionAllE02_38 (unitL2 L u) n)) ∧
    Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L (unitL2 L u) n|) ∧
    energyOf σ L u =
      (∑' n : ℤ, evenSeries σ (2 * Real.pi * n / L) *
        (L⁻¹ * actualGapActionAllE02_38 (unitL2 L u) n)) +
        remainderLFP (evenSeries σ) L (unitL2 L u) := by
  have he := (absolute_charge_energy_eq_spectral hp hb hσ L hL u habs).2
  have h := physical_convex_reference_energy_identity_l2 hp hb hσ L hL (unitL2 L u)
    (by rw [he]; exact ENNReal.ofReal_ne_top)
  have hE0 : 0 ≤ energyOf σ L u := by
    obtain ⟨B, η, hW⟩ := hσ
    obtain ⟨_, _, hE⟩ := spectral_energy_of_summable hp hb L hL u σ B hW.2.2.1 habs
    rw [hE]
    exact integral_nonneg (fun r => (IsConvexReference.evenSeries_pos
      (lt_trans zero_lt_two hp) ⟨B, η, hW⟩ r).le)
  simpa only [he, ENNReal.toReal_ofReal hE0] using h

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
