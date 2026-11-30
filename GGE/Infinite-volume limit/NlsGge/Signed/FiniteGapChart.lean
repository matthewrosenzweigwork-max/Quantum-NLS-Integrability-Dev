import NlsGge.Signed.PeriodicGaussian
import NlsGge.Sobolev.SmoothFourier
import NlsGge.Signed.Retained.BirkhoffClauses
import NlsGge.Signed.ReferenceDefinitions
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Signed.BirkhoffInterfaceBridge

/-!
# DEF-FINITE-ENSEMBLES, finite-gap component: the finite-gap chart `Φ_L⁻¹` on active-set coordinates

CP7 hard-chain, round 30.  Source: `spec/DEFINITION_REGISTRY.md` §DEF-FINITE-ENSEMBLES ("the finite-gap law is the inverse
Birkhoff pushforward of `e^{-E_{W,L}(Φ_L⁻¹ z)} ∏_{n∈Λ} d²z_n`, with other coordinates zero, after normalization").

For a finite active set `Λ ⊂ ℤ`, `L > 0` and `z : Λ → ℂ`:
* `extZeroLp Λ z ∈ ℓ²(ℤ)` extends `z` by zero (all other coordinates, including zero mode if absent, are `0`);
* `unitChartL2 L Λ z := Φ⁻¹(√L · extZeroLp Λ z) ∈ L²(ℝ/ℤ)` with the SAME concrete `physicalInverseBirkhoff`
  (the physical normalization `Φ_L(u) = L^{-1/2} Φ(L u(L·))`);
* its Fourier series is summable with all derivatives (IN-BIRKHOFF clause B7 mechanism: finite support ⇒ all `H^k`), and
  `unitChartFun` is that explicit Fourier series (no choice, no fallback);
* `finiteGapChart L hL Λ z : SmoothPeriodic L` is the physical field `x ↦ L⁻¹ · unitChartFun (L⁻¹ x)`.
Measurability `measurable_finiteGapChart` is proved for the Borel structure of smooth fields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.Birkhoff NlsGge.Sobolev38
open scoped ContDiff

namespace NlsGge.Signed.Periodic.FiniteGap

/-- Active-set coordinates extended by zero, as a function on `ℤ`. -/
def extZeroFun (Λ : Finset ℤ) (z : Λ → ℂ) : ℤ → ℂ :=
  fun n => if h : n ∈ Λ then z ⟨n, h⟩ else 0

theorem extZeroFun_support_finite (Λ : Finset ℤ) (z : Λ → ℂ) :
    (Function.support (extZeroFun Λ z)).Finite := by
  refine Λ.finite_toSet.subset ?_
  intro n hn
  by_contra h
  apply hn
  simp only [extZeroFun, dite_eq_right_iff]; exact fun hn' => absurd hn' h

theorem extZeroFun_memℓp (Λ : Finset ℤ) (z : Λ → ℂ) : Memℓp (extZeroFun Λ z) 2 :=
  Memℓp.of_exponent_ge (memℓp_zero (extZeroFun_support_finite Λ z)) (by simp)

/-- Active-set coordinates extended by zero, in `ℓ²(ℤ)`. -/
def extZeroLp (Λ : Finset ℤ) (z : Λ → ℂ) : lp (fun _ : ℤ => ℂ) 2 :=
  ⟨extZeroFun Λ z, extZeroFun_memℓp Λ z⟩

/-- `extZeroLp` as a real-linear map (finite-dimensional source, hence continuous). -/
def extZeroLinear (Λ : Finset ℤ) : (Λ → ℂ) →ₗ[ℝ] lp (fun _ : ℤ => ℂ) 2 where
  toFun := extZeroLp Λ
  map_add' z w := by
    apply lp.ext; funext n
    show extZeroFun Λ (z + w) n = extZeroFun Λ z n + extZeroFun Λ w n
    unfold extZeroFun; split_ifs <;> simp
  map_smul' c z := by
    apply lp.ext; funext n
    show extZeroFun Λ (c • z) n = c • extZeroFun Λ z n
    unfold extZeroFun; split_ifs <;> simp

theorem continuous_extZeroLp (Λ : Finset ℤ) : Continuous (extZeroLp Λ) :=
  (extZeroLinear Λ).continuous_of_finiteDimensional

/-- The unit-period `L²` field `Φ⁻¹(√L · ext₀ z)` of the SAME concrete Birkhoff map. -/
def unitChartL2 (L : ℝ) (Λ : Finset ℤ) (z : Λ → ℂ) : PhysicalL2 :=
  physicalInverseBirkhoff ((Real.sqrt L : ℂ) • extZeroLp Λ z)

/-- Its Fourier coefficients. -/
def chartCoeff (L : ℝ) (Λ : Finset ℤ) (z : Λ → ℂ) (n : ℤ) : ℂ :=
  physicalFourier (unitChartL2 L Λ z) n

theorem continuous_chartCoeff (L : ℝ) (Λ : Finset ℤ) (n : ℤ) :
    Continuous (fun z : Λ → ℂ => chartCoeff L Λ z n) := by
  have hΦ : Continuous physicalInverseBirkhoff :=
    continuous_iff_continuousAt.mpr fun w => (NlsGge.Signed.Periodic.OpusBridge.inverse_analytic w (Set.mem_univ w)).continuousAt
  have hz : Continuous (fun z : Λ → ℂ => (Real.sqrt L : ℂ) • extZeroLp Λ z) :=
    (continuous_extZeroLp Λ).const_smul ((Real.sqrt L : ℂ))
  have hev : Continuous (fun w : lp (fun _ : ℤ => ℂ) 2 => w n) :=
    (lp.evalCLM (p := (2 : ENNReal)) (E := fun _ : ℤ => ℂ) (𝕜 := ℂ) n).continuous
  have h := hev.comp ((physicalFourierL2.continuous).comp (hΦ.comp hz))
  refine h.congr fun z => ?_
  simp only [Function.comp_apply, chartCoeff, unitChartL2]
  exact physicalFourierL2_apply _ n

/-- Finite support of the coordinates puts the inverse image in every `H^k` (IN-BIRKHOFF clause B7 mechanism). -/
theorem chartCoeff_sobolev (L : ℝ) (Λ : Finset ℤ) (z : Λ → ℂ) (k : ℕ) :
    SobolevSquareSummable (k : ℝ) (fun n => chartCoeff L Λ z n) := by
  set y : lp (fun _ : ℤ => ℂ) 2 := (Real.sqrt L : ℂ) • extZeroLp Λ z with hy
  have hfin : (Function.support (y : ℤ → ℂ)).Finite := by
    refine (extZeroFun_support_finite Λ z).subset ?_
    intro n hn
    simp only [Function.mem_support] at hn ⊢
    intro h0
    apply hn
    rw [hy, lp.coeFn_smul, Pi.smul_apply]
    show (Real.sqrt L : ℂ) • extZeroFun Λ z n = 0
    rw [h0, smul_zero]
  have hk := NlsGge.Signed.Retained.BirkhoffClauses.mem_seqSobolev38_of_finite_support
    (y : ℤ → ℂ) hfin (k : ℝ)
  have hemb : sequenceSobolevEmbed k (carrierMk38 (k : ℝ) (y : ℤ → ℂ) hk) = y := by
    apply lp.ext
    funext n
    have h1 := congrFun (sequenceSobolevEmbed_coe k (carrierMk38 (k : ℝ) (y : ℤ → ℂ) hk)) n
    rw [h1, carrierCoe38_mk]
  have h := ((NlsGge.Signed.Periodic.OpusBridge.inverse_compat_inverse k)
    (carrierMk38 (k : ℝ) (y : ℤ → ℂ) hk)).1
  rw [hemb] at h
  exact (fourierSeq38_mem_iff (k : ℝ) _).1 h

theorem chartCoeff_amplitude (L : ℝ) (Λ : Finset ℤ) (z : Λ → ℂ) (k : ℕ) :
    Summable (fun n : ℤ => japaneseBracket n ^ k * ‖chartCoeff L Λ z n‖) :=
  summable_sobolev_amplitude k (fun n => chartCoeff L Λ z n) (chartCoeff_sobolev L Λ z (k + 1))

/-- The explicit unit-period field: the Fourier series of `Φ⁻¹(√L · ext₀ z)`. -/
def unitChartFun (L : ℝ) (Λ : Finset ℤ) (z : Λ → ℂ) (y : ℝ) : ℂ :=
  ∑' n : ℤ, fourierRealTerm n (chartCoeff L Λ z n) y

theorem unitChartFun_contDiff (L : ℝ) (Λ : Finset ℤ) (z : Λ → ℂ) :
    ContDiff ℝ ∞ (unitChartFun L Λ z) :=
  contDiff_tsum (fun n => contDiff_fourierRealTerm n (chartCoeff L Λ z n))
    (fun k _ => (chartCoeff_amplitude L Λ z k).mul_left ((2 * Real.pi) ^ k))
    (fun k n y _ => norm_iteratedFDeriv_fourierRealTerm_le n (chartCoeff L Λ z n) k y)

theorem unitChartFun_periodic (L : ℝ) (Λ : Finset ℤ) (z : Λ → ℂ) :
    Function.Periodic (unitChartFun L Λ z) 1 := by
  intro y
  unfold unitChartFun fourierRealTerm
  refine tsum_congr fun n => ?_
  simp only [AddCircle.coe_add_period]

/-- **The finite-gap chart** `Φ_L⁻¹`: active-set coordinates `z : Λ → ℂ` (others zero) to the smooth `L`-periodic field
`x ↦ L⁻¹ · v(L⁻¹ x)`, `v` the unit-period field of `Φ⁻¹(√L · ext₀ z)`. -/
def finiteGapChart (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) : SmoothPeriodic L :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff
    (fun x => (L : ℂ)⁻¹ * unitChartFun L Λ z (L⁻¹ * x))
    (contDiff_const.mul ((unitChartFun_contDiff L Λ z).comp (contDiff_const.mul contDiff_id))), by
    intro x
    change (L : ℂ)⁻¹ * unitChartFun L Λ z (L⁻¹ * (x + L)) = (L : ℂ)⁻¹ * unitChartFun L Λ z (L⁻¹ * x)
    rw [mul_add, inv_mul_cancel₀ hL.ne', unitChartFun_periodic]⟩

/-- Derivatives of the unit field are the termwise derivative series. -/
theorem iteratedDeriv_unitChartFun (L : ℝ) (Λ : Finset ℤ) (z : Λ → ℂ) (k : ℕ) (y : ℝ) :
    iteratedDeriv k (unitChartFun L Λ z) y =
      ∑' n : ℤ, chartCoeff L Λ z n * iteratedDeriv k (fourierRealTerm n 1) y := by
  have hT := iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := (⊤ : ℕ∞))
    (f := fun n : ℤ => fourierRealTerm n (chartCoeff L Λ z n))
    (fun n => contDiff_fourierRealTerm n (chartCoeff L Λ z n))
    (fun k _ => (chartCoeff_amplitude L Λ z k).mul_left ((2 * Real.pi) ^ k))
    (fun k n y _ => norm_iteratedFDeriv_fourierRealTerm_le n (chartCoeff L Λ z n) k y)
    (k := k) (by exact_mod_cast le_top) y
  rw [iteratedDeriv_eq_iteratedFDeriv]
  unfold unitChartFun
  rw [hT]
  have hS : Summable (fun n : ℤ => iteratedFDeriv ℝ k (fourierRealTerm n (chartCoeff L Λ z n)) y) := by
    refine Summable.of_norm_bounded ((chartCoeff_amplitude L Λ z k).mul_left ((2 * Real.pi) ^ k)) ?_
    intro n
    exact norm_iteratedFDeriv_fourierRealTerm_le n (chartCoeff L Λ z n) k y
  rw [ContinuousMultilinearMap.tsum_eval hS]
  refine tsum_congr fun n => ?_
  rw [← iteratedDeriv_eq_iteratedFDeriv]
  have hfun : fourierRealTerm n (chartCoeff L Λ z n) =
      fun y => chartCoeff L Λ z n * fourierRealTerm n 1 y := by
    funext y; simp [fourierRealTerm]
  rw [hfun, iteratedDeriv_const_mul _ ((contDiff_fourierRealTerm n 1).contDiffAt.of_le
    (by exact_mod_cast le_top))]

/-- Derivatives of the physical chart field. -/
theorem iteratedDeriv_finiteGapChart (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (finiteGapChart L hL Λ z).val.toFun x =
      (L : ℂ)⁻¹ * ((L⁻¹ : ℝ) ^ k • iteratedDeriv k (unitChartFun L Λ z) (L⁻¹ * x)) := by
  change iteratedDeriv k (fun x => (L : ℂ)⁻¹ * unitChartFun L Λ z (L⁻¹ * x)) x = _
  have hc : ContDiff ℝ k (fun x => unitChartFun L Λ z (L⁻¹ * x)) :=
    ((unitChartFun_contDiff L Λ z).comp (contDiff_const.mul contDiff_id)).of_le
      (by exact_mod_cast le_top)
  rw [iteratedDeriv_const_mul _ hc.contDiffAt]
  congr 1
  have h := iteratedDeriv_comp_const_smul (n := k)
    ((unitChartFun_contDiff L Λ z).of_le (by exact_mod_cast le_top)) (L⁻¹)
  exact congrFun h x

/-- **Measurability** of the finite-gap chart for the Borel structure of smooth `L`-periodic fields. -/
theorem measurable_finiteGapChart (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) :
    Measurable (finiteGapChart L hL Λ) := by
  let : LocallyCompactSpace (((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
    (⊤ : TopologicalSpace.Opens ℝ).isOpen.locallyCompactSpace
  apply Measurable.subtype_mk
  change @Measurable (Λ → ℂ) NlsGge.InfiniteVolume.SmoothLocal _ (borel _)
    (fun z => (finiteGapChart L hL Λ z).val)
  rw [show borel NlsGge.InfiniteVolume.SmoothLocal =
      (borel (ℕ → C(((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ), ℂ))).comap
        (fun u : NlsGge.InfiniteVolume.SmoothLocal => fun k : ℕ => u.jet k) from borel_comap]
  apply measurable_comap_iff.mpr
  rw [← BorelSpace.measurable_eq (α := ℕ → C(((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ), ℂ))]
  apply Measurable.of_eval
  intro k
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  change Measurable (fun z : Λ → ℂ => iteratedDeriv k (finiteGapChart L hL Λ z).val.toFun x.val)
  simp_rw [iteratedDeriv_finiteGapChart L hL Λ _ k x.val, iteratedDeriv_unitChartFun]
  have hT : Measurable (fun z : Λ → ℂ => ∑' n : ℤ,
      chartCoeff L Λ z n * iteratedDeriv k (fourierRealTerm n 1) (L⁻¹ * x.val)) :=
    Measurable.tsum fun n => (continuous_chartCoeff L Λ n).measurable.mul_const _
  refine measurable_const.mul ?_
  exact hT.const_smul ((L⁻¹ : ℝ) ^ k)

local instance : IsProbabilityMeasure spatialMeasure := by
  unfold spatialMeasure
  infer_instance

/-! ### Identification: the chart realizes `Φ_L⁻¹` (coordinates `z` on `Λ`, zero elsewhere) -/

theorem chartCoeff_summable_circle (L : ℝ) (Λ : Finset ℤ) (z : Λ → ℂ) :
    Summable (fun n : ℤ => chartCoeff L Λ z n • (fourier n : C(PhysicalCircle, ℂ))) := by
  apply Summable.of_norm
  simpa only [norm_smul, fourier_norm, mul_one, pow_zero, one_mul] using chartCoeff_amplitude L Λ z 0

/-- The unit field as a continuous function on the circle (its Fourier series in `C(𝕋)`). -/
theorem unitChartFun_eq_circle (L : ℝ) (Λ : Finset ℤ) (z : Λ → ℂ) (y : ℝ) :
    (∑' n : ℤ, chartCoeff L Λ z n • (fourier n : C(PhysicalCircle, ℂ))) (y : PhysicalCircle) =
      unitChartFun L Λ z y := by
  have h := (chartCoeff_summable_circle L Λ z).hasSum.mapL
    (ContinuousMap.evalCLM ℂ (y : PhysicalCircle))
  change HasSum (fun n : ℤ => fourierRealTerm n (chartCoeff L Λ z n) y) _ at h
  exact h.tsum_eq.symm

/-- The `L²` class of the unit field is `Φ⁻¹(√L · ext₀ z)`. -/
theorem toLp_unitChart (L : ℝ) (Λ : Finset ℤ) (z : Λ → ℂ) :
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
        (∑' n : ℤ, chartCoeff L Λ z n • (fourier n : C(PhysicalCircle, ℂ))) =
      unitChartL2 L Λ z := by
  have h := (chartCoeff_summable_circle L Λ z).hasSum.mapL
    (ContinuousMap.toLp 2 spatialMeasure ℂ)
  simp only [map_smul] at h
  change HasSum (fun n : ℤ => chartCoeff L Λ z n • fourierLp (T := (1 : ℝ)) 2 n)
    (ContinuousMap.toLp 2 spatialMeasure ℂ _) at h
  exact h.unique (hasSum_fourier_series_L2 (unitChartL2 L Λ z))

/-- Any smooth unit-period field equal to `y ↦ L · u(L y)` for `u = finiteGapChart L hL Λ z` has `L²` class
`Φ⁻¹(√L · ext₀ z)` (applies to the literal `periodUnitize L u` of IN-PHYSICAL-PERIOD). -/
theorem toLp_unitize_finiteGapChart (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ)
    (v : SmoothPeriodic 1)
    (hv : ∀ y : ℝ, v.val.toFun y = (L : ℂ) * (finiteGapChart L hL Λ z).val.toFun (L * y)) :
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 v) = unitChartL2 L Λ z := by
  rw [← toLp_unitChart]
  congr 1
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [show ((y : ℝ) : AddCircle (1 : ℝ)) = (y : PhysicalCircle) from rfl, smoothCircle_coe,
      unitChartFun_eq_circle, hv y]
    change (L : ℂ) * ((L : ℂ)⁻¹ * unitChartFun L Λ z (L⁻¹ * (L * y))) = unitChartFun L Λ z y
    have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [mul_inv_cancel_left₀ hLC, inv_mul_cancel_left₀ hL.ne']

/-- `Φ(Φ⁻¹(√L · ext₀ z)) = √L · ext₀ z` (G6013 right inverse). -/
theorem physicalBirkhoff_unitChartL2 (L : ℝ) (Λ : Finset ℤ) (z : Λ → ℂ) :
    physicalBirkhoff (unitChartL2 L Λ z) = (Real.sqrt L : ℂ) • extZeroLp Λ z :=
  NlsGge.Signed.Periodic.OpusBridge.inverse_right _

/-- The physical coordinates `L^{-1/2} Φ(·)_n` of the chart are `z` on `Λ` and `0` elsewhere. -/
theorem chart_coordinates (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) (n : ℤ) :
    (Real.sqrt L : ℂ)⁻¹ * physicalBirkhoff (unitChartL2 L Λ z) n = extZeroFun Λ z n := by
  rw [physicalBirkhoff_unitChartL2, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  have hs : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
  rw [inv_mul_cancel₀ hs, one_mul]
  rfl

/-! ### The finite-gap canonical law (DEF-FINITE-ENSEMBLES, finite-gap part) -/

open NlsGge.Hierarchy.Positive
open scoped ENNReal

/-- Domain witness: the complete charge series of `W = Σ β_j r^{2j}` converges at every finite-gap field of `Λ`. -/
def FiniteGapEnergySummable (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) : Prop :=
  ∀ z : Λ → ℂ, Summable (fun j : ℕ => β j * periodCharge j L (finiteGapChart L hL Λ z).val.toFun)

/-- Complete energy `E_{W,L}(Φ_L⁻¹ z)`, only on its summability domain. -/
def finiteGapEnergy (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (_hE : FiniteGapEnergySummable β L hL Λ) (z : Λ → ℂ) : ℝ :=
  NlsGge.Signed.chargeEnergy β (fun j => periodCharge j L (finiteGapChart L hL Λ z).val.toFun)

/-- The density `e^{-E_{W,L}(Φ_L⁻¹ z)}` against planar Lebesgue measure `∏_{n∈Λ} d²z_n`. -/
def finiteGapDensity (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable β L hL Λ) (z : Λ → ℂ) : ℝ :=
  Real.exp (-finiteGapEnergy β L hL Λ hE z)

/-- The finite-gap partition, extended-nonnegative until finiteness is proved. -/
def finiteGapPartition (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable β L hL Λ) : ℝ≥0∞ :=
  ∫⁻ z : Λ → ℂ, ENNReal.ofReal (finiteGapDensity β L hL Λ hE z)

/-- Normalized active-set coordinate measure, only on the positive finite partition domain. -/
def finiteGapCoordinateMeasure (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable β L hL Λ)
    (_hpos : 0 < finiteGapPartition β L hL Λ hE) (_hfin : finiteGapPartition β L hL Λ hE < ⊤) :
    Measure (Λ → ℂ) :=
  (finiteGapPartition β L hL Λ hE)⁻¹ •
    (volume.withDensity (fun z => ENNReal.ofReal (finiteGapDensity β L hL Λ hE z)))

/-- **The finite-gap canonical law** on smooth `L`-periodic fields: pushforward by the (measurable) chart `Φ_L⁻¹`. -/
def finiteGapLaw (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable β L hL Λ)
    (hpos : 0 < finiteGapPartition β L hL Λ hE) (hfin : finiteGapPartition β L hL Λ hE < ⊤) :
    Measure (SmoothPeriodic L) :=
  (finiteGapCoordinateMeasure β L hL Λ hE hpos hfin).map (finiteGapChart L hL Λ)

theorem isProbabilityMeasure_finiteGapCoordinateMeasure (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable β L hL Λ)
    (hpos : 0 < finiteGapPartition β L hL Λ hE) (hfin : finiteGapPartition β L hL Λ hE < ⊤) :
    IsProbabilityMeasure (finiteGapCoordinateMeasure β L hL Λ hE hpos hfin) := by
  constructor
  rw [finiteGapCoordinateMeasure, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne

theorem isProbabilityMeasure_finiteGapLaw (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable β L hL Λ)
    (hpos : 0 < finiteGapPartition β L hL Λ hE) (hfin : finiteGapPartition β L hL Λ hE < ⊤) :
    IsProbabilityMeasure (finiteGapLaw β L hL Λ hE hpos hfin) := by
  have := isProbabilityMeasure_finiteGapCoordinateMeasure β L hL Λ hE hpos hfin
  exact (Measure.isProbabilityMeasure_map_iff (measurable_finiteGapChart L hL Λ).aemeasurable).2 this

end NlsGge.Signed.Periodic.FiniteGap
