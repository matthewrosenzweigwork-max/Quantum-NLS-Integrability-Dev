import NlsGge.InfiniteVolume.Moments.MO13Interface
import NlsGge.InfiniteVolume.Moments.MO13Bridge
import NlsGge.InfiniteVolume.Moments.ChargeMeansCore
import NlsGge.Signed.Convexification
import NlsGge.Signed.IdentificationUniqueness
import NlsGge.Hierarchy.Positive.Coercivity
import NlsGge.Signed.FiniteGapChartDensity

/-! MO-01 r73 (static): the MO-01 root, conditional on the exact approved MO-13 statement (`MO13Statement`) ONLY.  `MO01Statement` is the
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology InformationTheory
open NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal ContDiff

namespace NlsGge.Signed.Periodic.CP7MO01Probe

/-- `W = S + P`: convex reference `σ` plus a correction supported on the indices `0..m` with coefficients `a`. -/
def correctedCoefficients (σ : ℕ → ℝ) (m : ℕ) (a : Fin (m + 1) → ℝ) : ℕ → ℝ :=
  fun j => σ j + if h : j < m + 1 then a ⟨j, h⟩ else 0

/-- the extended charge mean `𝔼_μ Q_{2j,L} = ∫⁻ Q_{2j,L} dμ` (`Q_{2j,L} ≥ 0`) -/
def chargeMeanExt (j : ℕ) (L : ℝ) (μ : Measure (SmoothPeriodic L)) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (periodCharge j L u.val.toFun) ∂μ

end NlsGge.Signed.Periodic.CP7MO01Probe

namespace NlsGge.InfiniteVolume.Moments
open NlsGge.Signed.Periodic.CP7FP01Probe NlsGge.Signed.Periodic.CP7MO01Probe

/-- the exact approved MO-01 type (`factorial_charge_means`) as a `Prop`. -/
def MO01Statement : Prop :=

    -- (1) every admissible physical symbol: one constant `C_W` before `j` and `L`; finiteness before division
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∃ CW : ℝ, 0 ≤ CW ∧
        ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          chargeMeanExt j L μ < ⊤ ∧
          factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) ∧
    -- (2) one fixed convex reference `S` and finite polynomial support `0..m`: one constant for all correction
    --     coefficient vectors in a compact set (no sign or nonvanishing condition on any coefficient)
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ), IsConvexReferenceWith p b σ BS η →
      ∀ (m : ℕ) (K : Set (Fin (m + 1) → ℝ)), IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ a ∈ K, ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit (correctedCoefficients σ m a) L (lt_of_lt_of_le one_pos hL) μ →
          chargeMeanExt j L μ < ⊤ ∧
          factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ C * ((j : ℝ) + 1) ^ (p / 2 - 1)) 

namespace MO01Root

theorem isProb_of_canonical (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    (h : IsFourierCanonicalLimit β L hL μ) : IsProbabilityMeasure μ := by
  obtain ⟨hE, hpos, hfin, hlim⟩ := h
  have hN : ∀ N, IsProbabilityMeasure (normalizedFourierCoordinateMeasure β L N (hE N) (hpos N) (hfin N)) := by
    intro N
    constructor
    rw [normalizedFourierCoordinateMeasure, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hpos N).ne' (hfin N).ne
  have h1 := hlim 1 le_rfl (BoundedContinuousFunction.const _ (1 : ℝ))
  have e : (fun N : ℕ => ∫ z, (BoundedContinuousFunction.const (PeriodicSobolev L 1) (1 : ℝ))
      (physicalSobolevEmbedding L hL 1 (fourierSmooth L hL.ne' N z))
        ∂(normalizedFourierCoordinateMeasure β L N (hE N) (hpos N) (hfin N))) = fun _ => (1 : ℝ) := by
    funext N
    haveI := hN N
    simp
  rw [e] at h1
  have h2 : (1 : ℝ) = ∫ u, (BoundedContinuousFunction.const (PeriodicSobolev L 1) (1 : ℝ))
      (physicalSobolevEmbedding L hL 1 u) ∂μ := tendsto_nhds_unique tendsto_const_nhds h1
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h2
  constructor
  have h3 : (μ Set.univ).toReal = 1 := by simpa [Measure.real] using h2.symm
  exact (ENNReal.toReal_eq_one_iff _).mp h3

theorem finiteCoefficients_apply (m : ℕ) (a : Fin (m + 1) → ℝ) (j : ℕ) :
    CP7MO13Probe.finiteCoefficients m a j = if h : j < m + 1 then a ⟨j, h⟩ else 0 := by
  unfold CP7MO13Probe.finiteCoefficients
  rw [Finsupp.finset_sum_apply]
  by_cases h : j < m + 1
  · rw [dif_pos h, Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro i _ hi
      have : (i : ℕ) ≠ j := fun e => hi (Fin.ext e)
      simp [Finsupp.single_apply, this]
    · simp
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (i : ℕ) ≠ j := fun e => h (e ▸ i.2)
    simp [Finsupp.single_apply, this]


theorem part2 (h13 : MO13Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (BS η : ℝ)
    (hσ : IsConvexReferenceWith p b σ BS η) (m : ℕ) (K : Set (Fin (m + 1) → ℝ)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ K, ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
      IsFourierCanonicalLimit (correctedCoefficients σ m a) L (lt_of_lt_of_le one_pos hL) μ →
      chargeMeanExt j L μ < ⊤ ∧
      factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ C * ((j : ℝ) + 1) ^ (p / 2 - 1) := by
  have h := h13 p b hp hb σ BS η hσ
  dsimp only at h
  obtain ⟨B', hSj, hEF, hPF, hFF, hEG, hPG, hFG, μ0, Z, Zsub, hμ, hZs, hTilt, hZ0, ⟨C, hC0, hCj⟩, hcmp⟩ := h
  obtain ⟨D, CP, hD0, hCP0, hD⟩ := hcmp m K hK
  have hη : 0 < η := hσ.2.1
  refine ⟨(4 / η) * (2 * D + C), by positivity, ?_⟩
  intro a ha j L hL ν hν
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  set P := CP7MO13Probe.finiteCoefficients m a with hPdef
  have hcoef : CP7MO13Probe.coefficients σ P = correctedCoefficients σ m a := by
    funext i
    unfold CP7MO13Probe.coefficients correctedCoefficients
    rw [hPdef, finiteCoefficients_apply]
  have hcan0 : IsFourierCanonicalLimit (CP7MO13Probe.coefficients σ P) L hL0 (μ0 L hL0 P) :=
    MO13Bridge.isFourierCanonicalLimit_of_mo13 _ L hL0 (hEF L hL0 P) (hPF L hL0 P) (hFF L hL0 P) _
      (fun m' H => ((hμ L hL0 P).2.2.2.2.2.2 m' H).1)
  have hcan0' : IsFourierCanonicalLimit (correctedCoefficients σ m a) L hL0 (μ0 L hL0 P) := by
    rw [← hcoef]; exact hcan0
  haveI hνp : IsProbabilityMeasure ν := isProb_of_canonical _ L _ ν hν
  haveI hμp : IsProbabilityMeasure (μ0 L hL0 P) := (hμ L hL0 P).1
  haveI hμ0p : IsProbabilityMeasure (μ0 L hL0 0) := (hμ L hL0 0).1
  have hνeq : ν = μ0 L hL0 P := fourierCanonicalLimit_unique _ L hL0 hν hcan0'
  have hall := hD a ha L hL0 hL
  try dsimp only at hall
  obtain ⟨-, -, -, -, -, -, -, hFint, -, hac, hllrint, hllreq, -, -, -, hent, -, -⟩ := hall
  have hCj' := hCj j L hL0 hL
  try dsimp only at hCj'
  obtain ⟨-, -, -, -, hwm, hwint, -, hwpos, -, hwlog⟩ := hCj'
  have hω : 0 < factorialWeight p b j := by unfold factorialWeight; positivity
  have hQm : Measurable (fun u : SmoothPeriodic L => periodCharge j L u.val.toFun) :=
    (FiniteGap.measurable_periodCharge_smoothLocal L j).comp measurable_subtype_coe
  have hQ0 : ∀ u : SmoothPeriodic L, 0 ≤ periodCharge j L u.val.toFun := fun u => periodCharge_nonneg j L hL0.le _
  have hM : ∫⁻ u, ENNReal.ofReal (Real.exp ((η * factorialWeight p b j / 4) * periodCharge j L u.val.toFun))
      ∂(μ0 L hL0 0) ≤ ENNReal.ofReal (Real.exp (C * L * ((j : ℝ) + 1) ^ (p / 2 - 1))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hwint (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (Real.exp_log hwpos).symm.le.trans (Real.exp_le_exp.mpr hwlog)
  have hE : ∫ u, llr (μ0 L hL0 P) (μ0 L hL0 0) u ∂(μ0 L hL0 P) ≤ 2 * D * L := by
    rw [integral_congr_ae hllreq, integral_sub hFint (integrable_const _), integral_const]
    simpa using hent
  have hmain := ChargeMeansGeneric.charge_mean_of_reserves hac hllrint hQm hQ0 hω hη hL0 hD0 hC0
    (j := (j : ℝ) + 1) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by linarith) hE hM
  rw [hνeq]
  exact hmain

theorem MO01_of_MO13 (h13 : MO13Statement) : MO01Statement := by
  refine ⟨?_, ?_⟩
  · intro p b hp hb β hβ
    obtain ⟨B, κ, R, hadm⟩ := hβ
    obtain ⟨a₀, a₂, η, ha0, ha2, hη, hconv, -⟩ := exists_convex_reference hp hb hadm
    set σ := physicalCorrection β a₀ a₂ with hσdef
    let a : Fin 2 → ℝ := ![-a₀, -a₂]
    obtain ⟨C, hC0, hC⟩ := part2 h13 p b hp hb σ _ η hconv 1 {a} isCompact_singleton
    refine ⟨C, hC0, fun j L hL μ hμ => hC a rfl j L hL μ ?_⟩
    have hβeq : correctedCoefficients σ 1 a = β := by
      funext i
      unfold correctedCoefficients
      rcases i with _ | _ | i
      · simp [hσdef, physicalCorrection, a]
      · simp [hσdef, physicalCorrection, a]
      · simp [hσdef, physicalCorrection]
    rw [hβeq]; exact hμ
  · intro p b hp hb σ BS η hσ m K hK
    exact part2 h13 p b hp hb σ BS η hσ m K hK


end MO01Root
end NlsGge.InfiniteVolume.Moments
end
