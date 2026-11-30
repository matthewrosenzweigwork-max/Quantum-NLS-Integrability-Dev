import NlsGge.InfiniteVolume.Nls.PeriodicCanonicalRectangles
import Mathlib.Analysis.PSeries

/-! The static mean-to-cell step of proof:ST-01. All infinite energies remain
extended nonnegative; the real majorant series is proved summable first.
The only conditional mathematical inputs are the COMPLETE FP-08 and MO-01. -/
set_option autoImplicit false
noncomputable section
open scoped NNReal ENNReal ContDiff
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe
open NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume.Nls
namespace NlsGge.Thermodynamic.ST01Static
variable (hFP08 :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)), IsProbabilityMeasure μ →
      IsFourierCanonicalLimit β L hL μ →
    ∀ S : ℝ → SmoothPeriodic L → SmoothPeriodic L,
      (∀ u, S 0 u = u) →
      (∀ u : SmoothPeriodic L,
        Continuous (fun q : ℝ × ℝ => (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => deriv (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => iteratedDeriv 2 (S q.1 u).val.toFun q.2)) →
      (∀ (u : SmoothPeriodic L) (t x : ℝ),
        HasDerivAt (fun s => (S s u).val.toFun x)
          (-Complex.I * (-iteratedDeriv 2 (S t u).val.toFun x +
            2 * ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (S t u).val.toFun x)) t) →
      (∀ m : ℕ, 1 ≤ m → @Measurable (SmoothPeriodic L) (PeriodicSobolev L m) _
        (borel (PeriodicSobolev L m)) (physicalSobolevEmbedding L hL m)) ∧
      (∀ t : ℝ, Measurable (S t) ∧ μ.map (S t) = μ) ∧
      (∀ y : ℝ, Measurable (CP7FP08Probe.periodTranslate L y) ∧
        μ.map (CP7FP08Probe.periodTranslate L y) = μ) ∧
      (∀ α : ℝ, Measurable (phaseRotate L α) ∧ μ.map (phaseRotate L α) = μ))


variable (hMO01 :
      (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
        ∃ CW : ℝ, 0 ≤ CW ∧
          ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            CP7FP01Probe.IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
            (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ) < ⊤ ∧
            factorialWeight p b j / L *
              (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ).toReal ≤
                CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) ∧
      (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ),
        IsConvexReferenceWith p b σ BS η →
        ∀ (m : ℕ) (K : Set (Fin (m + 1) → ℝ)), IsCompact K →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ a ∈ K, ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            CP7FP01Probe.IsFourierCanonicalLimit
              (fun j => σ j + if h : j < m + 1 then a ⟨j, h⟩ else 0)
              L (lt_of_lt_of_le one_pos hL) μ →
            (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ) < ⊤ ∧
            factorialWeight p b j / L *
              (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ).toReal ≤
                C * ((j : ℝ) + 1) ^ (p / 2 - 1)))

include hFP08 hMO01

set_option maxHeartbeats 600000 in
theorem static_weighted_density_mean_le
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β) :
    ∃ CW : ℝ, 0 ≤ CW ∧
      ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (ν : ProbabilityMeasure (SmoothPeriodic L)),
        IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL)
          (ν : Measure (SmoothPeriodic L)) → ∀ x : ℝ,
        (∫⁻ u, ENNReal.ofReal
          ((b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a)) *
            density j u.val.toFun x)
          ∂(ν : Measure (SmoothPeriodic L))) ≤
          ENNReal.ofReal CW * ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a)) := by
  obtain ⟨CW, hCW, hbound⟩ := hMO01.1 p b hp hb β hβ
  refine ⟨CW, hCW, fun j L hL ν hν x => ?_⟩
  let w := b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a)
  have hw : 0 ≤ w := div_nonneg (pow_nonneg hb.le _) (mul_nonneg
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
  let P : Measure (SmoothPeriodic L) := ν
  let Q : ℝ≥0∞ := ∫⁻ u, ENNReal.ofReal (periodCharge j L u.val.toFun)
    ∂(ν : Measure (SmoothPeriodic L))
  have hcharge : Q < ⊤ ∧ factorialWeight p b j / L * Q.toReal ≤
      CW * ((j : ℝ) + 1) ^ (p / 2 - 1) := hbound j L hL ν hν
  have hFlow : PeriodicLawsConditional.FlowStatement := actual_nls_flow_interface
  have hmean : (∫⁻ u, ENNReal.ofReal (density j u.val.toFun x) ∂P) =
      ENNReal.ofReal (Q.toReal / L) := by
    have hm := periodic_density_mean_eq_of_charge_finite hFP08 hFlow p b hp hb β hβ
      L (lt_of_lt_of_le one_pos hL) ν hν j hcharge.1 0 x
    dsimp only at hm
    rw [periodic_density_lintegral_of_FP08 hFP08 hFlow p b hp hb β hβ L
      (lt_of_lt_of_le one_pos hL) ν hν] at hm
    exact hm
  have hnum := weighted_charge_mean_damping_le p a b L CW j Q.toReal hcharge.2
  change (∫⁻ u, ENNReal.ofReal (w * density j u.val.toFun x) ∂P) ≤ _
  calc
    _ = ENNReal.ofReal w * (∫⁻ u, ENNReal.ofReal (density j u.val.toFun x) ∂P) := by
      simp_rw [ENNReal.ofReal_mul hw]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (w * (Q.toReal / L)) := by
      rw [hmean, ENNReal.ofReal_mul hw]
    _ ≤ ENNReal.ofReal (CW * ((j : ℝ) + 1) ^ (p / 2 - 1 - a)) :=
      ENNReal.ofReal_le_ofReal hnum
    _ = _ := ENNReal.ofReal_mul hCW


set_option maxHeartbeats 600000 in
/-- Nonnegative Tonelli and the exact summable exponent give one finite mean
for every unit cell, every canonical law, and every period at least one. -/
theorem static_expected_cell_bound
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) :
    ∃ M : ℝ≥0, ∀ (L : ℝ) (hL : 1 ≤ L)
      (ν : ProbabilityMeasure (SmoothPeriodic L)),
      IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL)
        (ν : Measure (SmoothPeriodic L)) → ∀ n : ℤ,
      (∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        PositiveEnergy.energy p a b u.val x) ∂(ν : Measure (SmoothPeriodic L))) ≤ M := by
  obtain ⟨CW, hCW, hbound⟩ := static_weighted_density_mean_le hFP08 hMO01 p a b hp hb β hβ
  have hsum : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (p / 2 - 1 - a)) := by
    have hh := Real.summable_nat_rpow.mpr (show p / 2 - 1 - a < -1 by linarith only [ha])
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hh
  let B : ℝ≥0∞ := ENNReal.ofReal CW * ∑' j : ℕ,
    ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a))
  have hB : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum.tsum_ofReal_lt_top
  refine ⟨B.toNNReal, fun L hL ν hν n => ?_⟩
  rw [ENNReal.coe_toNNReal hB.ne]
  have hpoint (x : ℝ) : (∫⁻ u, PositiveEnergy.energy p a b u.val x
      ∂(ν : Measure (SmoothPeriodic L))) ≤ B := by
    unfold PositiveEnergy.energy
    rw [lintegral_tsum]
    · change _ ≤ ENNReal.ofReal CW * ∑' j : ℕ,
        ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a))
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun j => by
        simpa only [PositiveEnergy.weight, ENNReal.ofReal_mul (show 0 ≤ b ^ (2 * j) /
          ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a) by positivity)] using hbound j L hL ν hν x
    · intro j
      exact (measurable_const.mul (((LocalizedTightness.continuous_density_eval j).comp
        (continuous_subtype_val.prodMk continuous_const)).measurable.ennreal_ofReal)).aemeasurable
  have hc : Measurable (fun u : SmoothPeriodic L => (u.val : SmoothLocal)) := measurable_subtype_coe
  have h1 : Measurable (fun q : SmoothPeriodic L × ℝ => ((q.1.val : SmoothLocal), q.2)) :=
    (hc.comp measurable_fst).prodMk measurable_snd
  have hm0 := (LocalizedTightness.measurable_energy_eval p a b).comp h1
  have hm : Measurable (fun q : SmoothPeriodic L × ℝ =>
      PositiveEnergy.energy p a b q.1.val q.2) := hm0
  calc
    _ = ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), ∫⁻ u,
        PositiveEnergy.energy p a b u.val x ∂(ν : Measure (SmoothPeriodic L)) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), B := lintegral_mono hpoint
    _ = B := by simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
      add_sub_cancel_left, ENNReal.ofReal_one, mul_one]

end NlsGge.Thermodynamic.ST01Static

