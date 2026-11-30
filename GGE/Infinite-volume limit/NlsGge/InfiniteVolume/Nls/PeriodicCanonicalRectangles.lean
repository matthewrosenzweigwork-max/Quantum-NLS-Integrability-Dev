import NlsGge.InfiniteVolume.Nls.PeriodicCanonicalDensity
import NlsGge.InfiniteVolume.Nls.PeriodicDensityNumerics

/-! Canonical finite expected-density rectangle bounds, consuming the complete
approved MO-01 and FP-08 Props. No finite rectangle estimate is a root premise. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe
open NlsGge.Hierarchy.Positive
namespace NlsGge.InfiniteVolume.Nls
section ExactCanonicalRectangles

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

/-- One MO-01 constant controls every weighted density at every point and time.
The finite period mean is proved before its conversion to a real number. -/
theorem periodic_weighted_density_mean_le_of_MO01_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β) :
    ∃ CW : ℝ, 0 ≤ CW ∧
      ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (ν : ProbabilityMeasure (SmoothPeriodic L)),
        IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL)
          (ν : Measure (SmoothPeriodic L)) → ∀ t x : ℝ,
        let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
          hFlow L (lt_of_lt_of_le one_pos hL)).2.choose
        (∫⁻ u, ENNReal.ofReal
          ((b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a)) *
            density j (slice u t) x)
          ∂((ν : Measure (SmoothPeriodic L)).map T)) ≤
          ENNReal.ofReal CW * ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a)) := by
  obtain ⟨CW, hCW, hbound⟩ := hMO01.1 p b hp hb β hβ
  refine ⟨CW, hCW, fun j L hL ν hν t x => ?_⟩
  dsimp only
  let w := b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a)
  have hw : 0 ≤ w := div_nonneg (pow_nonneg hb.le _) (mul_nonneg
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
  let P : Measure SmoothNlsPath := (ν : Measure (SmoothPeriodic L)).map
    (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
      hFlow L (lt_of_lt_of_le one_pos hL)).2.choose
  let Q : ℝ≥0∞ := ∫⁻ u, ENNReal.ofReal (periodCharge j L u.val.toFun)
    ∂(ν : Measure (SmoothPeriodic L))
  have hcharge : Q < ⊤ ∧ factorialWeight p b j / L * Q.toReal ≤
      CW * ((j : ℝ) + 1) ^ (p / 2 - 1) := hbound j L hL ν hν
  have hmean : (∫⁻ u, ENNReal.ofReal (density j (slice u t) x) ∂P) =
      ENNReal.ofReal (Q.toReal / L) :=
    periodic_density_mean_eq_of_charge_finite hFP08 hFlow p b hp hb β hβ
      L (lt_of_lt_of_le one_pos hL) ν hν j hcharge.1 t x
  have hnum := weighted_charge_mean_damping_le p a b L CW j Q.toReal hcharge.2
  change (∫⁻ u, ENNReal.ofReal (w * density j (slice u t) x) ∂P) ≤ _
  calc
    _ = ENNReal.ofReal w * (∫⁻ u, ENNReal.ofReal (density j (slice u t) x) ∂P) := by
      simp_rw [ENNReal.ofReal_mul hw]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (w * (Q.toReal / L)) := by
      rw [hmean, ENNReal.ofReal_mul hw]
    _ ≤ ENNReal.ofReal (CW * ((j : ℝ) + 1) ^ (p / 2 - 1 - a)) :=
      ENNReal.ofReal_le_ofReal hnum
    _ = _ := ENNReal.ofReal_mul hCW

/-- Tonelli integrates the uniform pointwise density bounds over the original
finite rectangle. The cutoff is finite and includes grade zero. -/
theorem periodic_finite_rectangle_bound_of_MO01_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ) (L : ℝ) (hL : 1 ≤ L) (ν : ProbabilityMeasure (SmoothPeriodic L)),
        IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL)
          (ν : Measure (SmoothPeriodic L)) →
        ∀ τ₀ τ₁ x₀ x₁ : ℝ,
        let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
          hFlow L (lt_of_lt_of_le one_pos hL)).2.choose
        (∫⁻ u, ENNReal.ofReal (finiteChargeRectangle p a b M τ₀ τ₁ x₀ x₁ u)
          ∂((ν : Measure (SmoothPeriodic L)).map T)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (τ₁ - τ₀) * ENNReal.ofReal (x₁ - x₀) *
          ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a)) := by
  obtain ⟨CW, hCW, hbound⟩ :=
    periodic_weighted_density_mean_le_of_MO01_FP08 hFP08 hMO01 hFlow p a b hp hb β hβ
  refine ⟨CW + 1, by linarith only [hCW], fun M L hL ν hν τ₀ τ₁ x₀ x₁ => ?_⟩
  dsimp only
  let P : Measure SmoothNlsPath := (ν : Measure (SmoothPeriodic L)).map
    (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
      hFlow L (lt_of_lt_of_le one_pos hL)).2.choose
  have hi (t x : ℝ) : (∫⁻ u, ENNReal.ofReal (finiteChargeDensity p a b M u (t, x)) ∂P) ≤
      ENNReal.ofReal (CW + 1) *
        ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a)) := by
    simp_rw [finiteChargeDensity_ofReal]
    rw [lintegral_finsetSum']
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hj := hbound j L hL ν hν t x
      change (∫⁻ u, ENNReal.ofReal _ * ENNReal.ofReal _ ∂P) ≤ _
      simp_rw [← ENNReal.ofReal_mul (show 0 ≤ b ^ (2 * j) /
        ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a) by positivity)]
      exact hj.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))) _)
    · intro j _
      exact (measurable_const.mul (((continuous_density j).comp
        (continuous_id.prodMk (continuous_const (y := (t, x))))).measurable.ennreal_ofReal)).aemeasurable
  change (∫⁻ u, ENNReal.ofReal (finiteChargeRectangle p a b M τ₀ τ₁ x₀ x₁ u) ∂P) ≤ _
  have hc : Measurable (fun q : SmoothNlsPath × (ℝ × ℝ) =>
      ENNReal.ofReal (finiteChargeDensity p a b M q.1 q.2)) :=
    (continuous_finiteChargeDensity p a b M).measurable.ennreal_ofReal
  let : IsProbabilityMeasure P := periodic_trajectory_map_probability hFlow L
    (lt_of_lt_of_le one_pos hL) ν
  have hS : SFinite P := inferInstance
  calc
    _ = ∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc x₀ x₁,
        ENNReal.ofReal (finiteChargeDensity p a b M u (t, x))) ∂P := by
      apply lintegral_congr
      intro u
      exact finiteChargeRectangle_ofReal p a b M τ₀ τ₁ x₀ x₁ u
    _ ≤ ENNReal.ofReal (τ₁ - τ₀) * ENNReal.ofReal (x₁ - x₀) *
        (ENNReal.ofReal (CW + 1) * ∑ j ∈ Finset.range (M + 1),
          ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a))) :=
      expected_nonnegative_rectangle_le P (fun u z => ENNReal.ofReal
        (finiteChargeDensity p a b M u z)) hc _ hi τ₀ τ₁ x₀ x₁
    _ = _ := by ring

end ExactCanonicalRectangles
end NlsGge.InfiniteVolume.Nls
