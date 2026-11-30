import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalFourierKernel
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalJet
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Order.ProjIcc

/-! Actual spatial L² representatives obtained by continuous extension from the
compact period interval. The extension is used only to present the Lp class;
the spatial measure is the prescribed restricted Lebesgue measure. -/
open MeasureTheory ProbabilityTheory
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume
open scoped ENNReal Topology
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

def compactIntervalToSpatialLp (L : ℝ) (hL : 0 < L) :
    C(Set.Icc (0 : ℝ) L, ℂ) →L[ℂ] Lp ℂ 2 (volume.restrict (Set.Ioc 0 L)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let r : C(ℝ, Set.Icc (0 : ℝ) L) := ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  exact (BoundedContinuousFunction.toLp 2 μ ℂ).comp
    ((BoundedContinuousFunction.compContinuousCLM ℂ ℂ r).comp
      (ContinuousMap.linearIsometryBoundedOfCompact _ ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap)

theorem compactIntervalToSpatialLp_rep (L : ℝ) (hL : 0 < L)
    (f : C(Set.Icc (0 : ℝ) L, ℂ)) :
    (fun x : ℝ => (compactIntervalToSpatialLp L hL f) x) =ᵐ[volume.restrict (Set.Ioc 0 L)]
      (fun x => f (Set.projIcc 0 L hL.le x)) := by
  exact BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (Set.Ioc 0 L)) ℂ _

def smoothPeriodicLocalizedCompact (L : ℝ) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (j : ℕ) (u : SmoothPeriodic L) : C(Set.Icc (0 : ℝ) L, ℂ) :=
  ⟨fun x => (χ x : ℂ) * iteratedDeriv j u.val.toFun x,
    (Complex.continuous_ofReal.comp (hχ.comp continuous_subtype_val)).mul
      ((smoothPeriodic_continuous_iterated_eval L j).comp
        (continuous_const.prodMk continuous_subtype_val))⟩

theorem smoothPeriodic_continuous_localized_compact
    (L : ℝ) (χ : ℝ → ℝ) (hχ : Continuous χ) (j : ℕ) :
    Continuous (smoothPeriodicLocalizedCompact L χ hχ j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : SmoothPeriodic L × Set.Icc (0 : ℝ) L =>
    (χ q.2 : ℂ) * iteratedDeriv j q.1.val.toFun q.2)
  exact (Complex.continuous_ofReal.comp (hχ.comp (continuous_subtype_val.comp continuous_snd))).mul
    ((smoothPeriodic_continuous_iterated_eval L j).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

def smoothPeriodicLocalizedLp (L : ℝ) (hL : 0 < L) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (j : ℕ) (u : SmoothPeriodic L) : Lp ℂ 2 (volume.restrict (Set.Ioc 0 L)) :=
  compactIntervalToSpatialLp L hL (smoothPeriodicLocalizedCompact L χ hχ j u)

theorem smoothPeriodicLocalizedLp_rep (L : ℝ) (hL : 0 < L)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (j : ℕ) (u : SmoothPeriodic L) :
    (fun x : ℝ => (smoothPeriodicLocalizedLp L hL χ hχ j u) x) =ᵐ[volume.restrict (Set.Ioc 0 L)]
      (fun x => (χ x : ℂ) * iteratedDeriv j u.val.toFun x) := by
  filter_upwards [compactIntervalToSpatialLp_rep L hL (smoothPeriodicLocalizedCompact L χ hχ j u),
    ae_restrict_mem measurableSet_Ioc] with x hx hmem
  change (compactIntervalToSpatialLp L hL (smoothPeriodicLocalizedCompact L χ hχ j u)) x = _
  rw [hx, Set.projIcc_of_mem hL.le ⟨hmem.1.le, hmem.2⟩]
  rfl

theorem smoothPeriodic_continuous_localized_Lp
    (L : ℝ) (hL : 0 < L) (χ : ℝ → ℝ) (hχ : Continuous χ) (j : ℕ) :
    Continuous (smoothPeriodicLocalizedLp L hL χ hχ j) :=
  (compactIntervalToSpatialLp L hL).continuous.comp
    (smoothPeriodic_continuous_localized_compact L χ hχ j)

set_option backward.isDefEq.respectTransparency false in
def weightedDerivativeCompact {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (s : ℝ) {L : ℝ} (hL : 0 < L) (j : ℕ) :
    WeightedCircle (convexSobolevWeight hp hsc s) L →L[ℂ] C(Set.Icc (0 : ℝ) L, ℂ) := by
  let F : WeightedCircle (convexSobolevWeight hp hsc s) L →ₗ[ℂ] C(Set.Icc (0 : ℝ) L, ℂ) :=
    { toFun c := ⟨fun x => physicalDerivativeFunctional hp hb hsc s hL j x c, by
        simp_rw [physicalDerivativeFunctional_reconstruction]
        exact (smoothPeriodic_continuous_iterated_eval L j).comp
          (continuous_const.prodMk continuous_subtype_val)⟩
      map_add' c d := by ext x; exact (physicalDerivativeFunctional hp hb hsc s hL j x).map_add c d
      map_smul' z c := by ext x; exact (physicalDerivativeFunctional hp hb hsc s hL j x).map_smul z c }
  let C := Classical.choose (physicalDerivativeFunctional_uniform_bound hp hb hsc s hL j)
  have hC := Classical.choose_spec (physicalDerivativeFunctional_uniform_bound hp hb hsc s hL j)
  exact F.mkContinuous C (fun c => (ContinuousMap.norm_le _ (mul_nonneg hC.1 (norm_nonneg _))).mpr
    (fun x => hC.2 x c))

theorem weightedDerivativeCompact_apply {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (s : ℝ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (c : WeightedCircle (convexSobolevWeight hp hsc s) L) (x : Set.Icc (0 : ℝ) L) :
    weightedDerivativeCompact hp hb hsc s hL j c x =
      iteratedDeriv j (smoothFromCoefficients hp hb hsc s hL c).val.toFun x :=
  physicalDerivativeFunctional_reconstruction hp hb hsc s hL j x c

theorem smoothPeriodic_localized_intervalIntegrable
    (L : ℝ) (χ : ℝ → ℝ) (hχ : Continuous χ) (u : SmoothPeriodic L) (j : ℕ) :
    IntervalIntegrable (fun x => χ x ^ 2 * ‖iteratedDeriv j u.val.toFun x‖ ^ 2) volume 0 L := by
  have hd : Continuous (iteratedDeriv j u.val.toFun) :=
    (smoothPeriodic_continuous_iterated_eval L j).comp (continuous_const.prodMk continuous_id)
  exact ((hχ.pow 2).mul (hd.norm.pow 2)).intervalIntegrable 0 L

theorem spatialLp_norm_sq_integral (L : ℝ) (f : Lp ℂ 2 (volume.restrict (Set.Ioc 0 L))) :
    ‖f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 ∂volume.restrict (Set.Ioc 0 L) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem smoothPeriodicLocalizedLp_norm_sq (L : ℝ) (hL : 0 < L)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (j : ℕ) (u : SmoothPeriodic L) :
    ‖smoothPeriodicLocalizedLp L hL χ hχ j u‖ ^ 2 =
      ∫ x in (0 : ℝ)..L, χ x ^ 2 * ‖iteratedDeriv j u.val.toFun x‖ ^ 2 := by
  have _hi := smoothPeriodic_localized_intervalIntegrable L χ hχ u j
  rw [spatialLp_norm_sq_integral, intervalIntegral.integral_of_le hL.le]
  apply integral_congr_ae
  filter_upwards [smoothPeriodicLocalizedLp_rep L hL χ hχ j u] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

end NlsGge.InfiniteVolume.PositiveEnergy
