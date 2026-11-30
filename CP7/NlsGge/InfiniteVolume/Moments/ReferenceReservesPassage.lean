import NlsGge.InfiniteVolume.Moments.ReferenceReservesSobolev

/-!
# Bounded Sobolev tests and moment passage

The truncation step in proof:FP-11 / proof:MO-04. The generic measure lemmas
have arbitrary measures and an explicit bounded-test convergence premise.
They do not provide or assume a canonical-law construction, FP-04 or FP-06.
The physical specialization constructs the actual bounded high-Sobolev tests
for the full positive charges, including index zero and repeated indices.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed.Periodic
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- A bounded continuous truncation of a nonnegative continuous function. -/
def boundedNonnegativeTruncation {Y : Type*} [TopologicalSpace Y]
    (f : Y → ℝ) (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y)
    (M : ℝ) (hM : 0 ≤ M) : BoundedContinuousFunction Y ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun y => min (f y) M, hf.min continuous_const⟩ M
    (by
      intro x y
      change dist (min (f x) M) (min (f y) M) ≤ M
      rw [Real.dist_eq, abs_le]
      constructor
      · linarith only [le_min (hf0 x) hM, min_le_right (f y) M]
      · linarith only [le_min (hf0 y) hM, min_le_right (f x) M])

@[simp] theorem boundedNonnegativeTruncation_apply {Y : Type*} [TopologicalSpace Y]
    (f : Y → ℝ) (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y)
    (M : ℝ) (hM : 0 ≤ M) (y : Y) :
    boundedNonnegativeTruncation f hf hf0 M hM y = min (f y) M := rfl

/-- An exact Sobolev bounded-test representation of every truncated finite
charge exponential. This is unconditional and independent of all measures. -/
theorem exists_bounded_charge_test (L : ℝ) (hL : 0 < L) (m r : ℕ)
    (J : Fin r → ℕ) (t : Fin r → ℝ) (hm : 1 ≤ m) (hJ : ∀ i, J i ≤ m)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
      ∀ u : SmoothPeriodic L, H (physicalSobolevEmbedding L hL m u) =
        min (Real.exp (∑ i, t i * periodCharge (J i) L u.val.toFun)) M := by
  let f := fun x : PeriodicSobolev L m =>
    Real.exp (∑ i, t i * physicalChargeSobolev L hL m (J i) hm (hJ i) x)
  refine ⟨boundedNonnegativeTruncation f
    (continuous_exp_physicalCharges L hL m r J t hm hJ)
    (fun _ => Real.exp_nonneg _) M hM, fun u => ?_⟩
  simp only [boundedNonnegativeTruncation_apply, f, physicalChargeSobolev_smooth]

/-- Generic transfer of bounded nonnegative truncation tests through any map.
There is only one measurable structure on X; no sigma-algebra is shadowed. -/
theorem tendsto_truncations_of_bounded_tests {X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace Y]
    (μn : ℕ → Measure X) (μ : Measure X) (e : X → Y)
    (hweak : ∀ H : BoundedContinuousFunction Y ℝ,
      Tendsto (fun n => ∫ x, H (e x) ∂μn n) atTop (𝓝 (∫ x, H (e x) ∂μ)))
    (f : Y → ℝ) (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y)
    (M : ℝ) (hM : 0 ≤ M) :
    Tendsto (fun n => ∫ x, min (f (e x)) M ∂μn n) atTop
      (𝓝 (∫ x, min (f (e x)) M ∂μ)) :=
  hweak (boundedNonnegativeTruncation f hf hf0 M hM)

/-- A uniform FIRST moment bound passes to the weak limit by nonnegative
truncation, without assuming second moments or integrability of the limit.
The square-bound lemma is applied to sqrt f; its square is f everywhere. -/
theorem integral_bound_of_bounded_tests {X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace Y]
    (μn : ℕ → Measure X) (μ : Measure X)
    [∀ n, IsFiniteMeasure (μn n)] [IsFiniteMeasure μ] (e : X → Y)
    (hweak : ∀ H : BoundedContinuousFunction Y ℝ,
      Tendsto (fun n => ∫ x, H (e x) ∂μn n) atTop (𝓝 (∫ x, H (e x) ∂μ)))
    (f : Y → ℝ) (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y)
    (hfe : Measurable (fun x => f (e x)))
    (hfn : ∀ n, Integrable (fun x => f (e x)) (μn n))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, f (e x) ∂μn n) ≤ C) :
    Integrable (fun x => f (e x)) μ ∧ (∫ x, f (e x) ∂μ) ≤ C := by
  have hsqrt : (fun x => Real.sqrt (f (e x)) ^ 2) = (fun x => f (e x)) :=
    funext (fun x => Real.sq_sqrt (hf0 (e x)))
  have hsqn : ∀ n, Integrable (fun x => Real.sqrt (f (e x)) ^ 2) (μn n) := by
    simpa only [hsqrt] using hfn
  have hsqbound : ∀ n, (∫ x, Real.sqrt (f (e x)) ^ 2 ∂μn n) ≤ C := by
    simpa only [hsqrt] using hbound
  have htrunc : ∀ M : ℝ, 0 < M →
      Tendsto (fun n => ∫ x, min (Real.sqrt (f (e x)) ^ 2) M ∂μn n) atTop
        (𝓝 (∫ x, min (Real.sqrt (f (e x)) ^ 2) M ∂μ)) := by
    intro M hM
    simpa only [Real.sq_sqrt (hf0 _)] using
      tendsto_truncations_of_bounded_tests μn μ e hweak f hf hf0 M hM.le
  simpa only [hsqrt] using square_bound_of_truncation_convergence μn μ
    (fun x => Real.sqrt (f (e x))) hfe.sqrt hsqn C hC hsqbound htrunc

/-- Weak convergence of bounded tests plus a uniform square moment gives
finiteness and convergence of the full expectations. The limit's square
moment is obtained by nonnegative truncation before any real conversion. -/
theorem tendsto_moments_of_bounded_tests {X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace Y]
    (μn : ℕ → Measure X) (μ : Measure X)
    [∀ n, IsFiniteMeasure (μn n)] [IsFiniteMeasure μ] (e : X → Y)
    (hweak : ∀ H : BoundedContinuousFunction Y ℝ,
      Tendsto (fun n => ∫ x, H (e x) ∂μn n) atTop (𝓝 (∫ x, H (e x) ∂μ)))
    (f : Y → ℝ) (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y)
    (hfe : Measurable (fun x => f (e x)))
    (hsqn : ∀ n, Integrable (fun x => f (e x) ^ 2) (μn n))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, f (e x) ^ 2 ∂μn n) ≤ C) :
    Integrable (fun x => f (e x) ^ 2) μ ∧
      (∫ x, f (e x) ^ 2 ∂μ) ≤ C ∧
      Integrable (fun x => f (e x)) μ ∧
      (∀ n, Integrable (fun x => f (e x)) (μn n)) ∧
      Tendsto (fun n => ∫ x, f (e x) ∂μn n) atTop
        (𝓝 (∫ x, f (e x) ∂μ)) := by
  have htrunc := fun M (hM : 0 < M) =>
    tendsto_truncations_of_bounded_tests μn μ e hweak f hf hf0 M hM.le
  have htruncsq := fun M (hM : 0 < M) =>
    tendsto_truncations_of_bounded_tests μn μ e hweak
      (fun y => f y ^ 2) (hf.pow 2) (fun y => sq_nonneg _) M hM.le
  obtain ⟨hsq, hsqbound⟩ := square_bound_of_truncation_convergence μn μ
    (fun x => f (e x)) hfe hsqn C hC hbound htruncsq
  exact ⟨hsq, hsqbound, integrable_of_integrable_square μ _ hfe hsq,
    fun n => integrable_of_integrable_square (μn n) _ hfe (hsqn n),
    tendsto_integral_of_square_bound μn μ _ hfe (fun x => hf0 (e x))
      hsqn hsq C hC hbound hsqbound htrunc⟩

/-- Exact physical charge tests pass under bounded high-Sobolev test
convergence, for ANY pair of approximation and limit measures. This is an
analytic implication, not a conditional canonical identification theorem. -/
theorem tendsto_charge_truncations (L : ℝ) (hL : 0 < L) (m r : ℕ)
    (J : Fin r → ℕ) (t : Fin r → ℝ) (hm : 1 ≤ m) (hJ : ∀ i, J i ≤ m)
    (μn : ℕ → Measure (SmoothPeriodic L)) (μ : Measure (SmoothPeriodic L))
    (hweak : ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
      Tendsto (fun n => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂μn n) atTop
        (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ)))
    (M : ℝ) (hM : 0 ≤ M) :
    Tendsto (fun n => ∫ u : SmoothPeriodic L,
      min (Real.exp (∑ i, t i * periodCharge (J i) L u.val.toFun)) M ∂μn n) atTop
      (𝓝 (∫ u : SmoothPeriodic L,
        min (Real.exp (∑ i, t i * periodCharge (J i) L u.val.toFun)) M ∂μ)) := by
  obtain ⟨H, hH⟩ := exists_bounded_charge_test L hL m r J t hm hJ M hM
  simpa only [hH] using hweak H

/-- With a uniform square moment, bounded high-Sobolev convergence implies
finiteness and expectation convergence of the actual physical exponential.
Both measures are arbitrary: no unproved FP statement is being supplied. -/
theorem tendsto_physical_charge_moments (L : ℝ) (hL : 0 < L) (m r : ℕ)
    (J : Fin r → ℕ) (t : Fin r → ℝ) (hm : 1 ≤ m) (hJ : ∀ i, J i ≤ m)
    (μn : ℕ → Measure (SmoothPeriodic L)) (μ : Measure (SmoothPeriodic L))
    [∀ n, IsFiniteMeasure (μn n)] [IsProbabilityMeasure μ]
    (hweak : ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
      Tendsto (fun n => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂μn n) atTop
        (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ)))
    (C : ℝ) (hC : 0 ≤ C)
    (hsqn : ∀ n, Integrable (fun u : SmoothPeriodic L =>
      (Real.exp (∑ i, t i * periodCharge (J i) L u.val.toFun)) ^ 2) (μn n))
    (hbound : ∀ n, (∫ u : SmoothPeriodic L,
      (Real.exp (∑ i, t i * periodCharge (J i) L u.val.toFun)) ^ 2 ∂μn n) ≤ C) :
    let w := fun u : SmoothPeriodic L =>
      Real.exp (∑ i, t i * periodCharge (J i) L u.val.toFun)
    Integrable (fun u => w u ^ 2) μ ∧ (∫ u, w u ^ 2 ∂μ) ≤ C ∧
      Integrable w μ ∧ (∀ n, Integrable w (μn n)) ∧
      (∫⁻ u, ENNReal.ofReal (w u) ∂μ) < ⊤ ∧ 0 < ∫ u, w u ∂μ ∧
      Tendsto (fun n => ∫ u, w u ∂μn n) atTop (𝓝 (∫ u, w u ∂μ)) := by
  intro w
  let g := fun x : PeriodicSobolev L m =>
    Real.exp (∑ i, t i * physicalChargeSobolev L hL m (J i) hm (hJ i) x)
  have hge : ∀ u, g (physicalSobolevEmbedding L hL m u) = w u := by
    intro u
    simp only [g, w, physicalChargeSobolev_smooth]
  have hw : Measurable w := Real.measurable_exp.comp
    (Finset.measurable_sum Finset.univ (fun i _ =>
      ((FiniteGap.measurable_periodCharge_smoothLocal L (J i)).comp
        measurable_subtype_coe).const_mul (t i)))
  have hgm : Measurable (fun u => g (physicalSobolevEmbedding L hL m u)) := by
    simpa only [hge] using hw
  have hgsq : ∀ n, Integrable
      (fun u => g (physicalSobolevEmbedding L hL m u) ^ 2) (μn n) := by
    simpa only [hge] using hsqn
  have hgbound : ∀ n, (∫ u, g (physicalSobolevEmbedding L hL m u) ^ 2 ∂μn n) ≤ C := by
    simpa only [hge] using hbound
  have ht := tendsto_moments_of_bounded_tests μn μ (physicalSobolevEmbedding L hL m)
    hweak g (continuous_exp_physicalCharges L hL m r J t hm hJ)
    (fun _ => Real.exp_nonneg _) hgm hgsq C hC hgbound
  simp only [hge] at ht
  refine ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ?_,
    integral_exp_pos ht.2.2.1, ht.2.2.2.2⟩
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun u => Real.exp_nonneg _))).mp
    ht.2.2.1.hasFiniteIntegral

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
