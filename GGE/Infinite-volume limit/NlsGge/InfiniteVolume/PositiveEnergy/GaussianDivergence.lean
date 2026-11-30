import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPlanarLaplace
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianTraceSums
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianLaplaceDivergence
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianCovarianceDiagonalization
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianProperLaw
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianFiniteIdentification
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianHilbertProjection
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalTraceScalars
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalJet

import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalLocalized
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPhysicalCompletedJet
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianHilbertTraceBound

/-! The seven approved conclusions of MO-17: covariance determinant, Hilbert trace
bound, increasing Gaussian forms, and the actual same-law physical jet and spatial
L² images with their exact traces and almost-sure divergence. -/
open MeasureTheory ProbabilityTheory Filter
open NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal Topology ContDiff
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- The trace estimate for any centered proper complex Hilbert Gaussian. -/
theorem proper_complex_gaussian_trace_divergence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsGaussian μ]
    (hcenter : ∀ ℓ : H →L[ℂ] ℂ, (∫ x, ℓ x ∂μ) = 0)
    (hproper : ∀ ℓ k : H →L[ℂ] ℂ, (∫ x, ℓ x * k x ∂μ) = 0) :
    Integrable (fun x : H => ‖x‖ ^ 2) μ ∧
    ∀ t : ℝ, 0 < t →
      Integrable (fun x : H => Real.exp (-t * ‖x‖ ^ 2)) μ ∧
      (∫ x : H, Real.exp (-t * ‖x‖ ^ 2) ∂μ) ≤
        (1 + t * ∫ x : H, ‖x‖ ^ 2 ∂μ)⁻¹ := by
  refine ⟨IsGaussian.memLp_two_id.integrable_norm_pow (by norm_num), ?_⟩
  intro t ht
  exact ⟨integrable_exp_neg_norm_sq μ t ht.le,
    integral_proper_gaussian_hilbert_laplace_le_trace μ hcenter hproper t ht.le⟩

/-- The exact determinant formula for the actual covariance in any orthonormal basis. -/
theorem proper_complex_gaussian_laplace_det
    {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : OrthonormalBasis ι ℂ H) (μ : Measure H) [IsGaussian μ]
    (hcenter : ∀ ℓ : H →L[ℂ] ℂ, (∫ x, ℓ x ∂μ) = 0)
    (hproper : ∀ ℓ k : H →L[ℂ] ℂ, (∫ x, ℓ x * k x ∂μ) = 0)
    (t : ℝ) (ht : 0 < t) :
    let C : Matrix ι ι ℂ := fun i j => ∫ x, e.repr x i * star (e.repr x j) ∂μ
    Integrable (fun x : H => ‖x‖ ^ 2) μ ∧
    Integrable (fun x : H => Real.exp (-t * ‖x‖ ^ 2)) μ ∧
    ((∫ x : H, Real.exp (-t * ‖x‖ ^ 2) ∂μ) : ℂ) =
      (Matrix.det ((1 : Matrix ι ι ℂ) + (t : ℂ) • C))⁻¹ := by
  let : FiniteDimensional ℂ H := e.toBasis.finiteDimensional_of_finite
  let : SecondCountableTopology H := e.repr.toHomeomorph.secondCountableTopology
  refine ⟨IsGaussian.memLp_two_id.integrable_norm_pow (by norm_num),
    integrable_exp_neg_norm_sq μ t ht.le, ?_⟩
  exact integral_proper_gaussian_finite_laplace_det e μ hcenter hproper t ht.le

/-- The Gaussian forms live on one probability space; the Hilbert spaces may vary. -/
theorem proper_complex_gaussian_forms_ae_diverge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℕ → Type*) [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)] [∀ n, NormedSpace ℝ (H n)]
    [∀ n, IsScalarTower ℝ ℂ (H n)] [∀ n, CompleteSpace (H n)]
    [∀ n, SecondCountableTopology (H n)]
    [∀ n, MeasurableSpace (H n)] [∀ n, BorelSpace (H n)]
    (X : (n : ℕ) → Ω → H n) (hX : ∀ n, HasGaussianLaw (X n) P)
    (hcenter : ∀ n (ℓ : H n →L[ℂ] ℂ), (∫ w, ℓ (X n w) ∂P) = 0)
    (hproper : ∀ n (ℓ k : H n →L[ℂ] ℂ), (∫ w, ℓ (X n w) * k (X n w) ∂P) = 0)
    (hmono : ∀ᵐ w ∂P, Monotone (fun n => ‖X n w‖ ^ 2))
    (htrace : Tendsto (fun n => ∫ w, ‖X n w‖ ^ 2 ∂P) atTop atTop) :
    ∀ᵐ w ∂P, Tendsto (fun n => ‖X n w‖ ^ 2) atTop atTop := by
  have hm (n : ℕ) : AEMeasurable (fun w => ‖X n w‖ ^ 2) P :=
    (hX n).aemeasurable.norm.pow_const 2
  let Y (n : ℕ) : Ω → ℝ := (hm n).mk (fun w => ‖X n w‖ ^ 2)
  have hY (n : ℕ) : Measurable (Y n) := (hm n).measurable_mk
  have heq (n : ℕ) : Y n =ᵐ[P] (fun w => ‖X n w‖ ^ 2) := (hm n).ae_eq_mk.symm
  have hmonoY : ∀ᵐ w ∂P, Monotone (fun n => max (Y n w) 0) := by
    filter_upwards [hmono, ae_all_iff.mpr heq] with w hw he
    simpa only [he, max_eq_left (sq_nonneg _)] using hw
  have hbound (n : ℕ) :
      (∫ w, Real.exp (-max (Y n w) 0) ∂P) ≤
        (1 + ∫ w, ‖X n w‖ ^ 2 ∂P)⁻¹ := by
    have : IsGaussian (P.map (X n)) := (hX n).isGaussian_map
    have hc (ℓ : H n →L[ℂ] ℂ) : (∫ z, ℓ z ∂P.map (X n)) = 0 := by
      rw [integral_map (hX n).aemeasurable ℓ.continuous.aestronglyMeasurable]
      exact hcenter n ℓ
    have hp (ℓ k : H n →L[ℂ] ℂ) : (∫ z, ℓ z * k z ∂P.map (X n)) = 0 := by
      rw [integral_map (hX n).aemeasurable
        (by fun_prop : Continuous (fun z => ℓ z * k z)).aestronglyMeasurable]
      exact hproper n ℓ k
    have hb := (proper_complex_gaussian_trace_divergence (P.map (X n)) hc hp).2 1 zero_lt_one
    rw [integral_map (hX n).aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable,
      integral_map (hX n).aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable] at hb
    have he : (fun w => Real.exp (-max (Y n w) 0)) =ᵐ[P]
        (fun w => Real.exp (-(1 : ℝ) * ‖X n w‖ ^ 2)) := by
      filter_upwards [heq n] with w hw
      simp only [hw, max_eq_left (sq_nonneg _), neg_mul, one_mul]
    rw [integral_congr_ae he]
    simpa only [one_mul] using hb.2
  have hd := ae_tendsto_atTop_of_laplace_trace_bound P (fun n w => max (Y n w) 0)
    (fun n => (hY n).max measurable_const) (fun n w => le_max_right _ _) hmonoY
    (fun n => ∫ w, ‖X n w‖ ^ 2 ∂P) htrace hbound
  filter_upwards [hd, ae_all_iff.mpr heq] with w hw he
  simpa only [he, max_eq_left (sq_nonneg _)] using hw


/-- The actual finite completed derivative jet, with its Gaussian Hilbert law. -/
theorem physicalGaussian_completed_jet_gaussian
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (x : ℝ) (J : ℕ) :
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    let X : SmoothPeriodic L → EuclideanSpace ℂ (Fin (J + 1)) := fun u =>
      WithLp.toLp 2 (fun j : Fin (J + 1) =>
        (Real.sqrt (factorialWeight p b j) : ℂ) * iteratedDeriv j u.val.toFun x)
    Measurable X ∧ StronglyMeasurable X ∧ HasGaussianLaw X γ ∧
    (∀ ℓ : EuclideanSpace ℂ (Fin (J + 1)) →L[ℂ] ℂ, (∫ u, ℓ (X u) ∂γ) = 0) ∧
    (∀ ℓ k : EuclideanSpace ℂ (Fin (J + 1)) →L[ℂ] ℂ,
      (∫ u, ℓ (X u) * k (X u) ∂γ) = 0) ∧
    (∀ u : SmoothPeriodic L, ‖X u‖ ^ 2 =
      ∑ j ∈ Finset.range (J + 1), factorialWeight p b j * ‖iteratedDeriv j u.val.toFun x‖ ^ 2) ∧
    Summable (fun n : ℤ =>
      (∑ j ∈ Finset.range (J + 1), factorialWeight p b j * physicalFrequency L n ^ (2 * j)) /
        evenSeries sc (physicalFrequency L n)) ∧
    Integrable (fun u => ‖X u‖ ^ 2) γ ∧
    (∫ u, ‖X u‖ ^ 2 ∂γ) = L⁻¹ * ∑' n : ℤ,
      (∑ j ∈ Finset.range (J + 1), factorialWeight p b j * physicalFrequency L n ^ (2 * j)) /
        evenSeries sc (physicalFrequency L n) := by
  exact physicalGaussian_completed_jet_gaussian_proof p b hp hb sc hsc L hL x J


/-- The actual chosen physical law, at each fixed point and every fixed positive period. -/
theorem physicalGaussian_completed_jet_trace
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (x : ℝ) :
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    let Y := fun (J : ℕ) (u : SmoothPeriodic L) =>
      ∑ j ∈ Finset.range (J + 1), factorialWeight p b j * ‖iteratedDeriv j u.val.toFun x‖ ^ 2
    let T := fun J : ℕ => L⁻¹ * ∑' n : ℤ,
      (∑ j ∈ Finset.range (J + 1), factorialWeight p b j * physicalFrequency L n ^ (2 * j)) /
        evenSeries sc (physicalFrequency L n)
    (∀ J : ℕ, Summable (fun n : ℤ =>
      (∑ j ∈ Finset.range (J + 1), factorialWeight p b j * physicalFrequency L n ^ (2 * j)) /
        evenSeries sc (physicalFrequency L n))) ∧
    (∀ J : ℕ, Integrable (Y J) γ ∧ (∫ u, Y J u ∂γ) = T J) ∧
    Monotone T ∧ Tendsto T atTop atTop ∧
    (∀ᵐ u ∂γ, Tendsto (fun J => Y J u) atTop atTop) := by
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  let : IsProbabilityMeasure γ := (physicalGaussianLaw_characterization p b hp hb sc hsc L hL).1
  let Y (J : ℕ) (u : SmoothPeriodic L) :=
    ∑ j ∈ Finset.range (J + 1), factorialWeight p b j * ‖iteratedDeriv j u.val.toFun x‖ ^ 2
  let T (J : ℕ) := L⁻¹ * ∑' n : ℤ,
    (∑ j ∈ Finset.range (J + 1), factorialWeight p b j * physicalFrequency L n ^ (2 * j)) /
      evenSeries sc (physicalFrequency L n)
  let X (J : ℕ) (u : SmoothPeriodic L) : EuclideanSpace ℂ (Fin (J + 1)) :=
    WithLp.toLp 2 (fun j : Fin (J + 1) =>
      (Real.sqrt (factorialWeight p b j) : ℂ) * iteratedDeriv j u.val.toFun x)
  have hX (J : ℕ) := physicalGaussian_completed_jet_gaussian p b hp hb sc hsc L hL x J
  have hnorm (J : ℕ) (u : SmoothPeriodic L) : ‖X J u‖ ^ 2 = Y J u := (hX J).2.2.2.2.2.1 u
  have hi (J : ℕ) : Integrable (Y J) γ := by
    have hh := (hX J).2.2.2.2.2.2.2.1
    change Integrable (fun u => ‖X J u‖ ^ 2) γ at hh
    simpa only [hnorm] using hh
  have he (J : ℕ) : (∫ u, Y J u ∂γ) = T J := by
    have hh := (hX J).2.2.2.2.2.2.2.2
    change (∫ u, ‖X J u‖ ^ 2 ∂γ) = T J at hh
    simpa only [hnorm] using hh
  have hm (u : SmoothPeriodic L) : Monotone (fun J => Y J u) := by
    intro J K hJK
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hJK 1))
    intro j hj hnot
    exact mul_nonneg (factorialWeight_nonneg p b j) (sq_nonneg _)
  have hT : Tendsto T atTop atTop :=
    physical_completed_covariance_trace_tendsto p b hp hb sc hsc L hL
  refine ⟨fun J => (hX J).2.2.2.2.2.2.1, fun J => ⟨hi J, he J⟩, ?_, hT, ?_⟩
  · intro J K hJK
    change T J ≤ T K
    rw [← he J, ← he K]
    exact integral_mono (hi J) (hi K) (fun u => hm u hJK)
  · have hnormMono : ∀ᵐ u ∂γ, Monotone (fun J => ‖X J u‖ ^ 2) := by
      exact Eventually.of_forall fun u => by simpa only [hnorm] using hm u
    have ht : Tendsto (fun J => ∫ u, ‖X J u‖ ^ 2 ∂γ) atTop atTop := by
      simpa only [hnorm, he] using hT
    have hd := proper_complex_gaussian_forms_ae_diverge γ
      (fun J => EuclideanSpace ℂ (Fin (J + 1))) X
      (fun J => (hX J).2.2.1) (fun J => (hX J).2.2.2.1)
      (fun J => (hX J).2.2.2.2.1) hnormMono ht
    simpa only [hnorm] using hd


/-- The genuine spatial L² Hilbert vector, with its SAME physical Gaussian law,
a.e. representatives and the exact physical squared norm and covariance trace. -/
theorem physicalGaussian_absolute_localized_gaussian
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχper : Function.Periodic χ L)
    (hχne : χ ≠ 0) (J₀ J : ℕ) :
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    let spatialMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 L)
    let I := {j : ℕ // j ∈ Finset.Icc J₀ J}
    let H := PiLp 2 (fun _ : I => Lp ℂ 2 spatialMeasure)
    letI : MeasurableSpace H := borel H
    letI : BorelSpace H := ⟨rfl⟩
    (∀ (u : SmoothPeriodic L) (j : ℕ), IntervalIntegrable
      (fun x => χ x ^ 2 * ‖iteratedDeriv j u.val.toFun x‖ ^ 2) volume 0 L) ∧
    ∃ X : SmoothPeriodic L → H,
      Measurable X ∧ StronglyMeasurable X ∧ HasGaussianLaw X γ ∧
      (∀ (u : SmoothPeriodic L) (j : I),
        (fun x : ℝ => (X u j) x) =ᵐ[spatialMeasure]
          (fun x => (Real.sqrt |β j.val| : ℂ) * (χ x : ℂ) * iteratedDeriv j.val u.val.toFun x)) ∧
      (∀ ℓ : H →L[ℂ] ℂ, (∫ u, ℓ (X u) ∂γ) = 0) ∧
      (∀ ℓ k : H →L[ℂ] ℂ, (∫ u, ℓ (X u) * k (X u) ∂γ) = 0) ∧
      (∀ u : SmoothPeriodic L, ‖X u‖ ^ 2 =
        ∑ j ∈ Finset.Icc J₀ J, |β j| *
          ∫ x in (0 : ℝ)..L, χ x ^ 2 * ‖iteratedDeriv j u.val.toFun x‖ ^ 2) ∧
      Summable (fun n : ℤ =>
        (∑ j ∈ Finset.Icc J₀ J, |β j| * physicalFrequency L n ^ (2 * j)) /
          evenSeries sc (physicalFrequency L n)) ∧
      Integrable (fun u => ‖X u‖ ^ 2) γ ∧
      (∫ u, ‖X u‖ ^ 2 ∂γ) = ((∫ x in (0 : ℝ)..L, χ x ^ 2) / L) * ∑' n : ℤ,
        (∑ j ∈ Finset.Icc J₀ J, |β j| * physicalFrequency L n ^ (2 * j)) /
          evenSeries sc (physicalFrequency L n) := by
  exact physicalGaussian_absolute_localized_gaussian_proof p b hp hb sc hsc β hβ L hL
    χ hχ hχper hχne J₀ J


/-- Exact absolute-tail spatial traces for every nonzero real smooth circle cutoff. -/
theorem physicalGaussian_absolute_localized_trace
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχper : Function.Periodic χ L)
    (hχne : χ ≠ 0) (J₀ : ℕ) :
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    let c := ∫ x in (0 : ℝ)..L, χ x ^ 2
    let Y := fun (J : ℕ) (u : SmoothPeriodic L) =>
      ∑ j ∈ Finset.Icc J₀ J, |β j| *
        ∫ x in (0 : ℝ)..L, χ x ^ 2 * ‖iteratedDeriv j u.val.toFun x‖ ^ 2
    let T := fun J : ℕ => (c / L) * ∑' n : ℤ,
      (∑ j ∈ Finset.Icc J₀ J, |β j| * physicalFrequency L n ^ (2 * j)) /
        evenSeries sc (physicalFrequency L n)
    IntervalIntegrable (fun x => χ x ^ 2) volume 0 L ∧ 0 < c ∧
    (∀ J : ℕ, Summable (fun n : ℤ =>
      (∑ j ∈ Finset.Icc J₀ J, |β j| * physicalFrequency L n ^ (2 * j)) /
        evenSeries sc (physicalFrequency L n))) ∧
    (∀ J : ℕ, Integrable (Y J) γ ∧ (∫ u, Y J u ∂γ) = T J) ∧
    Monotone T ∧ Tendsto T atTop atTop ∧
    (∀ᵐ u ∂γ, Tendsto (fun J => Y J u) atTop atTop) := by
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  let : IsProbabilityMeasure γ := (physicalGaussianLaw_characterization p b hp hb sc hsc L hL).1
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  let H (J : ℕ) := PiLp 2 (fun _ : {j : ℕ // j ∈ Finset.Icc J₀ J} => Lp ℂ 2 μ)
  let : ∀ J, MeasurableSpace (H J) := fun J => borel (H J)
  let : ∀ J, BorelSpace (H J) := fun J => ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by norm_num⟩
  let : ∀ J, SecondCountableTopology (H J) := fun J => by dsimp only [H, μ]; infer_instance
  let Y (J : ℕ) (u : SmoothPeriodic L) :=
    ∑ j ∈ Finset.Icc J₀ J, |β j| *
      ∫ x in (0 : ℝ)..L, χ x ^ 2 * ‖iteratedDeriv j u.val.toFun x‖ ^ 2
  let c := ∫ x in (0 : ℝ)..L, χ x ^ 2
  let T (J : ℕ) := (c / L) * ∑' n : ℤ,
    (∑ j ∈ Finset.Icc J₀ J, |β j| * physicalFrequency L n ^ (2 * j)) /
      evenSeries sc (physicalFrequency L n)
  have hex (J : ℕ) := (physicalGaussian_absolute_localized_gaussian
    p b hp hb sc hsc β hβ L hL χ hχ hχper hχne J₀ J).2
  choose X hmeas hstrong hG hrep hc hpseudo hn hsum hint hexp using hex
  have hnorm (J : ℕ) (u : SmoothPeriodic L) : ‖X J u‖ ^ 2 = Y J u := hn J u
  have hi (J : ℕ) : Integrable (Y J) γ := by
    have hh := hint J
    change Integrable (fun u => ‖X J u‖ ^ 2) γ at hh
    simpa only [hnorm] using hh
  have he (J : ℕ) : (∫ u, Y J u ∂γ) = T J := by
    have hh := hexp J
    change (∫ u, ‖X J u‖ ^ 2 ∂γ) = T J at hh
    simpa only [hnorm] using hh
  have hpos := periodic_cutoff_square_integral_pos L hL χ hχ.continuous hχper hχne
  have hm (u : SmoothPeriodic L) : Monotone (fun J => Y J u) := by
    intro J K hJK
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hJK)
    intro j hj hnot
    apply mul_nonneg (abs_nonneg _)
    exact intervalIntegral.integral_nonneg hL.le (fun x hx => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hT : Tendsto T atTop atTop :=
    physical_absolute_tail_covariance_trace_tendsto p b hp hb sc hsc β hβ L hL J₀ c hpos.2
  refine ⟨hpos.1, hpos.2, hsum, fun J => ⟨hi J, he J⟩, ?_, hT, ?_⟩
  · intro J K hJK
    change T J ≤ T K
    rw [← he J, ← he K]
    exact integral_mono (hi J) (hi K) (fun u => hm u hJK)
  · have hnormMono : ∀ᵐ u ∂γ, Monotone (fun J => ‖X J u‖ ^ 2) :=
      Eventually.of_forall fun u => by simpa only [hnorm] using hm u
    have ht : Tendsto (fun J => ∫ u, ‖X J u‖ ^ 2 ∂γ) atTop atTop := by
      simpa only [hnorm, he] using hT
    have hd := proper_complex_gaussian_forms_ae_diverge γ H X hG hc hpseudo hnormMono ht
    simpa only [hnorm] using hd


end NlsGge.InfiniteVolume.PositiveEnergy
