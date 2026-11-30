import NlsGge.Signed.FixedChargeRoot.Props
import NlsGge.Signed.FixedChargeRoot.Transfer
import NlsGge.Signed.FixedChargeReservesConsequences
import NlsGge.Signed.FixedChargeReservesPartial
import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.FiniteGapChart
import NlsGge.Signed.FourierChartIdentification
import NlsGge.Signed.GaussianSupport

/-! sonnet-a FP-11 root, part C: identification of the common smooth-carrier limit from the complete approved FP-04 and
FP-06 propositions (explicit hypotheses).  Uses parts Props and B (transfer lemmas). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace NlsGge.Signed.Periodic.FixedChargeRoot
open NlsGge.Signed NlsGge.Signed.Periodic

/-- The density measure of an integrable positive weight, transported by a measurable map, is a probability. -/
theorem isProbabilityMeasure_map_density {X : Type*} [MeasurableSpace X] (Γ : Measure X) (g : X → ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g Γ) (hZ : 0 < ∫ x, g x ∂Γ) (Ψ : X → X) (hΨ : Measurable Ψ) :
    IsProbabilityMeasure (Measure.map Ψ ((ENNReal.ofReal (∫ x, g x ∂Γ))⁻¹ •
      Γ.withDensity fun x => ENNReal.ofReal (g x))) := by
  have h1 : IsProbabilityMeasure ((ENNReal.ofReal (∫ x, g x ∂Γ))⁻¹ •
      Γ.withDensity fun x => ENNReal.ofReal (g x)) := by
    constructor
    rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg0)]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top
  exact (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 h1

theorem measurable_of_continuous_borel {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] (ι : X → Y) (h : Continuous ι) : @Measurable X Y _ (borel Y) ι := by
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  exact h.measurable

section Common
open CP7FP06Probe

/-- Common limit data: from the complete approved FP-04 and FP-06 propositions, ONE smooth-carrier probability
`μ` and a positive `Z` such that (i) the actual finite-Fourier relative normalizers tend to `Z` and the actual Fourier
laws converge weakly to `μ` in every fixed Sobolev space of order `≥ 1`, and (ii) every increasing finite-gap
exhaustion converges weakly to `μ` there as well. -/
theorem common_limit_data (hFP04 : FP04Statement) (hFP06 : FP06Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    ∃ (Z : ℝ) (μ : Measure (SmoothPeriodic L)), 0 < Z ∧ IsProbabilityMeasure μ ∧
      (∀ (hE : ∀ N, CP7FP11Probe.FourierEnergySummable σ L hL N)
         (hpos : ∀ N, 0 < CP7FP11Probe.fourierPartition σ L hL N (hE N))
         (hfin : ∀ N, CP7FP11Probe.fourierPartition σ L hL N (hE N) < ⊤),
        Tendsto (fun N => (CP7FP11Probe.fourierPartition σ L hL N (hE N)).toReal /
            ∏ n ∈ CP7FP11Probe.modes N, Real.pi / evenSeries σ (physicalFrequency L n)) atTop (𝓝 Z) ∧
        ∀ m : ℕ, 1 ≤ m → WeakSob L hL m atTop
          (fun N => CP7FP11Probe.fourierLaw σ L hL N (hE N) (hpos N) (hfin N)) μ) ∧
      (∀ (Λs : ℕ → Finset ℤ), Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
        ∀ (hE : ∀ j, FiniteGap.FiniteGapEnergySummable σ L hL (Λs j))
          (hpos : ∀ j, 0 < FiniteGap.finiteGapPartition σ L hL (Λs j) (hE j))
          (hfin : ∀ j, FiniteGap.finiteGapPartition σ L hL (Λs j) (hE j) < ⊤),
        ∀ m : ℕ, 1 ≤ m → WeakSob L hL m atTop
          (fun j => FiniteGap.finiteGapLaw σ L hL (Λs j) (hE j) (hpos j) (hfin j)) μ) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between (show (1 / 2 : ℝ) < 1 - 1 / p by
    have : 1 / p < 1 / 2 := (div_lt_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    linarith)
  have hFact : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) := ⟨IsConvexReference.evenSeries_pos hp0 hσ⟩
  obtain ⟨Γ, ℓ, Ψ, hΓp, hΓm, hℓ, hΨm, hΨc, hR4, hi4, hZ4, he4, hN4, hg4, hlim4, c4, hc4, hfl4⟩ :=
    hFP04 p b hp hb σ hσ L hL s hs1 hs2
  obtain ⟨Γ', ℓ', Ψ', hΓp', hΓm', hℓ', hΨm', hΨc', hR6, hi6, hZ6, hsum6, hg6, he6, hlim6,
      f, hfm, hfpos, hfint, hfNint, hfL1, hμf, hac1, hac2⟩ := hFP06 p b hp hb σ hσ L hL s hs1 hs2
  have hemb := NlsGge.Probability.measurableEmbedding_cmPhysicalCoefficients (evenSeries σ) L s
  have hΓeq : Γ' = Γ := hemb.map_injective (hΓm'.trans hΓm.symm)
  subst hΓeq
  have hℓeq : ℓ' = ℓ := ContinuousLinearMap.ext fun x => lp.ext (funext fun n => (hℓ' x n).trans (hℓ x n).symm)
  subst hℓeq
  have hΨeq : Ψ' = Ψ := funext fun z => hemb.injective (funext fun n => by rw [hΨc' z n, hΨc z n])
  subst hΨeq
  -- the smooth Gaussian and the measurable transfer map to the weighted carrier
  obtain ⟨K, hK, hKmap, hKcoef⟩ :=
    physicalGaussianLaw_weighted_transport p b hp hb σ hσ L hL s hs1 Γ' hΓm
  have hprobH := isProbabilityMeasure_map_density Γ' _ (fun x => Real.exp_nonneg _) hi4 hZ4.2.1 Ψ' hΨm
  obtain ⟨μ, hμp, hμK, hμac⟩ := exists_pullback_density (physicalGaussianLaw p b hp hb σ hσ L hL) K hK Γ' hKmap
    (fun x => ENNReal.ofReal (f x)) (ENNReal.measurable_ofReal.comp hfm) _ _ hμf hprobH
  have hmeasι : ∀ (m : ℕ) (ιm : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L m),
      @Measurable _ (PeriodicSobolev L m) _ (borel _) ιm := fun m ιm =>
    measurable_of_continuous_borel ιm ιm.continuous
  have hae : ∀ (m : ℕ) (ιm : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L m)
      (hιcoef : ∀ x n, (show NlsGge.Pilot.WeightedHilbert (physicalSobolevWeight L m) from ιm x) n =
        NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s x n),
      ∀ᵐ u ∂(physicalGaussianLaw p b hp hb σ hσ L hL), ιm (K u) = physicalSobolevEmbedding L hL m u := by
    intro m ιm hιcoef
    refine hKcoef.mono fun u hu => ?_
    apply Subtype.ext
    funext n
    exact (hιcoef (K u) n).trans (congrFun hu n)
  refine ⟨_, μ, hZ6.2.1, hμp, ?_, ?_⟩
  · intro hE hpos hfin
    choose e he using he6
    obtain ⟨hrel, -, hsob⟩ := hlim6 hE hpos hfin e he
    refine ⟨hrel, fun m hm G => ?_⟩
    obtain ⟨ιm, hιcoef, hιw⟩ := hsob m hm
    have hem : ∀ N, Measurable (e N) := fun N =>
      measurable_of_coeff_eq (e N) _ (measurable_extZeroFun _) (he N)
    have hcomm : ∀ N z, physicalSobolevEmbedding L hL m (CP7FP11Probe.fourierChart L hL N z) =
        ιm (e N z) := by
      intro N z
      apply Subtype.ext
      funext n
      exact (FourierChart.fourierChart_coeff L hL N z n).trans
        ((he N z n).symm.trans (hιcoef (e N z) n).symm)
    have h1 : ∀ N, (∫ u, G (physicalSobolevEmbedding L hL m u)
          ∂(CP7FP11Probe.fourierLaw σ L hL N (hE N) (hpos N) (hfin N))) =
        ∫ x, G (ιm x) ∂(Measure.map (e N)
          (fourierCoordinateMeasure σ L N (hE N) (hpos N) (hfin N))) := fun N =>
      integral_map_transfer L hL m _ (CP7FP11Probe.fourierChart L hL N)
        (FourierChart.measurable_fourierChart L hL N) (e N) (hem N) ιm (hmeasι m ιm) (hcomm N) G
    have h2 := integral_smooth_eq_weighted L hL m (physicalGaussianLaw p b hp hb σ hσ L hL) μ hμac K hK _ hμK
      ιm (hmeasι m ιm) (hae m ιm hιcoef) G
    rw [h2]
    exact (hιw G).congr fun N => (h1 N).symm
  · intro Λs hmono hexh hE hpos hfin
    choose e he using fun j => (he4 (Λs j)).1
    obtain ⟨-, -, hsob⟩ := hlim4 Λs hmono hexh hE hpos hfin e he
    intro m hm G
    obtain ⟨ιm, hιcoef, hιw⟩ := hsob m hm
    have hem : ∀ j, Measurable (fun z => Ψ' (e j z)) := fun j =>
      hΨm.comp (measurable_of_coeff_eq (e j) _ (measurable_extZeroFun _) (he j))
    have hcomm : ∀ j z, physicalSobolevEmbedding L hL m (FiniteGap.finiteGapChart L hL (Λs j) z) =
        ιm (Ψ' (e j z)) := by
      intro j z
      apply Subtype.ext
      funext n
      exact ((((he4 (Λs j)).2 (e j) (he j)) z n).symm).trans (hιcoef (Ψ' (e j z)) n).symm
    have h1 : ∀ j, (∫ u, G (physicalSobolevEmbedding L hL m u)
          ∂(FiniteGap.finiteGapLaw σ L hL (Λs j) (hE j) (hpos j) (hfin j))) =
        ∫ x, G (ιm x) ∂(Measure.map (fun z => Ψ' (e j z))
          (FiniteGap.finiteGapCoordinateMeasure σ L hL (Λs j) (hE j) (hpos j) (hfin j))) := fun j =>
      integral_map_transfer L hL m _ (FiniteGap.finiteGapChart L hL (Λs j))
        (FiniteGap.measurable_finiteGapChart L hL (Λs j)) (fun z => Ψ' (e j z)) (hem j) ιm (hmeasι m ιm)
        (hcomm j) G
    have h2 := integral_smooth_eq_weighted L hL m (physicalGaussianLaw p b hp hb σ hσ L hL) μ hμac K hK _ hμK
      ιm (hmeasι m ιm) (hae m ιm hιcoef) G
    rw [h2]
    exact (hιw G).congr fun j => (h1 j).symm

end Common

end NlsGge.Signed.Periodic.FixedChargeRoot

