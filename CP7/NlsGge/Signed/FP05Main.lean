import NlsGge.Signed.IdentificationFP05Statement
import NlsGge.Signed.IdentificationFP05Clauses
import NlsGge.Signed.FixedChargeRoot
import NlsGge.Signed.FiniteTiltsFP05Partial
import NlsGge.Signed.ScalarLikelihoodL1Uniqueness
import NlsGge.Measure.ActualCountableGaussianFiniteRestriction

/-! FP-05 (fp05-20261121): `FP05_of_FP04_FP06_FP11 : FP04Statement -> FP06Statement -> FP11Statement -> FP05Statement`.

Parts: 1 generic measure theory; 2 bridge + `common_data` + `lemma_A` (likelihood transport) + `lemma_N` (finite-gap normalizers);
3 `lemma_B` (S+P likelihood, Scheffe); 4 helpers + `lemma_W` (weighted laws); 5 root; explicit export + type-equality witness. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Signed NlsGge.Hierarchy.Positive
open scoped ENNReal BoundedContinuousFunction

namespace NlsGge.Signed.Periodic.FP05Root

theorem tilted_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (f : X → Y)
    (hf : Measurable f) (g : Y → ℝ) (hg : Measurable g) :
    (μ.map f).tilted g = (μ.tilted (g ∘ f)).map f := by
  unfold Measure.tilted
  have hint : ∫ y, Real.exp (g y) ∂(μ.map f) = ∫ x, Real.exp (g (f x)) ∂μ :=
    integral_map hf.aemeasurable (Real.measurable_exp.comp hg).aestronglyMeasurable
  rw [hint]
  exact FiniteTilts.withDensity_map μ f hf _
    (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp hg).div_const _))

theorem abs_sub_eq_add_sub_two_min (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

theorem scheffe_ae {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {h : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hi : ∀ n, Integrable (h n) m) (hgi : Integrable g m) (h0 : ∀ n, 0 ≤ᵐ[m] h n) (g0 : 0 ≤ᵐ[m] g)
    (hae : ∀ᵐ x ∂m, Tendsto (fun n => h n x) atTop (𝓝 (g x)))
    (hint : Tendsto (fun n => ∫ x, h n x ∂m) atTop (𝓝 (∫ x, g x ∂m))) :
    Tendsto (fun n => ∫ x, |h n x - g x| ∂m) atTop (𝓝 0) := by
  have hminm : ∀ n, AEStronglyMeasurable (fun x => min (h n x) (g x)) m := fun n =>
    ((hi n).1.aemeasurable.min hgi.1.aemeasurable).aestronglyMeasurable
  have hbd : ∀ n, ∀ᵐ x ∂m, ‖min (h n x) (g x)‖ ≤ g x := fun n => by
    filter_upwards [h0 n, g0] with x hx hg
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hg)]
    exact min_le_right _ _
  have hmini : ∀ n, Integrable (fun x => min (h n x) (g x)) m := fun n =>
    hgi.mono' (hminm n) (hbd n)
  have hmin : Tendsto (fun n => ∫ x, min (h n x) (g x) ∂m) atTop (𝓝 (∫ x, g x ∂m)) := by
    refine tendsto_integral_of_dominated_convergence g hminm hgi hbd ?_
    filter_upwards [hae] with x hx
    have := hx.min (tendsto_const_nhds (x := g x))
    simpa using this
  have heq : ∀ n, ∫ x, |h n x - g x| ∂m = ∫ x, h n x ∂m + ∫ x, g x ∂m - 2 * ∫ x, min (h n x) (g x) ∂m := by
    intro n
    simp_rw [abs_sub_eq_add_sub_two_min]
    have h1 := integral_sub (μ := m) (f := fun x => h n x + g x) (g := fun x => 2 * min (h n x) (g x))
      ((hi n).add hgi) ((hmini n).const_mul 2)
    have h2 := integral_add (hi n) hgi
    have h3 := integral_const_mul (μ := m) (2 : ℝ) (fun x => min (h n x) (g x))
    rw [h1, h2, h3]
  simp_rw [heq]
  have := (hint.add (tendsto_const_nhds (x := ∫ x, g x ∂m))).sub (hmin.const_mul 2)
  convert this using 2
  ring

/-- Product L1 convergence. -/
theorem tendsto_L1_mul {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {f : ℕ → Ω → ℝ} {f₀ : Ω → ℝ}
    {w : ℕ → Ω → ℝ} {w₀ : Ω → ℝ}
    (hfi : ∀ n, Integrable (f n) m) (hf₀ : Integrable f₀ m)
    (hL1 : Tendsto (fun n => ∫ x, |f n x - f₀ x| ∂m) atTop (𝓝 0))
    (hw : ∀ᵐ x ∂m, Tendsto (fun n => w n x) atTop (𝓝 (w₀ x)))
    (hf0 : ∀ n, 0 ≤ᵐ[m] f n) (hf₀0 : 0 ≤ᵐ[m] f₀) (hw0 : ∀ n x, 0 ≤ w n x) (hw₀0 : ∀ x, 0 ≤ w₀ x)
    (hhi : ∀ n, Integrable (fun x => w n x * f n x) m) (hhi₀ : Integrable (fun x => w₀ x * f₀ x) m)
    (hint : Tendsto (fun n => ∫ x, w n x * f n x ∂m) atTop (𝓝 (∫ x, w₀ x * f₀ x ∂m))) :
    Tendsto (fun n => ∫ x, |w n x * f n x - w₀ x * f₀ x| ∂m) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hL1' : Tendsto (fun k => ∫ x, |f (ns k) x - f₀ x| ∂m) atTop (𝓝 0) := hL1.comp hns
  have hmeas := ScalarLikelihood.tendstoInMeasure_of_integral_abs_sub_tendsto (fun k => hfi (ns k)) hf₀ hL1'
  obtain ⟨ms, hms, hae⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hns2 : Tendsto (fun k => ns (ms k)) atTop atTop := hns.comp hms.tendsto_atTop
  have := scheffe_ae (m := m) (h := fun k x => w (ns (ms k)) x * f (ns (ms k)) x)
    (g := fun x => w₀ x * f₀ x) (fun k => hhi _) hhi₀
    (fun k => by filter_upwards [hf0 (ns (ms k))] with x hx using mul_nonneg (hw0 _ _) hx)
    (by filter_upwards [hf₀0] with x hx using mul_nonneg (hw₀0 _) hx)
    (by
      filter_upwards [hw, hae] with x hx1 hx2
      exact (hx1.comp hns2).mul hx2)
    (hint.comp hns2)
  exact this

end NlsGge.Signed.Periodic.FP05Root



namespace NlsGge.Signed.Periodic.FP05From06
open NlsGge.Signed.Periodic

theorem chart_toFun_gen (L : ℝ) (hL : 0 < L) (N : ℕ) (z : CP7FP05Probe.Coordinates N) :
    (CP7FP05Probe.fourierChart L hL N z).val.toFun =
      fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) z) := rfl

theorem chart_toFun_coord (L : ℝ) (hL : 0 < L) (N : ℕ) (x : ℤ → ℂ) :
    (CP7FP05Probe.fourierChart L hL N (fun n => x n)).val.toFun = fourierPartial L N x := by
  rw [chart_toFun_gen, fourierPartial_eq_sum_fourierTerm, fourierPartial_eq_sum_fourierTerm]
  funext y
  refine Finset.sum_congr rfl fun n hn => ?_
  have : FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) (fun n : CP7FP05Probe.modes N => x n) n = x n := by
    simp [FiniteGap.extZeroFun, hn]
  rw [this]

theorem energySummable_iff (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    CP7FP05Probe.FourierEnergySummable β L hL N ↔ FixedChargeRoot.CP7FP06Probe.FourierEnergySummable β L N := by
  unfold CP7FP05Probe.FourierEnergySummable FixedChargeRoot.CP7FP06Probe.FourierEnergySummable
  simp only [chart_toFun_gen]
  exact Iff.rfl

theorem energy_eq (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) (hE : CP7FP05Probe.FourierEnergySummable β L hL N)
    (z : CP7FP05Probe.Coordinates N) :
    CP7FP05Probe.fourierEnergy β L hL N hE z = NlsGge.Signed.chargeEnergy β (fun j =>
      periodCharge j L (fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) z))) := by
  unfold CP7FP05Probe.fourierEnergy NlsGge.Signed.chargeEnergy
  simp only [chart_toFun_gen]

theorem partition_eq (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) (hE : CP7FP05Probe.FourierEnergySummable β L hL N) :
    CP7FP05Probe.fourierPartition β L hL N hE =
      FixedChargeRoot.CP7FP06Probe.fourierPartition β L N ((energySummable_iff β L hL N).mp hE) := by
  unfold CP7FP05Probe.fourierPartition FixedChargeRoot.CP7FP06Probe.fourierPartition
  exact lintegral_congr fun z => by rw [energy_eq β L hL N hE z]

theorem likelihood_eq (σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) (hE : CP7FP05Probe.FourierEnergySummable σ L hL N)
    (x : ℤ → ℂ) :
    CP7FP05Probe.likelihood σ σ L hL N hE x = FixedChargeRoot.CP7FP06Probe.fourierLikelihood σ L N x := by
  unfold CP7FP05Probe.likelihood FixedChargeRoot.CP7FP06Probe.fourierLikelihood
  have h : CP7FP05Probe.fourierEnergy σ L hL N hE (fun n => x n) =
      NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L (fourierPartial L N x)) := by
    unfold CP7FP05Probe.fourierEnergy NlsGge.Signed.chargeEnergy
    simp only [chart_toFun_coord]
  rw [h]
  rfl

theorem relNorm_eq (σ : ℕ → ℝ) (hS : ∀ r : ℝ, 0 < evenSeries σ r) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : CP7FP05Probe.FourierEnergySummable σ L hL N) :
    (CP7FP05Probe.fourierPartition σ L hL N hE).toReal /
        CP7FP05Probe.freePartition (evenSeries σ) hS L hL (CP7FP05Probe.modes N) =
      FixedChargeRoot.CP7FP06Probe.fourierRelNorm σ L N ((energySummable_iff σ L hL N).mp hE) := by
  rw [partition_eq]
  rfl


end NlsGge.Signed.Periodic.FP05From06

namespace NlsGge.Signed.Periodic.FP05Root
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FixedChargeRoot NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe
  NlsGge.Signed.Periodic.FiniteGap

set_option quotPrecheck false in
set_option hygiene false in
local notation "HS" => GaussianHilbert (evenSeries σ) L s
set_option quotPrecheck false in
set_option hygiene false in
local notation "κ" => NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s

/-- The conjunction of FP-04/FP-06 data used throughout (see `common_data`). -/
abbrev CommonDataProp (σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (s : ℝ) [hF : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]
    (Γ μ : Measure HS) (Z : ℝ) (f : HS → ℝ) (Ψ : HS → HS) : Prop :=
      IsProbabilityMeasure Γ ∧ Γ.map κ = fourierCoordinateLaw (evenSeries σ) L ∧ IsProbabilityMeasure μ ∧ 0 < Z ∧
      Measurable f ∧ (∀ᵐ x ∂Γ, 0 < f x) ∧ Integrable f Γ ∧
      (∀ N : ℕ, Integrable (fun x => fourierLikelihood σ L N (κ x)) Γ) ∧
      Tendsto (fun N : ℕ => ∫⁻ x, ENNReal.ofReal |fourierLikelihood σ L N (κ x) - f x| ∂Γ) atTop (𝓝 0) ∧
      μ = (ENNReal.ofReal Z)⁻¹ • Γ.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      (∀ N : ℕ, ∃ e : ((NlsGge.Pilot.symmetricModes N) → ℂ) → HS,
        ∀ z n, κ (e z) n = extZeroFun (NlsGge.Pilot.symmetricModes N) z n) ∧
      (∀ (hE : ∀ N, FourierEnergySummable σ L N)
          (hpos : ∀ N, 0 < fourierPartition σ L N (hE N))
          (hfin : ∀ N, fourierPartition σ L N (hE N) < ⊤)
          (e : ∀ N, ((NlsGge.Pilot.symmetricModes N) → ℂ) → HS),
          (∀ N z n, κ (e N z) n = extZeroFun (NlsGge.Pilot.symmetricModes N) z n) →
        Tendsto (fun N => fourierRelNorm σ L N (hE N)) atTop (𝓝 Z) ∧
        (∀ G : BoundedContinuousFunction HS ℝ,
          Tendsto (fun N => ∫ x, G x ∂(Measure.map (e N)
              (fourierCoordinateMeasure σ L N (hE N) (hpos N) (hfin N))))
            atTop (𝓝 (∫ x, G x ∂μ))) ∧
        (∀ m : ℕ, 1 ≤ m → ∃ ιm : HS →L[ℝ] PeriodicSobolev L m,
          (∀ x n, (show NlsGge.Pilot.WeightedHilbert (physicalSobolevWeight L m) from ιm x) n = κ x n) ∧
          ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
            Tendsto (fun N => ∫ x, G (ιm x) ∂(Measure.map (e N)
                (fourierCoordinateMeasure σ L N (hE N) (hpos N) (hfin N))))
              atTop (𝓝 (∫ x, G (ιm x) ∂μ)))) ∧
      Measurable Ψ ∧
      (∀ Λ : Finset ℤ, (∃ e : (Λ → ℂ) → HS, ∀ z n, κ (e z) n = extZeroFun Λ z n) ∧
        ∀ e : (Λ → ℂ) → HS, (∀ z n, κ (e z) n = extZeroFun Λ z n) →
          ∀ z n, κ (Ψ (e z)) n = smoothFourierCoefficients L (finiteGapChart L hL Λ z) n) ∧
      (∀ Λ : ℕ → Finset ℤ, Monotone Λ → (∀ n : ℤ, ∃ k, n ∈ Λ k) →
        ∀ (hE : ∀ k, FiniteGapEnergySummable σ L hL (Λ k))
          (hpos : ∀ k, 0 < finiteGapPartition σ L hL (Λ k) (hE k))
          (hfin : ∀ k, finiteGapPartition σ L hL (Λ k) (hE k) < ⊤)
          (e : ∀ k, (Λ k → ℂ) → HS),
          (∀ k z n, κ (e k z) n = extZeroFun (Λ k) z n) →
        Tendsto (fun k => finiteGapRelNorm σ L hL (Λ k) (hE k)) atTop (𝓝 Z) ∧
        (∀ G : BoundedContinuousFunction HS ℝ,
          Tendsto (fun k => ∫ x, G x ∂(Measure.map (fun z => Ψ (e k z))
              (finiteGapCoordinateMeasure σ L hL (Λ k) (hE k) (hpos k) (hfin k))))
            atTop (𝓝 (∫ x, G x ∂μ))))

/-- Unified FP-04/FP-06 data at one weighted order `s`: the (common) reference law `Γ`, the limit law `μ` on the weighted space,
the normalizer limit `Z`, the lifted likelihood `f`, the finite-gap map `Ψ`, and the normalizer / weak-limit clauses. -/
theorem common_data (hFP04 : FP04Statement) (hFP06 : FP06Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s)
    (hs2 : s < 1 - 1 / p) [hF : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] :
    ∃ (Γ μ : Measure HS) (Z : ℝ) (f : HS → ℝ) (Ψ : HS → HS), CommonDataProp σ L hL s Γ μ Z f Ψ := by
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
  have hprobH := isProbabilityMeasure_map_density Γ' _ (fun x => Real.exp_nonneg _) hi4 hZ4.2.1 Ψ' hΨm
  refine ⟨Γ', _, _, f, Ψ', hΓp', hΓm', hprobH, hZ6.2.1, hfm, hfpos, hfint, hfNint, hfL1, hμf, he6, hlim6, hΨm,
    he4, ?_⟩
  intro Λ hmono hexh hE hpos hfin e he
  obtain ⟨h1, h2, -⟩ := hlim4 Λ hmono hexh hE hpos hfin e he
  exact ⟨h1, h2⟩

end NlsGge.Signed.Periodic.FP05Root

namespace NlsGge.Signed.Periodic.FP05Root
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FixedChargeRoot NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe
  NlsGge.Signed.Periodic.FiniteGap

set_option quotPrecheck false in
set_option hygiene false in
local notation "HS" => GaussianHilbert (evenSeries σ) L s
set_option quotPrecheck false in
set_option hygiene false in
local notation "κ" => NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s

theorem fourierLaw_eq (σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) (hE : CP7FP05Probe.FourierEnergySummable σ L hL N)
    (hpos : 0 < CP7FP05Probe.fourierPartition σ L hL N hE) (hfin : CP7FP05Probe.fourierPartition σ L hL N hE < ⊤) :
    CP7FP05Probe.fourierLaw σ L hL N hE hpos hfin =
      Measure.map (CP7FP05Probe.fourierChart L hL N)
        (fourierCoordinateMeasure σ L N ((FP05From06.energySummable_iff σ L hL N).mp hE)
          (lt_of_lt_of_eq hpos (FP05From06.partition_eq σ L hL N hE))
          (lt_of_eq_of_lt (FP05From06.partition_eq σ L hL N hE).symm hfin)) := rfl

/-- Lemma A: the reference likelihood on the Gaussian coordinate space. -/
theorem lemma_A (hFP04 : FP04Statement) (hFP06 : FP06Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s)
    (hs2 : s < 1 - 1 / p) [hF : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]
    (hES : ∀ N : ℕ, CP7FP05Probe.FourierEnergySummable σ L hL N)
    (hPS : ∀ N : ℕ, 0 < CP7FP05Probe.fourierPartition σ L hL N (hES N))
    (hFS : ∀ N : ℕ, CP7FP05Probe.fourierPartition σ L hL N (hES N) < ⊤) :
    ∃ (Γ μ : Measure HS) (Z : ℝ) (f : HS → ℝ) (Ψ : HS → HS), CommonDataProp σ L hL s Γ μ Z f Ψ ∧
    ∃ (fS : (ℤ → ℂ) → ℝ) (ZS : ℝ),
      0 < ZS ∧ Measurable fS ∧ (∀ᵐ x ∂fourierCoordinateLaw (evenSeries σ) L, 0 < fS x) ∧
      Integrable fS (fourierCoordinateLaw (evenSeries σ) L) ∧
      (∫ x, fS x ∂fourierCoordinateLaw (evenSeries σ) L) = ZS ∧
      (∀ N : ℕ, Integrable (CP7FP05Probe.likelihood σ σ L hL N (hES N)) (fourierCoordinateLaw (evenSeries σ) L)) ∧
      Tendsto (fun N : ℕ => ∫ x, |CP7FP05Probe.likelihood σ σ L hL N (hES N) x - fS x|
        ∂fourierCoordinateLaw (evenSeries σ) L) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => (CP7FP05Probe.fourierPartition σ L hL N (hES N)).toReal /
        CP7FP05Probe.freePartition (evenSeries σ) hF.out L hL (CP7FP05Probe.modes N)) atTop (𝓝 ZS) ∧
      (∀ x, fS (κ x) = f x) ∧ ZS = Z ∧
      ∃ μ' : Measure (SmoothPeriodic L),
        μ' = (ENNReal.ofReal ZS)⁻¹ • (physicalGaussianLaw p b hp hb σ hσ L hL).withDensity
          (fun u => ENNReal.ofReal (fS (smoothFourierCoefficients L u))) ∧
        IsProbabilityMeasure μ' ∧
        ∀ H : BoundedContinuousFunction (PeriodicSobolev L 1) ℝ,
          Tendsto (fun N : ℕ => ∫ u, H (physicalSobolevEmbedding L hL 1 u)
            ∂(CP7FP05Probe.fourierLaw σ L hL N (hES N) (hPS N) (hFS N))) atTop
            (𝓝 (∫ u, H (physicalSobolevEmbedding L hL 1 u) ∂μ')) := by
  obtain ⟨Γ, μ, Z, f, Ψ, hcd⟩ := common_data hFP04 hFP06 p b hp hb σ hσ L hL s hs1 hs2
  obtain ⟨hΓp, hΓm, hμp, hZ, hfm, hfpos, hfint, hfNint, hfL1, hμf, he6, hlim6, -, -, -⟩ := id hcd
  have hemb := NlsGge.Probability.measurableEmbedding_cmPhysicalCoefficients (evenSeries σ) L s
  obtain ⟨fS, hfSm, hfS⟩ := hemb.exists_measurable_extend hfm (fun _ => ⟨0⟩)
  have hfSκ : ∀ x, fS (κ x) = f x := fun x => congrFun hfS x
  have hpos : ∀ᵐ x ∂fourierCoordinateLaw (evenSeries σ) L, 0 < fS x := by
    rw [← hΓm]
    exact (ae_map_iff hemb.measurable.aemeasurable (measurableSet_lt measurable_const hfSm)).2
      (by filter_upwards [hfpos] with x hx; rwa [hfSκ])
  have hfSint : Integrable fS (fourierCoordinateLaw (evenSeries σ) L) := by
    rw [← hΓm, hemb.integrable_map_iff, hfS]
    exact hfint
  have hZeq : ∫ x, fS x ∂fourierCoordinateLaw (evenSeries σ) L = Z := by
    have h1 : ∫ x, fS x ∂fourierCoordinateLaw (evenSeries σ) L = ∫ x, f x ∂Γ := by
      rw [← hΓm, hemb.integral_map]
      simp_rw [hfSκ]
    have h2 : ENNReal.ofReal Z = ∫⁻ x, ENNReal.ofReal (f x) ∂Γ := by
      have h := hμp.measure_univ
      rw [hμf, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        smul_eq_mul] at h
      have hne : ENNReal.ofReal Z ≠ 0 := (ENNReal.ofReal_pos.2 hZ).ne'
      calc ENNReal.ofReal Z = ENNReal.ofReal Z * ((ENNReal.ofReal Z)⁻¹ * ∫⁻ x, ENNReal.ofReal (f x) ∂Γ) := by
            rw [h, mul_one]
        _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hne ENNReal.ofReal_ne_top, one_mul]
    have h3 := ofReal_integral_eq_lintegral_ofReal hfint (hfpos.mono fun x hx => hx.le)
    rw [h1]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae (hfpos.mono fun x hx => hx.le)) hZ.le).1
      (h3.trans h2.symm)
  have hlikeq : ∀ N, CP7FP05Probe.likelihood σ σ L hL N (hES N) =
      fourierLikelihood σ L N := fun N => funext (FP05From06.likelihood_eq σ L hL N (hES N))
  have hint : ∀ N, Integrable (CP7FP05Probe.likelihood σ σ L hL N (hES N)) (fourierCoordinateLaw (evenSeries σ) L) :=
    fun N => by
      rw [hlikeq N, ← hΓm, hemb.integrable_map_iff]
      exact hfNint N
  have hL1 : Tendsto (fun N : ℕ => ∫ x, |CP7FP05Probe.likelihood σ σ L hL N (hES N) x - fS x|
      ∂fourierCoordinateLaw (evenSeries σ) L) atTop (𝓝 0) := by
    have key : ∀ N : ℕ, ∫ x, |CP7FP05Probe.likelihood σ σ L hL N (hES N) x - fS x|
        ∂fourierCoordinateLaw (evenSeries σ) L =
        (∫⁻ x, ENNReal.ofReal |fourierLikelihood σ L N (κ x) - f x| ∂Γ).toReal := by
      intro N
      have hmeas : AEStronglyMeasurable (fun x => |CP7FP05Probe.likelihood σ σ L hL N (hES N) x - fS x|)
          (fourierCoordinateLaw (evenSeries σ) L) := (((hint N).sub hfSint).abs).1
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => abs_nonneg _) hmeas]
      congr 1
      rw [← hΓm, hemb.lintegral_map]
      simp_rw [hfSκ, hlikeq N]
    simp_rw [key]
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hfL1
    rw [ENNReal.toReal_zero] at h0
    exact h0
  choose e he using he6
  have hE6 : ∀ N, FourierEnergySummable σ L N := fun N => (FP05From06.energySummable_iff σ L hL N).mp (hES N)
  have hpos6 : ∀ N, 0 < fourierPartition σ L N (hE6 N) := fun N =>
    lt_of_lt_of_eq (hPS N) (FP05From06.partition_eq σ L hL N (hES N))
  have hfin6 : ∀ N, fourierPartition σ L N (hE6 N) < ⊤ := fun N =>
    lt_of_eq_of_lt (FP05From06.partition_eq σ L hL N (hES N)).symm (hFS N)
  obtain ⟨hrel, -, hsob⟩ := hlim6 hE6 hpos6 hfin6 e he
  have hZSF : Tendsto (fun N : ℕ => (CP7FP05Probe.fourierPartition σ L hL N (hES N)).toReal /
        CP7FP05Probe.freePartition (evenSeries σ) hF.out L hL (CP7FP05Probe.modes N)) atTop (𝓝 Z) :=
    hrel.congr fun N => (FP05From06.relNorm_eq σ hF.out L hL N (hES N)).symm
  refine ⟨Γ, μ, Z, f, Ψ, hcd, fS, Z, hZ, hfSm, hpos, hfSint, hZeq, hint, hL1, hZSF, hfSκ, rfl, ?_⟩
  -- the density law and its H¹ weak-limit property
  obtain ⟨K, hK, hKmap, hKcoef⟩ :=
    physicalGaussianLaw_weighted_transport p b hp hb σ hσ L hL s hs1 Γ hΓm
  have hgm : Measurable (fun x : HS => ENNReal.ofReal (f x)) := ENNReal.measurable_ofReal.comp hfm
  have hdens : (fun u : SmoothPeriodic L => ENNReal.ofReal (fS (smoothFourierCoefficients L u))) =ᵐ[physicalGaussianLaw p b hp hb σ hσ L hL]
      ((fun x : HS => ENNReal.ofReal (f x)) ∘ K) := by
    filter_upwards [hKcoef] with u hu
    simp only [Function.comp_apply]
    rw [← hfSκ, hu]
  refine ⟨(ENNReal.ofReal Z)⁻¹ • (physicalGaussianLaw p b hp hb σ hσ L hL).withDensity
    (fun u => ENNReal.ofReal (fS (smoothFourierCoefficients L u))), rfl, ?_⟩
  have hμ'eq : (ENNReal.ofReal Z)⁻¹ • (physicalGaussianLaw p b hp hb σ hσ L hL).withDensity
      (fun u => ENNReal.ofReal (fS (smoothFourierCoefficients L u))) =
      (ENNReal.ofReal Z)⁻¹ • (physicalGaussianLaw p b hp hb σ hσ L hL).withDensity
        ((fun x : HS => ENNReal.ofReal (f x)) ∘ K) := by
    rw [withDensity_congr_ae hdens]
  have hμ'K : ((ENNReal.ofReal Z)⁻¹ • (physicalGaussianLaw p b hp hb σ hσ L hL).withDensity
      (fun u => ENNReal.ofReal (fS (smoothFourierCoefficients L u)))).map K = μ := by
    rw [hμ'eq, Measure.map_smul _ hK.aemeasurable, CP7FP01Probe.map_withDensity_comp _ hK hgm, hKmap, hμf]
  have hμ'ac : ((ENNReal.ofReal Z)⁻¹ • (physicalGaussianLaw p b hp hb σ hσ L hL).withDensity
      (fun u => ENNReal.ofReal (fS (smoothFourierCoefficients L u)))) ≪ physicalGaussianLaw p b hp hb σ hσ L hL :=
    (withDensity_absolutelyContinuous _ _).smul_left _
  have hμ'p : IsProbabilityMeasure ((ENNReal.ofReal Z)⁻¹ • (physicalGaussianLaw p b hp hb σ hσ L hL).withDensity
      (fun u => ENNReal.ofReal (fS (smoothFourierCoefficients L u)))) := by
    constructor
    have := congrArg (fun m : Measure HS => m Set.univ) hμ'K
    simp only [Measure.map_apply hK MeasurableSet.univ, Set.preimage_univ] at this
    rw [this]
    exact hμp.measure_univ
  refine ⟨hμ'p, ?_⟩
  intro G
  obtain ⟨ιm, hιcoef, hιw⟩ := hsob 1 le_rfl
  have hem : ∀ N, Measurable (e N) := fun N =>
    measurable_of_coeff_eq (e N) _ (measurable_extZeroFun _) (he N)
  have hmeasι : @Measurable HS (PeriodicSobolev L 1) _ (borel _) ιm :=
    measurable_of_continuous_borel ιm ιm.continuous
  have hcomm : ∀ N z, physicalSobolevEmbedding L hL 1 (CP7FP05Probe.fourierChart L hL N z) = ιm (e N z) := by
    intro N z
    apply Subtype.ext
    funext n
    exact (FourierChart.fourierChart_coeff L hL N z n).trans
      ((he N z n).symm.trans (hιcoef (e N z) n).symm)
  have h1 : ∀ N, (∫ u, G (physicalSobolevEmbedding L hL 1 u)
        ∂(CP7FP05Probe.fourierLaw σ L hL N (hES N) (hPS N) (hFS N))) =
      ∫ x, G (ιm x) ∂(Measure.map (e N)
        (fourierCoordinateMeasure σ L N (hE6 N) (hpos6 N) (hfin6 N))) := fun N => by
    rw [fourierLaw_eq]
    exact integral_map_transfer L hL 1 _ (CP7FP05Probe.fourierChart L hL N)
      (CP7FP05Probe.measurable_fourierChart L hL N) (e N) (hem N) ιm hmeasι (hcomm N) G
  have hae : ∀ᵐ u ∂(physicalGaussianLaw p b hp hb σ hσ L hL), ιm (K u) = physicalSobolevEmbedding L hL 1 u :=
    hKcoef.mono fun u hu => Subtype.ext (funext fun n => (hιcoef (K u) n).trans (congrFun hu n))
  have h2 := integral_smooth_eq_weighted L hL 1 (physicalGaussianLaw p b hp hb σ hσ L hL) _ hμ'ac K hK μ hμ'K
    ιm hmeasι hae G
  rw [h2]
  exact (hιw G).congr fun N => (h1 N).symm

end NlsGge.Signed.Periodic.FP05Root

namespace NlsGge.Signed.Periodic.FP05Root
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FixedChargeRoot NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe
  NlsGge.Signed.Periodic.FiniteGap

/-- Lemma N: finite-gap absolute normalizers converge to `Z_S` (resp. `Z_S M`) along every exhaustion. -/
theorem lemma_N (hFP04 : FP04Statement) (hFP06 : FP06Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) [hF : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]
    (P : ℕ →₀ ℝ)
    (hES : ∀ N : ℕ, CP7FP05Probe.FourierEnergySummable σ L hL N)
    (hPS : ∀ N : ℕ, 0 < CP7FP05Probe.fourierPartition σ L hL N (hES N))
    (hFS : ∀ N : ℕ, CP7FP05Probe.fourierPartition σ L hL N (hES N) < ⊤)
    (hGS : ∀ Λ : Finset ℤ, FiniteGapEnergySummable σ L hL Λ)
    (hGPS : ∀ Λ : Finset ℤ, 0 < finiteGapPartition σ L hL Λ (hGS Λ))
    (hGFS : ∀ Λ : Finset ℤ, finiteGapPartition σ L hL Λ (hGS Λ) < ⊤)
    (hGP : ∀ Λ : Finset ℤ, FiniteGapEnergySummable (fun j => σ j + P j) L hL Λ)
    (ZS M : ℝ)
    (hZSF : Tendsto (fun N : ℕ => (CP7FP05Probe.fourierPartition σ L hL N (hES N)).toReal /
        CP7FP05Probe.freePartition (evenSeries σ) hF.out L hL (CP7FP05Probe.modes N)) atTop (𝓝 ZS))
    (hratio : ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
      Tendsto (fun k => (finiteGapPartition (fun j => σ j + P j) L hL (Λs k) (hGP (Λs k))).toReal /
        (finiteGapPartition σ L hL (Λs k) (hGS (Λs k))).toReal) atTop (𝓝 M)) :
    ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
      Tendsto (fun k => (finiteGapPartition σ L hL (Λs k) (hGS (Λs k))).toReal /
        CP7FP05Probe.freePartition (evenSeries σ) hF.out L hL (Λs k)) atTop (𝓝 ZS) ∧
      Tendsto (fun k => (finiteGapPartition (fun j => σ j + P j) L hL (Λs k) (hGP (Λs k))).toReal /
        CP7FP05Probe.freePartition (evenSeries σ) hF.out L hL (Λs k)) atTop (𝓝 (ZS * M)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between (show (1 / 2 : ℝ) < 1 - 1 / p by
    have : 1 / p < 1 / 2 := (div_lt_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    linarith)
  obtain ⟨Γ, μ, Z, f, Ψ, hcd⟩ := common_data hFP04 hFP06 p b hp hb σ hσ L hL s hs1 hs2
  obtain ⟨hΓp, hΓm, hμp, hZ, hfm, hfpos, hfint, hfNint, hfL1, hμf, he6, hlim6, hΨm, hΨe, hlim4⟩ := hcd
  choose e he using he6
  have hE6 : ∀ N, FourierEnergySummable σ L N := fun N => (FP05From06.energySummable_iff σ L hL N).mp (hES N)
  have hpos6 : ∀ N, 0 < fourierPartition σ L N (hE6 N) := fun N =>
    lt_of_lt_of_eq (hPS N) (FP05From06.partition_eq σ L hL N (hES N))
  have hfin6 : ∀ N, fourierPartition σ L N (hE6 N) < ⊤ := fun N =>
    lt_of_eq_of_lt (FP05From06.partition_eq σ L hL N (hES N)).symm (hFS N)
  obtain ⟨hrel, -, -⟩ := hlim6 hE6 hpos6 hfin6 e he
  have hZeq : Z = ZS := tendsto_nhds_unique
    (hrel.congr fun N => (FP05From06.relNorm_eq σ hF.out L hL N (hES N)).symm) hZSF
  subst hZeq
  choose eG heG using fun Λ => (hΨe Λ).1
  intro Λs hmono hexh
  obtain ⟨hrel4, -⟩ := hlim4 Λs hmono hexh (fun k => hGS (Λs k)) (fun k => hGPS (Λs k)) (fun k => hGFS (Λs k))
    (fun k => eG (Λs k)) (fun k => heG (Λs k))
  have hS4 : Tendsto (fun k => (finiteGapPartition σ L hL (Λs k) (hGS (Λs k))).toReal /
        CP7FP05Probe.freePartition (evenSeries σ) hF.out L hL (Λs k)) atTop (𝓝 Z) := hrel4
  refine ⟨hS4, ?_⟩
  refine (hS4.mul (hratio Λs hmono hexh)).congr fun k => ?_
  have h1 : (finiteGapPartition σ L hL (Λs k) (hGS (Λs k))).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hGPS (Λs k)).ne' (hGFS (Λs k)).ne).ne'
  have h2 : CP7FP05Probe.freePartition (evenSeries σ) hF.out L hL (Λs k) ≠ 0 := by
    unfold CP7FP05Probe.freePartition
    exact (Finset.prod_pos fun n _ => div_pos Real.pi_pos (hF.out _)).ne'
  field_simp

end NlsGge.Signed.Periodic.FP05Root



namespace NlsGge.Signed.Periodic.FP05Root
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FiniteTiltsFP05

/-- The partial-sum charge converges pointwise (everywhere): `G_P(P_N u) → G_P(u)` for every smooth field `u`. -/
theorem poly_partial_tendsto (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    Tendsto (fun N : ℕ => polyCharge P L (smoothPartial L hL N (smoothFourierCoefficients L u))) atTop
      (𝓝 (polyCharge P L u)) := by
  set M : ℕ := P.support.sup id + 1 with hM
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hPM : ∀ j ∈ P.support, j ≤ M := fun j hj =>
    (Finset.le_sup (f := id) hj).trans (Nat.le_succ _)
  have hcont := continuous_polyChargeSobolev P L hL M hM1 hPM
  have hproj : Tendsto (fun N : ℕ => NlsGge.Pilot.weightedRealProjectionContinuous (physicalSobolevWeight L M)
      (NlsGge.Pilot.symmetricModes N) (physicalSobolevEmbedding L hL M u)) atTop
      (𝓝 (physicalSobolevEmbedding L hL M u)) :=
    NlsGge.Pilot.weightedProjection_tendsto (physicalSobolevWeight L M) (physicalSobolevEmbedding L hL M u)
  have h := (hcont.tendsto _).comp hproj
  rw [polyChargeSobolev_smooth] at h
  refine h.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [← physicalSobolevEmbedding_partial L hL M N (physicalSobolevEmbedding L hL M u), polyChargeSobolev_smooth]
  rfl

theorem likelihood_factor (σ : ℕ → ℝ) (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hES : CP7FP05Probe.FourierEnergySummable σ L hL N)
    (hEP : CP7FP05Probe.FourierEnergySummable (fun j => σ j + P j) L hL N) (x : ℤ → ℂ) :
    CP7FP05Probe.likelihood (fun j => σ j + P j) σ L hL N hEP x =
      Real.exp (-CP7FP05Probe.polynomialCharge P L (CP7FP05Probe.fourierChart L hL N (fun n => x n))) *
        CP7FP05Probe.likelihood σ σ L hL N hES x := by
  have hsplit := (FiniteTilts.chargeEnergy_add_finsupp σ
    (fun j => periodCharge j L (CP7FP05Probe.fourierChart L hL N (fun n => x n)).val.toFun) P
    (hES (fun n => x n))).2
  have hE : CP7FP05Probe.fourierEnergy (fun j => σ j + P j) L hL N hEP (fun n => x n) =
      CP7FP05Probe.fourierEnergy σ L hL N hES (fun n => x n) +
        CP7FP05Probe.polynomialCharge P L (CP7FP05Probe.fourierChart L hL N (fun n => x n)) := hsplit
  unfold CP7FP05Probe.likelihood
  rw [hE, ← Real.exp_add]
  congr 1
  ring

/-- Exact Gaussian integral of the finite Fourier likelihood: it integrates to the relative Fourier partition. -/
theorem lintegral_likelihood (σ : ℕ → ℝ) (hS : ∀ r : ℝ, 0 < evenSeries σ r) (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (hE : CP7FP05Probe.FourierEnergySummable β L hL N)
    (hfin : CP7FP05Probe.fourierPartition β L hL N hE < ⊤) :
    (∫⁻ z, ENNReal.ofReal (CP7FP05Probe.likelihood β σ L hL N hE z) ∂fourierCoordinateLaw (evenSeries σ) L) =
      ENNReal.ofReal ((CP7FP05Probe.fourierPartition β L hL N hE).toReal /
        CP7FP05Probe.freePartition (evenSeries σ) hS L hL (CP7FP05Probe.modes N)) := by
  classical
  let a : ↥(CP7FP05Probe.modes N) → ℝ := fun i => evenSeries σ (physicalFrequency L i)
  have ha : ∀ i, 0 < a i := fun i => hS _
  let E : CP7FP05Probe.Coordinates N → ℝ := CP7FP05Probe.fourierEnergy β L hL N hE
  let G : CP7FP05Probe.Coordinates N → ℝ := fun z => Real.exp (-E z + ∑ i, a i * ‖z i‖ ^ 2)
  have hG : Measurable G := Real.measurable_exp.comp
    ((CP7FP05Probe.measurable_fourierEnergy β L hL N hE).neg.add (by fun_prop))
  have hmap : (fourierCoordinateLaw (evenSeries σ) L).map (CP7FP05Probe.modes N).restrict =
      NlsGge.Measure.finiteComplexGaussian a :=
    NlsGge.Measure.countableComplexGaussian_map_finiteRestriction _ _
  have hpoint (z : ℤ → ℂ) :
      CP7FP05Probe.likelihood β σ L hL N hE z = G ((CP7FP05Probe.modes N).restrict z) := by
    unfold CP7FP05Probe.likelihood G
    rw [← Finset.sum_coe_sort]
    rfl
  simp_rw [hpoint]
  have hres : Measurable ((CP7FP05Probe.modes N).restrict : (ℤ → ℂ) → CP7FP05Probe.Coordinates N) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  have htrans := lintegral_map (μ := fourierCoordinateLaw (evenSeries σ) L)
    (f := fun z : CP7FP05Probe.Coordinates N => ENNReal.ofReal (G z))
    (g := ((CP7FP05Probe.modes N).restrict : (ℤ → ℂ) → CP7FP05Probe.Coordinates N))
    hG.ennreal_ofReal hres
  rw [hmap] at htrans
  refine htrans.symm.trans ?_
  rw [
    NlsGge.Measure.finiteComplexGaussian_density a ha,
    lintegral_withDensity_eq_lintegral_mul _
      (NlsGge.Measure.measurable_finiteGaussianPDF a).ennreal_ofReal hG.ennreal_ofReal]
  let C : ℝ := ∏ i, a i / Real.pi
  have hC : 0 < C := Finset.prod_pos fun i _ => div_pos (ha i) Real.pi_pos
  have hcancel (z : CP7FP05Probe.Coordinates N) :
      ENNReal.ofReal (∏ i, (a i / Real.pi) * Real.exp (-a i * ‖z i‖ ^ 2)) *
          ENNReal.ofReal (G z) = ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-E z)) := by
    rw [← ENNReal.ofReal_mul (le_of_lt (Finset.prod_pos fun i _ =>
      mul_pos (div_pos (ha i) Real.pi_pos) (Real.exp_pos _))),
      ← ENNReal.ofReal_mul hC.le]
    congr 1
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    change (C * Real.exp (∑ i, -a i * ‖z i‖ ^ 2)) *
      Real.exp (-E z + ∑ i, a i * ‖z i‖ ^ 2) = _
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  simp only [Pi.mul_apply]
  simp_rw [hcancel]
  rw [lintegral_const_mul' (ENNReal.ofReal C)
    (fun z : CP7FP05Probe.Coordinates N => ENNReal.ofReal (Real.exp (-E z)))
    ENNReal.ofReal_ne_top]
  change ENNReal.ofReal C * CP7FP05Probe.fourierPartition β L hL N hE = _
  have hZ := ENNReal.ofReal_toReal hfin.ne
  refine (congrArg (fun t => ENNReal.ofReal C * t) hZ.symm).trans ((ENNReal.ofReal_mul hC.le).symm.trans ?_)
  congr 1
  have hC' : C⁻¹ = ∏ i : ↥(CP7FP05Probe.modes N), Real.pi / a i := by
    simp only [C, ← Finset.prod_inv_distrib, inv_div]
  have hfree : CP7FP05Probe.freePartition (evenSeries σ) hS L hL (CP7FP05Probe.modes N) = C⁻¹ := by
    rw [hC']
    unfold CP7FP05Probe.freePartition
    exact (Finset.prod_coe_sort (CP7FP05Probe.modes N)
      (fun n => Real.pi / evenSeries σ (physicalFrequency L n))).symm
  rw [hfree, div_inv_eq_mul, mul_comm]

/-- Measurability of the finite Fourier likelihood. -/
theorem measurable_likelihood (β σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : CP7FP05Probe.FourierEnergySummable β L hL N) :
    Measurable (CP7FP05Probe.likelihood β σ L hL N hE) := by
  unfold CP7FP05Probe.likelihood
  refine Real.measurable_exp.comp ?_
  refine Measurable.add ?_ ?_
  · exact (CP7FP05Probe.measurable_fourierEnergy β L hL N hE).comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1) |>.neg
  · exact Finset.measurable_sum _ fun n _ => measurable_const.mul ((measurable_pi_apply n).norm.pow_const 2)

/-- The finite Fourier likelihood is integrable against the Gaussian coordinate law, as soon as its partition is finite. -/
theorem integrable_likelihood (σ : ℕ → ℝ) (hS : ∀ r : ℝ, 0 < evenSeries σ r) (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (hE : CP7FP05Probe.FourierEnergySummable β L hL N)
    (hfin : CP7FP05Probe.fourierPartition β L hL N hE < ⊤) :
    Integrable (CP7FP05Probe.likelihood β σ L hL N hE) (fourierCoordinateLaw (evenSeries σ) L) := by
  refine ⟨(measurable_likelihood β σ L hL N hE).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := CP7FP05Probe.likelihood β σ L hL N hE)
      (ae_of_all _ fun x => by unfold CP7FP05Probe.likelihood; exact Real.exp_nonneg _),
    lintegral_likelihood σ hS β L hL N hE hfin]
  exact ENNReal.ofReal_lt_top

end NlsGge.Signed.Periodic.FP05Root

namespace NlsGge.Signed.Periodic.FP05Root
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FiniteTiltsFP05

theorem chart_toFun_coord' (L : ℝ) (hL : 0 < L) (N : ℕ) (x : ℤ → ℂ) :
    (CP7FP05Probe.fourierChart L hL N (fun n => x n)).val.toFun = (smoothPartial L hL N x).val.toFun := by
  change fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) (fun n : CP7FP05Probe.modes N => x n)) = fourierPartial L N x
  rw [fourierPartial_eq_sum_fourierTerm, fourierPartial_eq_sum_fourierTerm]
  funext y
  refine Finset.sum_congr rfl fun n hn => ?_
  have : FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) (fun n : CP7FP05Probe.modes N => x n) n = x n := by
    simp [FiniteGap.extZeroFun, hn]
  rw [this]

theorem integrable_integral_of_prob {X : Type*} [MeasurableSpace X] (m : Measure X) (g : X → ℝ) (hg : Measurable g)
    (hg0 : 0 ≤ᵐ[m] g) (Z : ℝ) (hZ : 0 < Z)
    (hp : IsProbabilityMeasure ((ENNReal.ofReal Z)⁻¹ • m.withDensity (fun x => ENNReal.ofReal (g x)))) :
    Integrable g m ∧ ∫ x, g x ∂m = Z := by
  have h2 : ENNReal.ofReal Z = ∫⁻ x, ENNReal.ofReal (g x) ∂m := by
    have h := hp.measure_univ
    rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul] at h
    have hne : ENNReal.ofReal Z ≠ 0 := (ENNReal.ofReal_pos.2 hZ).ne'
    calc ENNReal.ofReal Z = ENNReal.ofReal Z * ((ENNReal.ofReal Z)⁻¹ * ∫⁻ x, ENNReal.ofReal (g x) ∂m) := by
          rw [h, mul_one]
      _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hne ENNReal.ofReal_ne_top, one_mul]
  have hint : Integrable g m :=
    ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hg0).2 (h2 ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  have h3 := ofReal_integral_eq_lintegral_ofReal hint hg0
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hg0) hZ.le).1 (h3.trans h2.symm)

/-- Lemma B: the S+P likelihood data. -/
theorem lemma_B (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (P : ℕ →₀ ℝ) (hS : ∀ r : ℝ, 0 < evenSeries σ r)
    (hES : ∀ N : ℕ, CP7FP05Probe.FourierEnergySummable σ L hL N)
    (hPS : ∀ N : ℕ, 0 < CP7FP05Probe.fourierPartition σ L hL N (hES N))
    (hFS : ∀ N : ℕ, CP7FP05Probe.fourierPartition σ L hL N (hES N) < ⊤)
    (hEP : ∀ N : ℕ, CP7FP05Probe.FourierEnergySummable (fun j => σ j + P j) L hL N)
    (hFP : ∀ N : ℕ, CP7FP05Probe.fourierPartition (fun j => σ j + P j) L hL N (hEP N) < ⊤)
    (fS : (ℤ → ℂ) → ℝ) (ZS : ℝ) (hZS : 0 < ZS) (hfSm : Measurable fS)
    (hfpos : ∀ᵐ x ∂fourierCoordinateLaw (evenSeries σ) L, 0 < fS x)
    (hfint : Integrable fS (fourierCoordinateLaw (evenSeries σ) L))
    (hlint : ∀ N : ℕ, Integrable (CP7FP05Probe.likelihood σ σ L hL N (hES N)) (fourierCoordinateLaw (evenSeries σ) L))
    (hL1 : Tendsto (fun N : ℕ => ∫ x, |CP7FP05Probe.likelihood σ σ L hL N (hES N) x - fS x|
        ∂fourierCoordinateLaw (evenSeries σ) L) atTop (𝓝 0))
    (hZSF : Tendsto (fun N : ℕ => (CP7FP05Probe.fourierPartition σ L hL N (hES N)).toReal /
        CP7FP05Probe.freePartition (evenSeries σ) hS L hL (CP7FP05Probe.modes N)) atTop (𝓝 ZS))
    (μS μP : Measure (SmoothPeriodic L)) (hμPp : IsProbabilityMeasure μP)
    (hμS : μS = (ENNReal.ofReal ZS)⁻¹ • (physicalGaussianLaw p b hp hb σ hσ L hL).withDensity
          (fun u => ENNReal.ofReal (fS (smoothFourierCoefficients L u))))
    (hM : 0 < ∫ u, Real.exp (-CP7FP05Probe.polynomialCharge P L u) ∂μS)
    (hμP : μP = (ENNReal.ofReal (∫ u, Real.exp (-CP7FP05Probe.polynomialCharge P L u) ∂μS))⁻¹ •
        μS.withDensity (fun u => ENNReal.ofReal (Real.exp (-CP7FP05Probe.polynomialCharge P L u))))
    (hratio : Tendsto (fun N : ℕ => (CP7FP05Probe.fourierPartition (fun j => σ j + P j) L hL N (hEP N)).toReal /
        (CP7FP05Probe.fourierPartition σ L hL N (hES N)).toReal) atTop
        (𝓝 (∫ u, Real.exp (-CP7FP05Probe.polynomialCharge P L u) ∂μS))) :
    ∃ fP : (ℤ → ℂ) → ℝ,
      Measurable fP ∧ (∀ᵐ x ∂fourierCoordinateLaw (evenSeries σ) L, 0 < fP x) ∧
      Integrable fP (fourierCoordinateLaw (evenSeries σ) L) ∧
      (∀ᵐ u ∂physicalGaussianLaw p b hp hb σ hσ L hL,
        fP (smoothFourierCoefficients L u) =
          Real.exp (-CP7FP05Probe.polynomialCharge P L u) * fS (smoothFourierCoefficients L u)) ∧
      (∫ x, fP x ∂fourierCoordinateLaw (evenSeries σ) L) =
        ZS * ∫ u, Real.exp (-CP7FP05Probe.polynomialCharge P L u) ∂μS ∧
      μP.map (smoothFourierCoefficients L) =
        (ENNReal.ofReal (ZS * ∫ u, Real.exp (-CP7FP05Probe.polynomialCharge P L u) ∂μS))⁻¹ •
          (fourierCoordinateLaw (evenSeries σ) L).withDensity (fun x => ENNReal.ofReal (fP x)) ∧
      (∀ N : ℕ, Integrable (CP7FP05Probe.likelihood (fun j => σ j + P j) σ L hL N (hEP N))
        (fourierCoordinateLaw (evenSeries σ) L)) ∧
      Tendsto (fun N : ℕ => ∫ x, |CP7FP05Probe.likelihood (fun j => σ j + P j) σ L hL N (hEP N) x - fP x|
        ∂fourierCoordinateLaw (evenSeries σ) L) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => (CP7FP05Probe.fourierPartition (fun j => σ j + P j) L hL N (hEP N)).toReal /
        CP7FP05Probe.freePartition (evenSeries σ) hS L hL (CP7FP05Probe.modes N)) atTop
        (𝓝 (ZS * ∫ u, Real.exp (-CP7FP05Probe.polynomialCharge P L u) ∂μS)) := by
  set M : ℝ := ∫ u, Real.exp (-CP7FP05Probe.polynomialCharge P L u) ∂μS with hMdef
  set γ := physicalGaussianLaw p b hp hb σ hσ L hL with hγdef
  set γF := fourierCoordinateLaw (evenSeries σ) L with hγFdef
  have : PolishSpace (SmoothPeriodic L) := NlsGge.Signed.Periodic.ReferenceIndependence.polishSpace_smoothPeriodic L
  have hemb : MeasurableEmbedding (smoothFourierCoefficients L) :=
    (measurable_smoothFourierCoefficients L).measurableEmbedding (smoothFourierCoefficients_injective L hL)
  have hγm : γ.map (smoothFourierCoefficients L) = γF :=
    (physicalGaussianLaw_characterization p b hp hb σ hσ L hL).2.1
  obtain ⟨GP', hGPm, hGP⟩ := hemb.exists_measurable_extend (g := CP7FP05Probe.polynomialCharge P L)
    (measurable_polyCharge P L) (fun _ => ⟨0⟩)
  have hGPu : ∀ u, GP' (smoothFourierCoefficients L u) = CP7FP05Probe.polynomialCharge P L u :=
    fun u => congrFun hGP u
  have hI : ∀ g : (ℤ → ℂ) → ℝ, ∫ x, g x ∂γF = ∫ u, g (smoothFourierCoefficients L u) ∂γ := fun g => by
    rw [← hγm, hemb.integral_map]
  have hInt : ∀ g : (ℤ → ℂ) → ℝ, Integrable g γF ↔ Integrable (fun u => g (smoothFourierCoefficients L u)) γ :=
    fun g => by rw [← hγm, hemb.integrable_map_iff]; rfl
  set fP : (ℤ → ℂ) → ℝ := fun x => Real.exp (-GP' x) * fS x with hfPdef
  have hfPm : Measurable fP := (Real.measurable_exp.comp hGPm.neg).mul hfSm
  have hfPpos : ∀ᵐ x ∂γF, 0 < fP x := hfpos.mono fun x hx => mul_pos (Real.exp_pos _) hx
  have hfP0 : 0 ≤ᵐ[γF] fP := hfPpos.mono fun x hx => hx.le
  have hae : ∀ᵐ u ∂γ, fP (smoothFourierCoefficients L u) =
      Real.exp (-CP7FP05Probe.polynomialCharge P L u) * fS (smoothFourierCoefficients L u) :=
    ae_of_all _ fun u => by simp only [hfPdef, hGPu]
  -- the coefficient law of the tilted measure
  have hgm : Measurable (fun x => ENNReal.ofReal (fP x)) := ENNReal.measurable_ofReal.comp hfPm
  have hamL : Measurable (fun u : SmoothPeriodic L => ENNReal.ofReal (fS (smoothFourierCoefficients L u))) :=
    ENNReal.measurable_ofReal.comp (hfSm.comp (measurable_smoothFourierCoefficients L))
  have hbmL : Measurable (fun u : SmoothPeriodic L =>
      ENNReal.ofReal (Real.exp (-CP7FP05Probe.polynomialCharge P L u))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_polyCharge P L).neg)
  have hmul : (fun u : SmoothPeriodic L => ENNReal.ofReal (fS (smoothFourierCoefficients L u))) *
      (fun u => ENNReal.ofReal (Real.exp (-CP7FP05Probe.polynomialCharge P L u))) =
      fun u => ENNReal.ofReal (fP (smoothFourierCoefficients L u)) := by
    funext u
    simp only [Pi.mul_apply, hfPdef, hGPu]
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
  have hden : μS.withDensity (fun u => ENNReal.ofReal (Real.exp (-CP7FP05Probe.polynomialCharge P L u))) =
      (ENNReal.ofReal ZS)⁻¹ • γ.withDensity
        ((fun x => ENNReal.ofReal (fP x)) ∘ smoothFourierCoefficients L) := by
    rw [hμS, withDensity_smul_measure, ← withDensity_mul γ hamL hbmL, hmul]
    rfl
  have hconst : (ENNReal.ofReal M)⁻¹ * (ENNReal.ofReal ZS)⁻¹ = (ENNReal.ofReal (ZS * M))⁻¹ := by
    rw [ENNReal.ofReal_mul hZS.le, ENNReal.mul_inv (a := ENNReal.ofReal ZS) (b := ENNReal.ofReal M)
      (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  have hμPmap : μP.map (smoothFourierCoefficients L) =
      (ENNReal.ofReal (ZS * M))⁻¹ • γF.withDensity (fun x => ENNReal.ofReal (fP x)) := by
    rw [hμP, hden, smul_smul, hconst, Measure.map_smul _ hemb.measurable.aemeasurable,
      CP7FP01Probe.map_withDensity_comp γ (measurable_smoothFourierCoefficients L) hgm, hγm]
  have hZSM : 0 < ZS * M := mul_pos hZS hM
  have hprobF : IsProbabilityMeasure ((ENNReal.ofReal (ZS * M))⁻¹ • γF.withDensity (fun x => ENNReal.ofReal (fP x))) := by
    rw [← hμPmap]
    have := hμPp
    infer_instance
  obtain ⟨hfPint, hfPI⟩ := integrable_integral_of_prob γF fP hfPm hfP0 (ZS * M) hZSM hprobF
  -- relative normalizers
  have hfree : ∀ N : ℕ, 0 < CP7FP05Probe.freePartition (evenSeries σ) hS L hL (CP7FP05Probe.modes N) := by
    intro N
    unfold CP7FP05Probe.freePartition
    exact Finset.prod_pos fun n _ => div_pos Real.pi_pos (hS _)
  have hZPF : Tendsto (fun N : ℕ => (CP7FP05Probe.fourierPartition (fun j => σ j + P j) L hL N (hEP N)).toReal /
        CP7FP05Probe.freePartition (evenSeries σ) hS L hL (CP7FP05Probe.modes N)) atTop (𝓝 (ZS * M)) := by
    refine (hZSF.mul hratio).congr fun N => ?_
    have h1 : (CP7FP05Probe.fourierPartition σ L hL N (hES N)).toReal ≠ 0 :=
      (ENNReal.toReal_pos (hPS N).ne' (hFS N).ne).ne'
    have h2 : CP7FP05Probe.freePartition (evenSeries σ) hS L hL (CP7FP05Probe.modes N) ≠ 0 :=
      (hfree N).ne'
    field_simp
  have hIlik : ∀ N : ℕ, ∫ x, CP7FP05Probe.likelihood (fun j => σ j + P j) σ L hL N (hEP N) x ∂γF =
      (CP7FP05Probe.fourierPartition (fun j => σ j + P j) L hL N (hEP N)).toReal /
        CP7FP05Probe.freePartition (evenSeries σ) hS L hL (CP7FP05Probe.modes N) := by
    intro N
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => by unfold CP7FP05Probe.likelihood; exact Real.exp_nonneg _)
      (measurable_likelihood _ σ L hL N (hEP N)).aestronglyMeasurable,
      lintegral_likelihood σ hS _ L hL N (hEP N) (hFP N),
      ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg (hfree N).le)]
  have hlikint : ∀ N : ℕ, Integrable (CP7FP05Probe.likelihood (fun j => σ j + P j) σ L hL N (hEP N)) γF :=
    fun N => integrable_likelihood σ hS _ L hL N (hEP N) (hFP N)
  -- L¹ convergence via Scheffe
  have hcoord : ∀ (N : ℕ) (u : SmoothPeriodic L),
      CP7FP05Probe.likelihood (fun j => σ j + P j) σ L hL N (hEP N) (smoothFourierCoefficients L u) =
        Real.exp (-polyCharge P L (smoothPartial L hL N (smoothFourierCoefficients L u))) *
          CP7FP05Probe.likelihood σ σ L hL N (hES N) (smoothFourierCoefficients L u) := by
    intro N u
    have hpc : CP7FP05Probe.polynomialCharge P L (CP7FP05Probe.fourierChart L hL N (fun n => smoothFourierCoefficients L u n)) =
        polyCharge P L (smoothPartial L hL N (smoothFourierCoefficients L u)) := by
      unfold CP7FP05Probe.polynomialCharge polyCharge
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [chart_toFun_coord']
    rw [likelihood_factor σ P L hL N (hES N) (hEP N), hpc]
  have hγF0 : ∀ N, 0 ≤ CP7FP05Probe.likelihood σ σ L hL N (hES N) := fun N x => by
    unfold CP7FP05Probe.likelihood; exact Real.exp_nonneg _
  have hfS0 : 0 ≤ᵐ[γ] fun u => fS (smoothFourierCoefficients L u) := by
    have : ∀ᵐ x ∂γ.map (smoothFourierCoefficients L), 0 < fS x := by rw [hγm]; exact hfpos
    exact (ae_of_ae_map hemb.measurable.aemeasurable this).mono fun u hu => hu.le
  have hmain : Tendsto (fun N : ℕ => ∫ u, |Real.exp (-polyCharge P L (smoothPartial L hL N (smoothFourierCoefficients L u))) *
        CP7FP05Probe.likelihood σ σ L hL N (hES N) (smoothFourierCoefficients L u) -
        Real.exp (-CP7FP05Probe.polynomialCharge P L u) * fS (smoothFourierCoefficients L u)| ∂γ)
      atTop (𝓝 0) := by
    refine tendsto_L1_mul (m := γ) (f := fun N u => CP7FP05Probe.likelihood σ σ L hL N (hES N) (smoothFourierCoefficients L u))
      (f₀ := fun u => fS (smoothFourierCoefficients L u))
      (w := fun N u => Real.exp (-polyCharge P L (smoothPartial L hL N (smoothFourierCoefficients L u))))
      (w₀ := fun u => Real.exp (-CP7FP05Probe.polynomialCharge P L u))
      (fun N => (hInt (CP7FP05Probe.likelihood σ σ L hL N (hES N))).1 (hlint N)) ((hInt fS).1 hfint) ?_ ?_ ?_ ?_ (fun N u => Real.exp_nonneg _)
      (fun u => Real.exp_nonneg _) ?_ ?_ ?_
    · have := hL1.congr fun N => hI (fun x => |CP7FP05Probe.likelihood σ σ L hL N (hES N) x - fS x|)
      exact this
    · exact ae_of_all _ fun u => (Real.continuous_exp.tendsto _).comp (poly_partial_tendsto P L hL u).neg
    · exact fun N => ae_of_all _ fun u => hγF0 N _
    · exact hfS0
    · intro N
      have h := (hInt (CP7FP05Probe.likelihood (fun j => σ j + P j) σ L hL N (hEP N))).1 (hlikint N)
      exact h.congr (ae_of_all _ fun u => hcoord N u)
    · have h := (hInt fP).1 hfPint
      exact h.congr (hae.mono fun u hu => hu)
    · have h1 : ∀ N : ℕ, ∫ u, Real.exp (-polyCharge P L (smoothPartial L hL N (smoothFourierCoefficients L u))) *
          CP7FP05Probe.likelihood σ σ L hL N (hES N) (smoothFourierCoefficients L u) ∂γ =
          (CP7FP05Probe.fourierPartition (fun j => σ j + P j) L hL N (hEP N)).toReal /
            CP7FP05Probe.freePartition (evenSeries σ) hS L hL (CP7FP05Probe.modes N) := by
        intro N
        rw [← hIlik N, hI]
        exact integral_congr_ae (ae_of_all _ fun u => (hcoord N u).symm)
      have h2 : ∫ u, Real.exp (-CP7FP05Probe.polynomialCharge P L u) * fS (smoothFourierCoefficients L u) ∂γ = ZS * M := by
        rw [← hfPI, hI]
        exact integral_congr_ae (hae.mono fun u hu => hu.symm)
      simp_rw [h1, h2]
      exact hZPF
  refine ⟨fP, hfPm, hfPpos, hfPint, hae, hfPI, hμPmap, hlikint, ?_, hZPF⟩
  have key : ∀ N : ℕ, ∫ x, |CP7FP05Probe.likelihood (fun j => σ j + P j) σ L hL N (hEP N) x - fP x| ∂γF =
      ∫ u, |Real.exp (-polyCharge P L (smoothPartial L hL N (smoothFourierCoefficients L u))) *
        CP7FP05Probe.likelihood σ σ L hL N (hES N) (smoothFourierCoefficients L u) -
        Real.exp (-CP7FP05Probe.polynomialCharge P L u) * fS (smoothFourierCoefficients L u)| ∂γ := by
    intro N
    rw [hI]
    refine integral_congr_ae (hae.mono fun u hu => ?_)
    simp only
    rw [hcoord N u, hu]
  simp_rw [key]
  exact hmain

end NlsGge.Signed.Periodic.FP05Root

namespace NlsGge.Signed.Periodic.FP05Root

theorem pin_lemma {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] (m : Measure X) (T : X → Z)
    (hT : Measurable T) (φ : X → ℝ) (ψ : Z → ℝ) (hψ : Measurable ψ) (h : φ =ᵐ[m] ψ ∘ T) :
    (m.tilted (fun x => -φ x)).map T = (m.map T).tilted (fun z => -ψ z) := by
  rw [tilted_map m T hT (fun z => -ψ z) hψ.neg]
  have h' : (fun x => -φ x) =ᵐ[m] ((fun z => -ψ z) ∘ T) := h.mono fun x hx => by
    simp only [Function.comp_apply, hx]
  rw [tilted_congr h']

theorem pin_family {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (m : Measure X) (T : X → Z) (hT : Measurable T) (n : Measure Y) (S : Y → Z) (hS : Measurable S)
    (hmn : m.map T = n.map S) (φ : X → ℝ) (ψ : Z → ℝ) (hψ : Measurable ψ) (h : φ =ᵐ[m] ψ ∘ T)
    (G : Y → ℝ) (hG : ∀ y, ψ (S y) = G y) :
    (m.tilted (fun x => -φ x)).map T = (n.tilted (fun y => -G y)).map S := by
  rw [pin_lemma m T hT φ ψ hψ h, hmn, tilted_map n S hS (fun z => -ψ z) hψ.neg]
  have heq : ((fun z => -ψ z) ∘ S) = fun y => -G y := funext fun y => by
    simp only [Function.comp_apply, hG y]
  rw [heq]

theorem pin_S {W X Y Zk : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Zk]
    (c : Measure W) (e : W → X) (chart : W → Y) (he : Measurable e) (hch : Measurable chart)
    (T : X → Zk) (S : Y → Zk) (hT : Measurable T) (hS : Measurable S) (hc : ∀ w, T (e w) = S (chart w)) :
    (c.map e).map T = (c.map chart).map S := by
  rw [Measure.map_map hT he, Measure.map_map hS hch]
  congr 1
  exact funext hc

theorem isProb_of_pin {X Y Zk : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Zk]
    (ρ : Measure X) (T : X → Zk) (hT : Measurable T) (ν : Measure Y) (S : Y → Zk) [IsProbabilityMeasure ν]
    (h : ρ.map T = ν.map S) : IsProbabilityMeasure ρ := by
  haveI : IsProbabilityMeasure (ρ.map T) := by rw [h]; infer_instance
  exact Measure.isProbabilityMeasure_of_map hT.aemeasurable

theorem transfer_exp {W X Y : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]
    (c : Measure W) (e : W → X) (chart : W → Y) (he : Measurable e) (hch : Measurable chart)
    (φ : X → ℝ) (ψ : Y → ℝ) (hφ : Measurable φ) (hψ : Measurable ψ) (hcomm : ∀ w, φ (e w) = ψ (chart w)) :
    (Integrable φ (c.map e) ↔ Integrable ψ (c.map chart)) ∧
      ∫ x, φ x ∂(c.map e) = ∫ y, ψ y ∂(c.map chart) := by
  have hfun : (φ ∘ e) = (ψ ∘ chart) := funext hcomm
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure hφ.aestronglyMeasurable he.aemeasurable,
      integrable_map_measure hψ.aestronglyMeasurable hch.aemeasurable, hfun]
  · rw [integral_map he.aemeasurable hφ.aestronglyMeasurable,
      integral_map hch.aemeasurable hψ.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hcomm)

end NlsGge.Signed.Periodic.FP05Root

namespace NlsGge.Signed.Periodic.FP05Root
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FixedChargeRoot NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe
  NlsGge.Signed.Periodic.FiniteGap NlsGge.Signed.Periodic.FiniteTiltsFP05

set_option quotPrecheck false in
set_option hygiene false in
local notation "HS" => GaussianHilbert (evenSeries σ) L s
set_option quotPrecheck false in
set_option hygiene false in
local notation "κ" => NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s

/-- Lemma W: the weighted-space laws of clause 25, for one `s`. -/
theorem lemma_W (hFP04 : FP04Statement) (hFP06 : FP06Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) [hF : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]
    (P : ℕ →₀ ℝ)
    (hES : ∀ N : ℕ, CP7FP05Probe.FourierEnergySummable σ L hL N)
    (hPS : ∀ N : ℕ, 0 < CP7FP05Probe.fourierPartition σ L hL N (hES N))
    (hFS : ∀ N : ℕ, CP7FP05Probe.fourierPartition σ L hL N (hES N) < ⊤)
    (hEP : ∀ N : ℕ, CP7FP05Probe.FourierEnergySummable (fun j => σ j + P j) L hL N)
    (hPP : ∀ N : ℕ, 0 < CP7FP05Probe.fourierPartition (fun j => σ j + P j) L hL N (hEP N))
    (hFP : ∀ N : ℕ, CP7FP05Probe.fourierPartition (fun j => σ j + P j) L hL N (hEP N) < ⊤)
    (hGS : ∀ Λ : Finset ℤ, FiniteGapEnergySummable σ L hL Λ)
    (hGPS : ∀ Λ : Finset ℤ, 0 < finiteGapPartition σ L hL Λ (hGS Λ))
    (hGFS : ∀ Λ : Finset ℤ, finiteGapPartition σ L hL Λ (hGS Λ) < ⊤)
    (hGP : ∀ Λ : Finset ℤ, FiniteGapEnergySummable (fun j => σ j + P j) L hL Λ)
    (hGPP : ∀ Λ : Finset ℤ, 0 < finiteGapPartition (fun j => σ j + P j) L hL Λ (hGP Λ))
    (hGFP : ∀ Λ : Finset ℤ, finiteGapPartition (fun j => σ j + P j) L hL Λ (hGP Λ) < ⊤)
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (fS : (ℤ → ℂ) → ℝ) (ZS : ℝ)
    (hfSm : Measurable fS) (hfSint : Integrable fS (fourierCoordinateLaw (evenSeries σ) L))
    (hZeq : (∫ x, fS x ∂fourierCoordinateLaw (evenSeries σ) L) = ZS)
    (hlint : ∀ N : ℕ, Integrable (CP7FP05Probe.likelihood σ σ L hL N (hES N)) (fourierCoordinateLaw (evenSeries σ) L))
    (hL1 : Tendsto (fun N : ℕ => ∫ x, |CP7FP05Probe.likelihood σ σ L hL N (hES N) x - fS x|
        ∂fourierCoordinateLaw (evenSeries σ) L) atTop (𝓝 0))
    (μS μP : Measure (SmoothPeriodic L)) (hμPp : IsProbabilityMeasure μP)
    (hμS : μS = (ENNReal.ofReal ZS)⁻¹ • (physicalGaussianLaw p b hp hb σ hσ L hL).withDensity
          (fun u => ENNReal.ofReal (fS (smoothFourierCoefficients L u))))
    (hμPt : μP = μS.tilted (fun u => -CP7FP05Probe.polynomialCharge P L u))
    (hνSF : ∀ N, IsProbabilityMeasure (CP7FP05Probe.fourierLaw σ L hL N (hES N) (hPS N) (hFS N)))
    (hνPF : ∀ N, IsProbabilityMeasure
      (CP7FP05Probe.fourierLaw (fun j => σ j + P j) L hL N (hEP N) (hPP N) (hFP N)))
    (hνSG : ∀ Λ, IsProbabilityMeasure (finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ)))
    (hνPG : ∀ Λ, IsProbabilityMeasure (finiteGapLaw (fun j => σ j + P j) L hL Λ (hGP Λ) (hGPP Λ) (hGFP Λ)))
    (tF : ∀ N, CP7FP05Probe.fourierLaw (fun j => σ j + P j) L hL N (hEP N) (hPP N) (hFP N) =
      (CP7FP05Probe.fourierLaw σ L hL N (hES N) (hPS N) (hFS N)).tilted
        (fun u => -CP7FP05Probe.polynomialCharge P L u))
    (tG : ∀ Λ, finiteGapLaw (fun j => σ j + P j) L hL Λ (hGP Λ) (hGPP Λ) (hGFP Λ) =
      (finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ)).tilted (fun u => -CP7FP05Probe.polynomialCharge P L u))
    (hwF : ∀ N, Integrable (fun u => Real.exp (2 * |CP7FP05Probe.polynomialCharge P L u|))
      (CP7FP05Probe.fourierLaw σ L hL N (hES N) (hPS N) (hFS N)))
    (hCF : ∃ C : ℝ, ∀ N, (∫ u, Real.exp (2 * |CP7FP05Probe.polynomialCharge P L u|)
      ∂CP7FP05Probe.fourierLaw σ L hL N (hES N) (hPS N) (hFS N)) ≤ C)
    (hwG : ∀ Λ, Integrable (fun u => Real.exp (2 * |CP7FP05Probe.polynomialCharge P L u|))
      (finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ)))
    (hCG : ∃ C : ℝ, ∀ Λ, (∫ u, Real.exp (2 * |CP7FP05Probe.polynomialCharge P L u|)
      ∂finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ)) ≤ C) :
    ∃ (ρS ρP : Measure HS) (ρSF ρPF : ℕ → Measure HS) (ρSG ρPG : Finset ℤ → Measure HS),
      IsProbabilityMeasure ρS ∧ IsProbabilityMeasure ρP ∧
      ρS.map κ = μS.map (smoothFourierCoefficients L) ∧
      ρP.map κ = μP.map (smoothFourierCoefficients L) ∧
      (∀ N, IsProbabilityMeasure (ρSF N) ∧ IsProbabilityMeasure (ρPF N) ∧
        (ρSF N).map κ = (CP7FP05Probe.fourierLaw σ L hL N (hES N) (hPS N) (hFS N)).map (smoothFourierCoefficients L) ∧
        (ρPF N).map κ = (CP7FP05Probe.fourierLaw (fun j => σ j + P j) L hL N (hEP N) (hPP N) (hFP N)).map
          (smoothFourierCoefficients L)) ∧
      (∀ Λ, IsProbabilityMeasure (ρSG Λ) ∧ IsProbabilityMeasure (ρPG Λ) ∧
        (ρSG Λ).map κ = (finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ)).map (smoothFourierCoefficients L) ∧
        (ρPG Λ).map κ = (finiteGapLaw (fun j => σ j + P j) L hL Λ (hGP Λ) (hGPP Λ) (hGFP Λ)).map
          (smoothFourierCoefficients L)) ∧
      ∀ H : BoundedContinuousFunction HS ℝ,
        Tendsto (fun N => ∫ x, H x ∂ρSF N) atTop (𝓝 (∫ x, H x ∂ρS)) ∧
        Tendsto (fun N => ∫ x, H x ∂ρPF N) atTop (𝓝 (∫ x, H x ∂ρP)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => ∫ x, H x ∂ρSG (Λs k)) atTop (𝓝 (∫ x, H x ∂ρS)) ∧
          Tendsto (fun k => ∫ x, H x ∂ρPG (Λs k)) atTop (𝓝 (∫ x, H x ∂ρP)) := by
  obtain ⟨Γ, μ, Z, f, Ψ, hcd, fS', ZS', hZS', hfS'm, hpos', hfS'int, hZ'eq, hlint', hL1', -, hfS'κ, hZS'Z, -⟩ :=
    lemma_A hFP04 hFP06 p b hp hb σ hσ L hL s hs1 hs2 hES hPS hFS
  obtain ⟨hΓp, hΓm, hμp, hZ, hfm, hfpos, hfint6, hfNint, hfL1, hμf, he6, hlim6, hΨm, hΨe, hlim4⟩ := id hcd
  -- the two likelihoods agree almost everywhere and have the same integral
  have hae : fS' =ᵐ[fourierCoordinateLaw (evenSeries σ) L] fS :=
    ScalarLikelihood.ae_eq_of_integral_abs_sub_tendsto hlint hfS'int hfSint hL1' hL1
  have hZZ : Z = ZS := by
    rw [← hZS'Z, ← hZ'eq, ← hZeq]
    exact integral_congr_ae hae
  -- smooth-field Fourier coefficient embedding
  have : PolishSpace (SmoothPeriodic L) := NlsGge.Signed.Periodic.ReferenceIndependence.polishSpace_smoothPeriodic L
  have hembS : MeasurableEmbedding (smoothFourierCoefficients L) :=
    (measurable_smoothFourierCoefficients L).measurableEmbedding (smoothFourierCoefficients_injective L hL)
  have hembH := NlsGge.Probability.measurableEmbedding_cmPhysicalCoefficients (evenSeries σ) L s
  have hκm : Measurable κ := hembH.measurable
  have hsm : Measurable (smoothFourierCoefficients L) := measurable_smoothFourierCoefficients L
  have hγm : (physicalGaussianLaw p b hp hb σ hσ L hL).map (smoothFourierCoefficients L) =
      fourierCoordinateLaw (evenSeries σ) L :=
    (physicalGaussianLaw_characterization p b hp hb σ hσ L hL).2.1
  -- the pinned reference law on the weighted space
  have hg1 : Measurable (fun y : ℤ → ℂ => ENNReal.ofReal (fS' y)) := ENNReal.measurable_ofReal.comp hfS'm
  have hg2 : Measurable (fun y : ℤ → ℂ => ENNReal.ofReal (fS y)) := ENNReal.measurable_ofReal.comp hfSm
  have hμmap : μ.map κ = μS.map (smoothFourierCoefficients L) := by
    have h1 : μ.map κ = (ENNReal.ofReal Z)⁻¹ • (fourierCoordinateLaw (evenSeries σ) L).withDensity
        (fun y => ENNReal.ofReal (fS' y)) := by
      rw [hμf, Measure.map_smul _ hκm.aemeasurable]
      have hden : (fun x : HS => ENNReal.ofReal (f x)) = (fun y => ENNReal.ofReal (fS' y)) ∘ κ :=
        funext fun x => by simp only [Function.comp_apply, hfS'κ]
      rw [hden, CP7FP01Probe.map_withDensity_comp Γ hκm hg1, hΓm]
    have h2 : μS.map (smoothFourierCoefficients L) = (ENNReal.ofReal ZS)⁻¹ •
        (fourierCoordinateLaw (evenSeries σ) L).withDensity (fun y => ENNReal.ofReal (fS y)) := by
      rw [hμS, Measure.map_smul _ hsm.aemeasurable]
      have hden : (fun u : SmoothPeriodic L => ENNReal.ofReal (fS (smoothFourierCoefficients L u))) =
          (fun y => ENNReal.ofReal (fS y)) ∘ smoothFourierCoefficients L := rfl
      rw [hden, CP7FP01Probe.map_withDensity_comp _ hsm hg2, hγm]
    rw [h1, h2, hZZ]
    congr 1
    exact withDensity_congr_ae (hae.mono fun y hy => congrArg ENNReal.ofReal hy)
  obtain ⟨K, hK, hKmap, hKcoef⟩ :=
    physicalGaussianLaw_weighted_transport p b hp hb σ hσ L hL s hs1 Γ hΓm
  obtain ⟨GP', hGPm, hGPext⟩ := hembS.exists_measurable_extend (g := CP7FP05Probe.polynomialCharge P L)
    (measurable_polyCharge P L) (fun _ => ⟨0⟩)
  have hGPu : ∀ u, GP' (smoothFourierCoefficients L u) = CP7FP05Probe.polynomialCharge P L u :=
    fun u => congrFun hGPext u
  -- Fourier / finite-gap parametrizations
  choose e he using he6
  have hE6 : ∀ N, FourierEnergySummable σ L N := fun N => (FP05From06.energySummable_iff σ L hL N).mp (hES N)
  have hpos6 : ∀ N, 0 < fourierPartition σ L N (hE6 N) := fun N =>
    lt_of_lt_of_eq (hPS N) (FP05From06.partition_eq σ L hL N (hES N))
  have hfin6 : ∀ N, fourierPartition σ L N (hE6 N) < ⊤ := fun N =>
    lt_of_eq_of_lt (FP05From06.partition_eq σ L hL N (hES N)).symm (hFS N)
  obtain ⟨-, hweakF, hsobF⟩ := hlim6 hE6 hpos6 hfin6 e he
  have hM1 : 1 ≤ P.support.sup id + 1 := Nat.le_add_left 1 _
  have hPM : ∀ j ∈ P.support, j ≤ P.support.sup id + 1 := fun j hj =>
    (Finset.le_sup (f := id) hj).trans (Nat.le_succ _)
  obtain ⟨ιM, hιcoef, -⟩ := hsobF (P.support.sup id + 1) hM1
  let Gs : HS → ℝ := fun x => polyChargeSobolev P L hL (P.support.sup id + 1) hM1 hPM (ιM x)
  have hGsc : Continuous Gs := (continuous_polyChargeSobolev P L hL _ hM1 hPM).comp ιM.continuous
  have hGsm : Measurable Gs := hGsc.measurable
  have hGsval : ∀ (x : HS) (u : SmoothPeriodic L), (∀ n, κ x n = smoothFourierCoefficients L u n) →
      Gs x = CP7FP05Probe.polynomialCharge P L u := by
    intro x u h
    have hι : ιM x = physicalSobolevEmbedding L hL (P.support.sup id + 1) u :=
      Subtype.ext (funext fun n => (hιcoef x n).trans (h n))
    show polyChargeSobolev P L hL (P.support.sup id + 1) hM1 hPM (ιM x) = _
    rw [hι, polyChargeSobolev_smooth]
    rfl
  have hGsae : ∀ᵐ x ∂Γ, Gs x = GP' (κ x) := by
    rw [← hKmap]
    refine (ae_map_iff hK.aemeasurable (measurableSet_eq_fun hGsm (hGPm.comp hκm))).2 ?_
    filter_upwards [hKcoef] with u h2
    show Gs (K u) = GP' (κ (K u))
    rw [hGsval (K u) u (fun n => congrFun h2 n), h2, hGPu u]
  have hμac : μ ≪ Γ := by
    rw [hμf]
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  have hGsμ : Gs =ᵐ[μ] GP' ∘ κ := hμac.ae_le hGsae
  have hem : ∀ N, Measurable (e N) := fun N =>
    measurable_of_coeff_eq (e N) _ (measurable_extZeroFun _) (he N)
  have hcoefF : ∀ N z, κ (e N z) = smoothFourierCoefficients L (CP7FP05Probe.fourierChart L hL N z) :=
    fun N z => funext fun n => (he N z n).trans (FourierChart.fourierChart_coeff L hL N z n).symm
  have hGsF : ∀ N z, Gs (e N z) = CP7FP05Probe.polynomialCharge P L (CP7FP05Probe.fourierChart L hL N z) :=
    fun N z => hGsval _ _ (fun n => congrFun (hcoefF N z) n)
  choose eG heG using fun Λ => (hΨe Λ).1
  have hemG : ∀ Λ, Measurable (fun z => Ψ (eG Λ z)) := fun Λ =>
    hΨm.comp (measurable_of_coeff_eq (eG Λ) _ (measurable_extZeroFun _) (heG Λ))
  have hcoefG : ∀ Λ z, κ (Ψ (eG Λ z)) = smoothFourierCoefficients L (finiteGapChart L hL Λ z) :=
    fun Λ z => funext fun n => (hΨe Λ).2 (eG Λ) (heG Λ) z n
  have hGsG : ∀ Λ z, Gs (Ψ (eG Λ z)) = CP7FP05Probe.polynomialCharge P L (finiteGapChart L hL Λ z) :=
    fun Λ z => hGsval _ _ (fun n => congrFun (hcoefG Λ z) n)
  let ρSF : ℕ → Measure HS := fun N =>
    Measure.map (e N) (fourierCoordinateMeasure σ L N (hE6 N) (hpos6 N) (hfin6 N))
  let ρSG : Finset ℤ → Measure HS := fun Λ => Measure.map (fun z => Ψ (eG Λ z))
    (finiteGapCoordinateMeasure σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ))
  -- pinned coefficient laws
  have hpinSF : ∀ N, (ρSF N).map κ =
      (CP7FP05Probe.fourierLaw σ L hL N (hES N) (hPS N) (hFS N)).map (smoothFourierCoefficients L) := fun N => by
    rw [fourierLaw_eq]
    exact pin_S _ (e N) (CP7FP05Probe.fourierChart L hL N) (hem N) (CP7FP05Probe.measurable_fourierChart L hL N)
      κ (smoothFourierCoefficients L) hκm hsm (fun z => hcoefF N z)
  have hpinSG : ∀ Λ, (ρSG Λ).map κ =
      (finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ)).map (smoothFourierCoefficients L) := fun Λ =>
    pin_S _ (fun z => Ψ (eG Λ z)) (finiteGapChart L hL Λ) (hemG Λ) (measurable_finiteGapChart L hL Λ)
      κ (smoothFourierCoefficients L) hκm hsm (fun z => hcoefG Λ z)
  have haeF : ∀ N, Gs =ᵐ[ρSF N] GP' ∘ κ := fun N => by
    refine (ae_map_iff (hem N).aemeasurable (measurableSet_eq_fun hGsm (hGPm.comp hκm))).2
      (ae_of_all _ fun z => ?_)
    show Gs (e N z) = GP' (κ (e N z))
    rw [hcoefF N z, hGPu, hGsF]
  have haeG : ∀ Λ, Gs =ᵐ[ρSG Λ] GP' ∘ κ := fun Λ => by
    refine (ae_map_iff (hemG Λ).aemeasurable (measurableSet_eq_fun hGsm (hGPm.comp hκm))).2
      (ae_of_all _ fun z => ?_)
    show Gs (Ψ (eG Λ z)) = GP' (κ (Ψ (eG Λ z)))
    rw [hcoefG Λ z, hGPu, hGsG]
  have hpinP : (μ.tilted (fun x => -Gs x)).map κ = μP.map (smoothFourierCoefficients L) := by
    rw [hμPt]
    exact pin_family μ κ hκm μS (smoothFourierCoefficients L) hsm hμmap Gs GP' hGPm hGsμ _ hGPu
  have hpinPF : ∀ N, ((ρSF N).tilted (fun x => -Gs x)).map κ =
      (CP7FP05Probe.fourierLaw (fun j => σ j + P j) L hL N (hEP N) (hPP N) (hFP N)).map
        (smoothFourierCoefficients L) := fun N => by
    rw [tF N]
    exact pin_family (ρSF N) κ hκm _ (smoothFourierCoefficients L) hsm (hpinSF N) Gs GP' hGPm (haeF N) _ hGPu
  have hpinPG : ∀ Λ, ((ρSG Λ).tilted (fun x => -Gs x)).map κ =
      (finiteGapLaw (fun j => σ j + P j) L hL Λ (hGP Λ) (hGPP Λ) (hGFP Λ)).map
        (smoothFourierCoefficients L) := fun Λ => by
    rw [tG Λ]
    exact pin_family (ρSG Λ) κ hκm _ (smoothFourierCoefficients L) hsm (hpinSG Λ) Gs GP' hGPm (haeG Λ) _ hGPu
  -- probability
  have hρSFp : ∀ N, IsProbabilityMeasure (ρSF N) := fun N => by
    haveI := hνSF N
    exact isProb_of_pin _ κ hκm _ (smoothFourierCoefficients L) (hpinSF N)
  have hρSGp : ∀ Λ, IsProbabilityMeasure (ρSG Λ) := fun Λ => by
    haveI := hνSG Λ
    exact isProb_of_pin _ κ hκm _ (smoothFourierCoefficients L) (hpinSG Λ)
  refine ⟨μ, μ.tilted (fun x => -Gs x), ρSF, fun N => (ρSF N).tilted (fun x => -Gs x), ρSG,
    fun Λ => (ρSG Λ).tilted (fun x => -Gs x), hμp, ?_, hμmap, hpinP, fun N => ⟨hρSFp N, ?_, hpinSF N, hpinPF N⟩,
    fun Λ => ⟨hρSGp Λ, ?_, hpinSG Λ, hpinPG Λ⟩, ?_⟩
  · haveI := hμPp
    exact isProb_of_pin _ κ hκm _ (smoothFourierCoefficients L) hpinP
  · haveI := hνPF N
    exact isProb_of_pin _ κ hκm _ (smoothFourierCoefficients L) (hpinPF N)
  · haveI := hνPG Λ
    exact isProb_of_pin _ κ hκm _ (smoothFourierCoefficients L) (hpinPG Λ)
  -- weak convergence
  intro H
  haveI := hμp
  haveI : ∀ N, IsProbabilityMeasure (ρSF N) := hρSFp
  haveI : ∀ Λ, IsProbabilityMeasure (ρSG Λ) := hρSGp
  obtain ⟨CF, hCF'⟩ := hCF
  obtain ⟨CG, hCG'⟩ := hCG
  have hφm : Measurable (fun x : HS => Real.exp (2 * |Gs x|)) :=
    Real.measurable_exp.comp (hGsm.abs.const_mul 2)
  have hψm : Measurable (fun u : SmoothPeriodic L => Real.exp (2 * |CP7FP05Probe.polynomialCharge P L u|)) :=
    Real.measurable_exp.comp ((measurable_polyCharge P L).abs.const_mul 2)
  have hdom : ∀ x : HS, 2 * |(fun y : HS => -Gs y) (id x)| ≤ 2 * |Gs x| := fun x => by
    simp only [id, abs_neg, le_refl]
  refine ⟨hweakF H, ?_, fun Λs hmono hexh => ?_⟩
  · -- tilted Fourier laws
    have hGn : ∀ N, Integrable (fun x : HS => Real.exp (2 * |Gs x|)) (ρSF N) := fun N =>
      ((transfer_exp (fourierCoordinateMeasure σ L N (hE6 N) (hpos6 N) (hfin6 N)) (e N)
        (CP7FP05Probe.fourierChart L hL N) (hem N) (CP7FP05Probe.measurable_fourierChart L hL N) _ _ hφm hψm
        (fun z => by simp only [hGsF N z])).1).2 (hwF N)
    have hbd : ∀ N, (∫ x, Real.exp (2 * |Gs x|) ∂ρSF N) ≤ max CF 0 := fun N => by
      have := (transfer_exp (fourierCoordinateMeasure σ L N (hE6 N) (hpos6 N) (hfin6 N)) (e N)
        (CP7FP05Probe.fourierChart L hL N) (hem N) (CP7FP05Probe.measurable_fourierChart L hL N) _ _ hφm hψm
        (fun z => by simp only [hGsF N z])).2
      exact (this.trans_le (hCF' N)).trans (le_max_left _ _)
    exact tendsto_tilted_bcf ρSF μ id measurable_id (fun H' => by simpa only [id] using hweakF H')
      (fun x => -Gs x) hGsc.neg (fun x => 2 * |Gs x|) hGn (max CF 0) (le_max_right _ _) hbd hdom H
  · have hweakG := (hlim4 Λs hmono hexh (fun k => hGS (Λs k)) (fun k => hGPS (Λs k)) (fun k => hGFS (Λs k))
      (fun k => eG (Λs k)) (fun k => heG (Λs k))).2
    refine ⟨hweakG H, ?_⟩
    have hGn : ∀ k, Integrable (fun x : HS => Real.exp (2 * |Gs x|)) (ρSG (Λs k)) := fun k =>
      ((transfer_exp (finiteGapCoordinateMeasure σ L hL (Λs k) (hGS (Λs k)) (hGPS (Λs k)) (hGFS (Λs k)))
        (fun z => Ψ (eG (Λs k) z)) (finiteGapChart L hL (Λs k)) (hemG (Λs k))
        (measurable_finiteGapChart L hL (Λs k)) _ _ hφm hψm
        (fun z => by simp only [hGsG (Λs k) z])).1).2 (hwG (Λs k))
    have hbd : ∀ k, (∫ x, Real.exp (2 * |Gs x|) ∂ρSG (Λs k)) ≤ max CG 0 := fun k => by
      have := (transfer_exp (finiteGapCoordinateMeasure σ L hL (Λs k) (hGS (Λs k)) (hGPS (Λs k)) (hGFS (Λs k)))
        (fun z => Ψ (eG (Λs k) z)) (finiteGapChart L hL (Λs k)) (hemG (Λs k))
        (measurable_finiteGapChart L hL (Λs k)) _ _ hφm hψm
        (fun z => by simp only [hGsG (Λs k) z])).2
      exact (this.trans_le (hCG' (Λs k))).trans (le_max_left _ _)
    exact tendsto_tilted_bcf (fun k => ρSG (Λs k)) μ id measurable_id
      (fun H' => by simpa only [id] using hweakG H')
      (fun x => -Gs x) hGsc.neg (fun x => 2 * |Gs x|) hGn (max CG 0) (le_max_right _ _) hbd hdom H

end NlsGge.Signed.Periodic.FP05Root

namespace NlsGge.Signed.Periodic.FP05Root1121
open NlsGge.Signed.Periodic.FP05Root
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FixedChargeRoot NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe
  NlsGge.Signed.Periodic.FiniteGap NlsGge.Signed.Periodic.FiniteTiltsFP05

/-- `thm:FP-05`, CONDITIONAL on the complete approved FP-04, FP-06 and FP-11 propositions (nothing else).
Identical to r76 `FP05_of_FP04_FP06` except that `hFP11` is an explicit binder instead of being derived
by `FixedChargeRoot.fixed_charge_reference_reserve_of_FP04_FP06`. -/
theorem FP05_of_FP04_FP06_FP11 (hFP04 : FP04Statement) (hFP06 : FP06Statement) (hFP11 : FP11Statement) :
    FP05Statement := by
  intro p b hp hb σ hσ L hL P
  intro S hS β γF γ G
  have inst : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) := ⟨hS⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨hES, hPS, hFS, hEP, hPP, hFP, hGS, hGPS, hGFS, hGP, hGPP, hGFP, hrest⟩ :=
    finite_polynomial_tilt_partial_of_FP11 hFP11 p b hp hb σ hσ L hL P
  refine ⟨hES, hPS, hFS, hEP, hPP, hFP, hGS, hGPS, hGFS, hGP, hGPP, hGFP, ?_⟩
  intro νSF νPF νSG νPG ZSF ZPF ZSG ZPG
  obtain ⟨μS, μP, hμSp, hμPp, hνF, hνG, hiμ, hM, hμP, hconv, hratioF, hratioG, hUI⟩ := hrest
  -- the reference likelihood (lemma A at one fixed weighted order)
  obtain ⟨s0, hs01, hs02⟩ := exists_between (show (1 / 2 : ℝ) < 1 - 1 / p by
    have : 1 / p < 1 / 2 := (div_lt_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    linarith)
  obtain ⟨Γ0, μ0, Z0, f0, Ψ0, hcd0, fS, ZS, hZS, hfSm, hpos, hfSint, hZeq, hlint, hL1, hZSF, -, -, μ', hμ'eq,
    hμ'p, hμ'weak⟩ := lemma_A hFP04 hFP06 p b hp hb σ hσ L hL s0 hs01 hs02 hES hPS hFS
  subst hZeq
  set ZS : ℝ := ∫ x, fS x ∂fourierCoordinateLaw (evenSeries σ) L with hZSdef
  -- the Fourier canonical limit is the density law
  have hμSeq : μS = μ' :=
    NlsGge.Signed.Periodic.ReferenceIndependence.measure_eq_of_physicalH1_test_limits L hL
      (fun N H => ∫ u, H (physicalSobolevEmbedding L hL 1 u)
        ∂(CP7FP05Probe.fourierLaw σ L hL N (hES N) (hPS N) (hFS N)))
      (fun H => (hconv 1 H).1) hμ'weak
  have hμS : μS = (ENNReal.ofReal ZS)⁻¹ • γ.withDensity
      (fun u => ENNReal.ofReal (fS (smoothFourierCoefficients L u))) := hμSeq.trans hμ'eq
  -- finite tilt identities
  have tF : ∀ N, CP7FP05Probe.fourierLaw (fun j => σ j + P j) L hL N (hEP N) (hPP N) (hFP N) =
      (CP7FP05Probe.fourierLaw σ L hL N (hES N) (hPS N) (hFS N)).tilted
        (fun u => -CP7FP05Probe.polynomialCharge P L u) := fun N =>
    (FiniteTilts.fourier_canonical_tilt σ P L hL N (hES N) (hEP N) (hPS N) (hFS N) (hPP N) (hFP N)).2.2.2.2.2
  have tG : ∀ Λ, finiteGapLaw (fun j => σ j + P j) L hL Λ (hGP Λ) (hGPP Λ) (hGFP Λ) =
      (finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ)).tilted
        (fun u => -CP7FP05Probe.polynomialCharge P L u) := fun Λ =>
    (FiniteTilts.finiteGap_canonical_tilt σ P L hL Λ (hGS Λ) (hGP Λ) (hGPS Λ) (hGFS Λ) (hGPP Λ) (hGFP Λ)).2.2.2.2.2
  have hμPt : μP = μS.tilted (fun u => -CP7FP05Probe.polynomialCharge P L u) :=
    hμP.trans (FiniteTilts.tilted_eq_normalized μS _ hiμ).symm
  -- the product likelihood (lemma B)
  obtain ⟨fP, hfPm, hfPpos, hfPint, hae, hfPI, hμPmap, hlikP, hL1P, hZPF⟩ :=
    lemma_B p b hp hb σ hσ L hL P hS hES hPS hFS hEP hFP fS ZS hZS hfSm hpos hfSint hlint hL1 hZSF μS μP hμPp
      hμS hM hμP hratioF
  -- finite-gap normalizers (lemma N)
  have hN := lemma_N hFP04 hFP06 p b hp hb σ hσ L hL P hES hPS hFS hGS hGPS hGFS hGP ZS
    (∫ u, Real.exp (-CP7FP05Probe.polynomialCharge P L u) ∂μS) hZSF hratioG
  -- uniform integrability at q = 2 for the weighted tilting
  obtain ⟨hwμ, hwF, hwG, ⟨CC, -, hCF, hCG⟩, -⟩ := hUI 2 two_pos
  refine ⟨μS, μP, fS, fP, hμSp, hμPp, hνF, hνG, hfSm, hfPm, hpos.and hfPpos, hfSint, hfPint, ?_⟩
  refine ⟨hZS, hiμ, hM, hμS, hμP, hae, hfPI, hμPmap, fun N => ⟨hlint N, hlikP N⟩, hL1, hL1P, hZSF, hZPF,
    fun Λs hm hex => hN Λs hm hex, hconv, ?_, hUI⟩
  intro s hs1 hs2
  exact lemma_W hFP04 hFP06 p b hp hb σ hσ L hL P hES hPS hFS hEP hPP hFP hGS hGPS hGFS hGP hGPP hGFP s hs1 hs2
    fS _ hfSm hfSint rfl hlint hL1 μS μP hμPp hμS hμPt (fun N => (hνF N).1) (fun N => (hνF N).2)
    (fun Λ => (hνG Λ).1) (fun Λ => (hνG Λ).2) tF tG hwF ⟨CC, hCF⟩ hwG ⟨CC, hCG⟩

end NlsGge.Signed.Periodic.FP05Root1121


/-!
theorem `finite_polynomial_tilt`, lines 96-206, body VERBATIM (mechanically extracted; only the probe proof hole after `:=` replaced by a term), with the three
hypotheses prefixed. The `CP7FP05Probe` definitions are those of the built `IdentificationFP05Statement` (byte-identical to the
approved file lines 1-90 modulo the module doc comment). -/
namespace NlsGge.Signed.Periodic
open CP7FP05Probe

/-- thm:FP-05, approved type, CONDITIONAL on the complete approved FP-04, FP-06 and FP-11 propositions. -/
theorem finite_polynomial_tilt_of_FP04_FP06_FP11_explicit
    (hFP04 : FixedChargeRoot.FP04Statement) (hFP06 : FixedChargeRoot.FP06Statement) (hFP11 : FP11Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) :
    let S : ℝ → ℝ := evenSeries σ
    let hS : ∀ r : ℝ, 0 < S r := IsConvexReference.evenSeries_pos (by linarith) hσ
    letI : Fact (∀ r : ℝ, 0 < S r) := ⟨hS⟩
    let β : ℕ → ℝ := fun j => σ j + P j
    let γF : Measure (ℤ → ℂ) := fourierCoordinateLaw S L
    let γ : Measure (SmoothPeriodic L) := physicalGaussianLaw p b hp hb σ hσ L hL
    let G : SmoothPeriodic L → ℝ := polynomialCharge P L
    ∃ (hES : ∀ N : ℕ, FourierEnergySummable σ L hL N)
      (hPS : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hES N))
      (hFS : ∀ N : ℕ, fourierPartition σ L hL N (hES N) < ⊤)
      (hEP : ∀ N : ℕ, FourierEnergySummable β L hL N)
      (hPP : ∀ N : ℕ, 0 < fourierPartition β L hL N (hEP N))
      (hFP : ∀ N : ℕ, fourierPartition β L hL N (hEP N) < ⊤)
      (hGS : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hGPS : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hGS Λ))
      (hGFS : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hGS Λ) < ⊤)
      (hGP : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable β L hL Λ)
      (hGPP : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition β L hL Λ (hGP Λ))
      (hGFP : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition β L hL Λ (hGP Λ) < ⊤),
    let νSF := fun N => fourierLaw σ L hL N (hES N) (hPS N) (hFS N)
    let νPF := fun N => fourierLaw β L hL N (hEP N) (hPP N) (hFP N)
    let νSG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ)
    let νPG := fun Λ => FiniteGap.finiteGapLaw β L hL Λ (hGP Λ) (hGPP Λ) (hGFP Λ)
    let ZSF := fun N => (fourierPartition σ L hL N (hES N)).toReal /
      freePartition S hS L hL (modes N)
    let ZPF := fun N => (fourierPartition β L hL N (hEP N)).toReal /
      freePartition S hS L hL (modes N)
    let ZSG := fun Λ => (FiniteGap.finiteGapPartition σ L hL Λ (hGS Λ)).toReal /
      freePartition S hS L hL Λ
    let ZPG := fun Λ => (FiniteGap.finiteGapPartition β L hL Λ (hGP Λ)).toReal /
      freePartition S hS L hL Λ
    ∃ (μS μP : Measure (SmoothPeriodic L)) (fS fP : (ℤ → ℂ) → ℝ),
      IsProbabilityMeasure μS ∧ IsProbabilityMeasure μP ∧
      (∀ N, IsProbabilityMeasure (νSF N) ∧ IsProbabilityMeasure (νPF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νSG Λ) ∧ IsProbabilityMeasure (νPG Λ)) ∧
      Measurable fS ∧ Measurable fP ∧
      (∀ᵐ x ∂γF, 0 < fS x ∧ 0 < fP x) ∧
      Integrable fS γF ∧ Integrable fP γF ∧
      let ZS : ℝ := ∫ x, fS x ∂γF
      let M : ℝ := ∫ u, Real.exp (-G u) ∂μS
      0 < ZS ∧ Integrable (fun u => Real.exp (-G u)) μS ∧ 0 < M ∧
      μS = (ENNReal.ofReal ZS)⁻¹ •
        γ.withDensity (fun u => ENNReal.ofReal (fS (smoothFourierCoefficients L u))) ∧
      μP = (ENNReal.ofReal M)⁻¹ •
        μS.withDensity (fun u => ENNReal.ofReal (Real.exp (-G u))) ∧
      -- This ae identity on actual fields defines the product density on the Gaussian
      -- coordinate law without inventing inverse Fourier behavior off its source domain.
      (∀ᵐ u ∂γ, fP (smoothFourierCoefficients L u) =
        Real.exp (-G u) * fS (smoothFourierCoefficients L u)) ∧
      (∫ x, fP x ∂γF) = ZS * M ∧
      μP.map (smoothFourierCoefficients L) = (ENNReal.ofReal (ZS * M))⁻¹ •
        γF.withDensity (fun x => ENNReal.ofReal (fP x)) ∧
      (∀ N, Integrable (likelihood σ σ L hL N (hES N)) γF ∧
        Integrable (likelihood β σ L hL N (hEP N)) γF) ∧
      Tendsto (fun N => ∫ x, |likelihood σ σ L hL N (hES N) x - fS x| ∂γF)
        atTop (𝓝 0) ∧
      Tendsto (fun N => ∫ x, |likelihood β σ L hL N (hEP N) x - fP x| ∂γF)
        atTop (𝓝 0) ∧
      Tendsto ZSF atTop (𝓝 ZS) ∧ Tendsto ZPF atTop (𝓝 (ZS * M)) ∧
      (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
        Tendsto (fun k => ZSG (Λs k)) atTop (𝓝 ZS) ∧
        Tendsto (fun k => ZPG (Λs k)) atTop (𝓝 (ZS * M))) ∧
      -- All fixed Sobolev orders, with the genuine embedding of smooth fields.
      (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νSF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μS)) ∧
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νPF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μP)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νSG (Λs k))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μS)) ∧
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νPG (Λs k))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μP))) ∧
      -- Weighted laws live on the actual weighted space, and every pushforward is pinned.
      (∀ s : ℝ, 1 / 2 < s → s < 1 - 1 / p →
        ∃ (ρS ρP : Measure (GaussianHilbert S L s))
          (ρSF ρPF : ℕ → Measure (GaussianHilbert S L s))
          (ρSG ρPG : Finset ℤ → Measure (GaussianHilbert S L s)),
          IsProbabilityMeasure ρS ∧ IsProbabilityMeasure ρP ∧
          ρS.map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
            μS.map (smoothFourierCoefficients L) ∧
          ρP.map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
            μP.map (smoothFourierCoefficients L) ∧
          (∀ N, IsProbabilityMeasure (ρSF N) ∧ IsProbabilityMeasure (ρPF N) ∧
            (ρSF N).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νSF N).map (smoothFourierCoefficients L) ∧
            (ρPF N).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νPF N).map (smoothFourierCoefficients L)) ∧
          (∀ Λ, IsProbabilityMeasure (ρSG Λ) ∧ IsProbabilityMeasure (ρPG Λ) ∧
            (ρSG Λ).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νSG Λ).map (smoothFourierCoefficients L) ∧
            (ρPG Λ).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νPG Λ).map (smoothFourierCoefficients L)) ∧
          ∀ H : BoundedContinuousFunction (GaussianHilbert S L s) ℝ,
            Tendsto (fun N => ∫ x, H x ∂ρSF N) atTop (𝓝 (∫ x, H x ∂ρS)) ∧
            Tendsto (fun N => ∫ x, H x ∂ρPF N) atTop (𝓝 (∫ x, H x ∂ρP)) ∧
            ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
              Tendsto (fun k => ∫ x, H x ∂ρSG (Λs k)) atTop (𝓝 (∫ x, H x ∂ρS)) ∧
              Tendsto (fun k => ∫ x, H x ∂ρPG (Λs k)) atTop (𝓝 (∫ x, H x ∂ρP))) ∧
      -- UI is a tail-integral statement because the reference measures vary with cutoff.
      (∀ q : ℝ, 0 < q →
        let w : SmoothPeriodic L → ℝ := fun u => Real.exp (q * |G u|)
        Integrable w μS ∧
        (∀ N, Integrable w (νSF N)) ∧ (∀ Λ, Integrable w (νSG Λ)) ∧
        (∃ C : ℝ, (∫ u, w u ∂μS) ≤ C ∧
          (∀ N, (∫ u, w u ∂νSF N) ≤ C) ∧ (∀ Λ, (∫ u, w u ∂νSG Λ) ≤ C)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
          (∀ N, (∫ u in {u | R < w u}, w u ∂νSF N) ≤ ε) ∧
          (∀ Λ, (∫ u in {u | R < w u}, w u ∂νSG Λ) ≤ ε))) :=
  FP05Root1121.FP05_of_FP04_FP06_FP11 hFP04 hFP06 hFP11 p b hp hb σ hσ L hL P

/-- rfl pin: the explicit approved-text theorem has type `FP04Statement → FP06Statement → FP11Statement → FP05Statement`. -/
theorem finite_polynomial_tilt_of_FP04_FP06_FP11_type_pin :
    type_of% @finite_polynomial_tilt_of_FP04_FP06_FP11_explicit =
      (FixedChargeRoot.FP04Statement → FixedChargeRoot.FP06Statement → FP11Statement → FP05Statement) := rfl

/-- rfl pin of the root theorem's type. -/
theorem FP05_of_FP04_FP06_FP11_type_pin :
    type_of% @FP05Root1121.FP05_of_FP04_FP06_FP11 =
      (FixedChargeRoot.FP04Statement → FixedChargeRoot.FP06Statement → FP11Statement → FP05Statement) := rfl

end NlsGge.Signed.Periodic

#check @NlsGge.Signed.Periodic.FP05Root1121.FP05_of_FP04_FP06_FP11
#check @NlsGge.Signed.Periodic.finite_polynomial_tilt_of_FP04_FP06_FP11_explicit
#print axioms NlsGge.Signed.Periodic.FP05Root1121.FP05_of_FP04_FP06_FP11
#print axioms NlsGge.Signed.Periodic.finite_polynomial_tilt_of_FP04_FP06_FP11_explicit
#print axioms NlsGge.Signed.Periodic.finite_polynomial_tilt_of_FP04_FP06_FP11_type_pin
#print axioms NlsGge.Signed.Periodic.FP05_of_FP04_FP06_FP11_type_pin
end
