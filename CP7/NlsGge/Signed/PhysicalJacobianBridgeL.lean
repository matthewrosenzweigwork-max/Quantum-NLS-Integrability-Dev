import NlsGge.Signed.PeriodTransportGaussian
import NlsGge.Signed.PhysicalPeriodSymbols
import NlsGge.Signed.PeriodicGaussian
import NlsGge.ThirdConsultation.G6.BirkhoffBasic
import NlsGge.Probability.RamerJacobiDivergence
import NlsGge.Probability.CameronMartin
import NlsGge.Analysis.RegularizedDeterminant.Det2Product
import NlsGge.Probability.FourierCameronMartin
import NlsGge.ThirdConsultation.PDE.BirkhoffRaw
import NlsGge.InfiniteVolume.Fields.Weighted

/-! FP-06 item (a): the exact period-ONE physical Gaussian-Jacobian bridge as the named Prop `PhysicalJacobianBridgeOne`

the period-`L` density-level consumer Prop `PhysicalJacobianBridgeL` (conventions in its docstring) and
`physicalJacobianBridgeL_of_one : PhysicalJacobianBridgeOne → PhysicalJacobianBridgeL` (static2). -/
set_option autoImplicit false
noncomputable section


section PhysicalBridges
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

-- Completeness is proved from the admitted closed-subspace definition (verbatim body of `cmComplete` in IN-GAUSSIAN-JACOBIAN/statement.lean, renamed because RamerJacobi* modules already export a constant `cmComplete`).
local instance cmCompleteStaticA
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ] :
    CompleteSpace (NlsGge.Probability.CameronMartinSpace γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (NlsGge.Probability.gaussianDualToL2 γ))).topologicalClosure
  infer_instance

namespace NlsGge.Signed.Periodic
open NlsGge.Probability NlsGge.Analysis.RegularizedDeterminant
open GaussianJacobianProbe NlsGge.GKDefinitionDesign

/-- The PERIOD-ONE physical Gaussian-Jacobian bridge `gaussian_jacobian_bridge_physical`

Body VERBATIM; the explicit theorem binders are turned into `∀`.  NOT proved here (it depends on IN-BIRKHOFF objects). -/
def PhysicalJacobianBridgeOne : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : NlsGge.Signed.IsConvexReference p b σ)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hsUpper : s < 1 - 1 / p),

    letI : Fact (∀ ξ, 0 < NlsGge.Signed.evenSeries σ ξ) :=
      ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    ∀ (Γ : Measure (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s))
      [IsProbabilityMeasure Γ]
      (hΓ : Γ.map (cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s) =
        NlsGge.Measure.countableComplexGaussian
          (fun n => NlsGge.Signed.evenSeries σ (cmPhysicalFrequency 1 n))),
    let hG : IsGaussian Γ :=
      (physicalFourierGaussian_isGaussian_centered
        (NlsGge.Signed.evenSeries σ) 1 s Γ hΓ (by norm_num) hs).1
    letI : IsGaussian Γ := hG
    letI : CompleteSpace (@CameronMartinSpace (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) _ _ _ _ Γ hG) :=
      @cmCompleteStaticA (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) _ _ _ _ _ _ Γ hG
    ∃ T : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s ≃ₜ
        CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s,
      -- Exact Phi F^-1 and F Phi^-1, on every point of the genuine carrier.
      (∀ x, ∃ u : NlsGge.Pilot.PhysicalL2,
        NlsGge.Birkhoff.fourierSeq38 u = cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s x ∧
        cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s (T x) =
          (physicalBirkhoff u : ℤ → ℂ) ∧
        cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s (T.symm x) =
          NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff
            (NlsGge.Pilot.reflectedFourierL2 u))) ∧
      ∃ K Kinv : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s → (@CameronMartinSpace (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) _ _ _ _ Γ hG),
        (∀ x, T x = x + (@cameronMartinInclusion (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) _ _ _ _ _ _ Γ hG) (K x)) ∧
        (∀ x, T.symm x = x + (@cameronMartinInclusion (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) _ _ _ _ _ _ Γ hG) (Kinv x)) ∧
        AnalyticOnNhd ℝ K Set.univ ∧ AnalyticOnNhd ℝ Kinv Set.univ ∧
        ∃ D : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s →
            HilbertSchmidt ((@CameronMartinSpace (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) _ _ _ _ Γ hG)) ((@CameronMartinSpace (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) _ _ _ _ Γ hG)),
          (∀ x, HilbertSchmidt.toCLM (D x) = (fderiv ℝ K x).comp ((@cameronMartinInclusion (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) _ _ _ _ _ _ Γ hG))) ∧
          (∀ x, HasFDerivAt
            (fun h : (@CameronMartinSpace (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) _ _ _ _ Γ hG) => K (x + (@cameronMartinInclusion (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) _ _ _ _ _ _ Γ hG) h))
            (HilbertSchmidt.toCLM (D x)) 0) ∧ Continuous D ∧
          (∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))) ∧
          ∃ d : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s → ℝ,
            @RamerJacobiProbe.LocalGaussianDivergence (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) _ _ _ _ _ _ Γ hG K D Set.univ d ∧
            let J := fun x => |det2 (D x)| *
              Real.exp (-d x - (@cameronMartinNormSq (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) _ _ _ _ Γ hG) (K x) / 2)
            Γ.map T.symm = Γ.withDensity (fun x => ENNReal.ofReal (J x)) ∧
            (∀ᵐ x ∂Γ, 0 < J x) ∧ Integrable J Γ ∧ (∫ x, J x ∂Γ) = 1 ∧
            TendstoInMeasure Γ
              (finiteDensity (fun n => NlsGge.Signed.evenSeries σ (cmPhysicalFrequency 1 n))
                (cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s) T
                (fun N => NlsGge.Pilot.weightedRealProjectionContinuous
                  (cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) 1 s)
                  (NlsGge.Pilot.symmetricModes N))) atTop J


/-- The PERIOD-`L` physical Gaussian-Jacobian bridge consumed by FP-06 (density level).
Conventions (spec IN-PHYSICAL-PERIOD, `v(y)=L u(Ly)`, `v̂_n = √L û_n`, `S_L(r) = L⁻¹ S(r/L)`):
* the carrier is `X_L = CMPhysicalAmbient S L s`, `S = evenSeries σ`, with `coeff_L = cmPhysicalCoefficients S L s` the PHYSICAL
  orthonormal Fourier coefficients of period `L`, frequencies `2πn/L` (`cmPhysicalFrequency L`), Gaussian rates `S(2πn/L)`;
* the unit-class sequence is `√L · coeff_L x` (so `Φ` and `Φ⁻¹` act on `√L · coeff` and the result is divided by `√L`);
* NO reflection is built in: `coeff_L(T⁻¹ x) = L^{-1/2} · fourierSeq38(Φ⁻¹(reflectedFourierL2 u))`, as at period 1 (the minus
  reflection `n ↦ -z(-n)` of FP-06's `Ψ` is a separate conjugacy, item (b));
* `J` is a measurable representative of the Jacobian density; the Cameron--Martin data (`K, D, d`) of the period-one statement are
  internal to the Ramer step and are not transported (FP-06 consumes only the density-level conclusions below);
* `finiteDensity` uses the rates `q_n = S(2πn/L)`, the period-`L` coefficients and the period-`L` coordinate projections. -/
def PhysicalJacobianBridgeL : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : NlsGge.Signed.IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hsUpper : s < 1 - 1 / p),
    letI : Fact (∀ ξ, 0 < NlsGge.Signed.evenSeries σ ξ) :=
      ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    ∀ (Γ : Measure (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) L s))
      [IsProbabilityMeasure Γ]
      (hΓ : Γ.map (cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s) =
        NlsGge.Measure.countableComplexGaussian
          (fun n => NlsGge.Signed.evenSeries σ (cmPhysicalFrequency L n))),
    ∃ (T : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) L s ≃ₜ
        CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) L s)
      (J : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) L s → ℝ),
      (∀ x, ∃ u : NlsGge.Pilot.PhysicalL2,
        NlsGge.Birkhoff.fourierSeq38 u =
          (fun n => (Real.sqrt L : ℂ) * cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s x n) ∧
        cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (T x) =
          (fun n => (Real.sqrt L : ℂ)⁻¹ * (physicalBirkhoff u : ℤ → ℂ) n) ∧
        cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (T.symm x) =
          (fun n => (Real.sqrt L : ℂ)⁻¹ * NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff
            (NlsGge.Pilot.reflectedFourierL2 u)) n)) ∧
      Measurable J ∧
      Γ.map T.symm = Γ.withDensity (fun x => ENNReal.ofReal (J x)) ∧
      (∀ᵐ x ∂Γ, 0 < J x) ∧ Integrable J Γ ∧ (∫ x, J x ∂Γ) = 1 ∧
      TendstoInMeasure Γ
        (finiteDensity (fun n => NlsGge.Signed.evenSeries σ (cmPhysicalFrequency L n))
          (cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s) T
          (fun N => NlsGge.Pilot.weightedRealProjectionContinuous
            (cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) L s)
            (NlsGge.Pilot.symmetricModes N))) atTop J

open NlsGge.Signed.Periodic.PeriodTransport in
/-- **Period transport**: the period-one physical bridge implies the period-`L` density-level bridge, for every `L > 0`. -/
theorem physicalJacobianBridgeL_of_one (h1 : PhysicalJacobianBridgeOne) : PhysicalJacobianBridgeL := by
  intro p b hp hb σ hσ L hL s hs hsU
  intro Γ hΓp hΓ
  have hp0 : 0 < p := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hσc := hσ
  obtain ⟨B, η, hσW⟩ := hσc
  obtain ⟨-, hσ'W, hfreq⟩ := convexReference_physical_period L hL p b hp hb σ B η hσW
  have hσ'c : NlsGge.Signed.IsConvexReference p (b / L) (CP7PhysicalPeriodProbe.scaledCoefficients L σ) :=
    ⟨B / L, η / L, hσ'W⟩
  have hb' : 0 < b / L := div_pos hb hL
  have F : Fact (∀ ξ, 0 < NlsGge.Signed.evenSeries σ ξ) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos (by linarith) hσ⟩
  have F' : Fact (∀ ξ, 0 < NlsGge.Signed.evenSeries (CP7PhysicalPeriodProbe.scaledCoefficients L σ) ξ) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos (by linarith) hσ'c⟩
  set S := NlsGge.Signed.evenSeries σ with hSdef
  set S' := NlsGge.Signed.evenSeries (CP7PhysicalPeriodProbe.scaledCoefficients L σ) with hS'def
  have hSpos : ∀ ξ, 0 < S ξ := F.out
  have hq : ∀ n : ℤ, L * S' (cmPhysicalFrequency 1 n) = S (cmPhysicalFrequency L n) := hfreq
  have hc : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hC1 : 0 ≤ L⁻¹ * (max 1 ((L⁻¹) ^ 2)) ^ s := by positivity
  have hC2 : 0 ≤ L * (max 1 (L ^ 2)) ^ s := by positivity
  have hw1 := weight_cmp_one S S' L s hL hs0 hSpos hq
  have hw2 := weight_cmp_two S S' L s hL hs0 hSpos hq
  let Θ : NlsGge.Pilot.WeightedRealHilbert (cmPhysicalAmbientWeight S L s) ≃L[ℝ]
      NlsGge.Pilot.WeightedRealHilbert (cmPhysicalAmbientWeight S' 1 s) :=
    scaleEquiv (cmPhysicalAmbientWeight S L s) (cmPhysicalAmbientWeight S' 1 s) (Real.sqrt L)
      (L⁻¹ * (max 1 ((L⁻¹) ^ 2)) ^ s) (L * (max 1 (L ^ 2)) ^ s) hc hC1 hC2 hw1 hw2
  have hΘc : ∀ (x : NlsGge.Pilot.WeightedRealHilbert (cmPhysicalAmbientWeight S L s)) (n : ℤ),
      cmPhysicalCoefficients S' 1 s (Θ x) n = (Real.sqrt L : ℂ) * cmPhysicalCoefficients S L s x n := fun x n => rfl
  have hΘsc : ∀ (y : NlsGge.Pilot.WeightedRealHilbert (cmPhysicalAmbientWeight S' 1 s)) (n : ℤ),
      cmPhysicalCoefficients S L s (Θ.symm y) n = (Real.sqrt L : ℂ)⁻¹ * cmPhysicalCoefficients S' 1 s y n :=
    fun y n => by
      have : cmPhysicalCoefficients S L s (Θ.symm y) n =
          (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * cmPhysicalCoefficients S' 1 s y n := rfl
      rw [this]; push_cast; rfl
  -- the pushed-forward Gaussian is the period-one reference Gaussian
  have hΘm : Measurable Θ := Θ.continuous.measurable
  have hmc : Measurable (cmPhysicalCoefficients S L s) :=
    (measurableEmbedding_cmPhysicalCoefficients S L s).measurable
  have hmc1 : Measurable (cmPhysicalCoefficients S' 1 s) :=
    (measurableEmbedding_cmPhysicalCoefficients S' 1 s).measurable
  have hΓ1 : (Γ.map Θ).map (cmPhysicalCoefficients S' 1 s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S' (cmPhysicalFrequency 1 n)) := by
    rw [Measure.map_map hmc1 hΘm]
    have hcomp : (cmPhysicalCoefficients S' 1 s ∘ Θ) =
        scaleSeq (fun _ => Real.sqrt L) ∘ cmPhysicalCoefficients S L s := rfl
    rw [hcomp, ← Measure.map_map (measurable_scaleSeq _) hmc, hΓ]
    refine map_scaleSeq_countableComplexGaussian _ _ _ (fun n => hSpos _) (fun _ => hc.ne') (fun n => ?_)
    have h := hq n
    change L * S' (cmPhysicalFrequency 1 n) = evenSeries σ (cmPhysicalFrequency L n) at h
    rw [Real.sq_sqrt hL.le, eq_div_iff hL.ne']
    linarith
  haveI : IsProbabilityMeasure (Γ.map Θ) := inferInstance
  obtain ⟨T1, hφ1, K, Kinv, hT, hTinv, hKa, hKia, D, hD1, hD2, hD3, hD4, d, hLGD, hrest⟩ :=
    h1 p (b / L) hp hb' _ hσ'c s hs hsU (Γ.map Θ) hΓ1
  obtain ⟨hmap, hpos, hint, hI, hconv⟩ := hrest
  obtain ⟨J', hJm, hmapL, hposL, hintL, hIL, hconvL⟩ := transport_density Θ Γ T1 _ _ hmap hpos hint hI hconv
  refine ⟨conj Θ T1, J', ?_, hJm, hmapL, hposL, hintL, hIL, ?_⟩
  · intro x
    obtain ⟨u, hu1, hu2, hu3⟩ := hφ1 (Θ x)
    refine ⟨u, ?_, ?_, ?_⟩
    · rw [hu1]; rfl
    · funext n
      change cmPhysicalCoefficients S L s (Θ.symm (T1 (Θ x))) n = _
      rw [hΘsc, hu2]
    · funext n
      change cmPhysicalCoefficients S L s (Θ.symm (T1.symm (Θ x))) n = _
      rw [hΘsc, hu3]
  · have hP : ∀ N (x : NlsGge.Pilot.WeightedRealHilbert (cmPhysicalAmbientWeight S L s)),
        Θ (NlsGge.Pilot.weightedRealProjectionContinuous (cmPhysicalAmbientWeight S L s)
          (NlsGge.Pilot.symmetricModes N) x) =
        NlsGge.Pilot.weightedRealProjectionContinuous (cmPhysicalAmbientWeight S' 1 s)
          (NlsGge.Pilot.symmetricModes N) (Θ x) :=
      fun N x => scaleFwd_proj _ _ _ _ _ hw1 _ x
    refine TendstoInMeasure.congr' (Eventually.of_forall fun N => Eventually.of_forall fun x => ?_)
      EventuallyEq.rfl hconvL
    exact (finiteDensity_conj Θ T1 _ _ hP _ _ L (fun n => (hq n).symm) hL _ _ hΘc N x).symm

end NlsGge.Signed.Periodic
end PhysicalBridges
