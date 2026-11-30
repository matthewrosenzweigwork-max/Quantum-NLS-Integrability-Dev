import NlsGge.Measure.ActualCountableGaussianFiniteRestriction
import NlsGge.Signed.Convexification
import NlsGge.Signed.ScalarRemainderTails
import NlsGge.Signed.ScalarLikelihoodFP09Limits
import NlsGge.Signed.IdentificationNormalizers
import NlsGge.Signed.IdentificationFP05Clauses
import NlsGge.Signed.FourierPartitionBoundPlane

/-! Conditional DEF-MASS-ANCHOR supporting results. FP13Statement is exactly
FP-13's approved type; certification of its compiled witness remains gated on
IN-BIRKHOFF and IN-SCHUR-BOUNDS. No root imports this module. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP09Probe
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
open scoped ENNReal
namespace NlsGge.Pressure.MassAnchorConditional

def FP13Statement : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L),
    -- (i) `sup_N Z^F_{S;S,L,N} < ∞` (with the finite-energy domain realized for every `N`)
    (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable σ L N, rawCanonical σ L N hE < ⊤ ∧
        relativeFourierPartition σ σ L N hE ≤ C) ∧
    -- (ii) the same after decreasing any one reference coefficient by `ε ω_k`, `0 < ε ≤ η/2`: bound for the
    --      decreased reference against its own Gaussian, and against the ORIGINAL reference's Gaussian
    (∀ (k : ℕ) (B η : ℝ), IsConvexReferenceWith p b σ B η → ∀ ε : ℝ, 0 < ε → ε ≤ η / 2 →
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) (decreaseCoeff p b σ k ε) L N hE ≤ C) ∧
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) σ L N hE ≤ C))

/-- The actual nonlinear scalar has a Borel exponential version, strictly
positive everywhere and with strictly positive extended Gaussian integral.
Finiteness of that integral is deliberately not asserted. -/
theorem borel_exponential_positive
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    let w := convexSobolevWeight (lt_trans two_pos hp) hσ s
    let hV := (ScalarLikelihood.weighted_scalar_domain hp hb σ hσ L hL s hs1 hs2).choose
    let γ := physicalGaussianLaw p b hp hb σ hσ L hL
    ∃ f : SmoothPeriodic L → ℝ,
      Measurable f ∧ (∀ u, 0 < f u) ∧
      (∀ᵐ u ∂γ, ∃ c : WeightedCircle w L,
        smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL c = u ∧
        f u = Real.exp (-scalarOnDomain w L σ hV c)) ∧
      0 < ∫⁻ u, ENNReal.ofReal (f u) ∂γ := by
  dsimp only
  let w := convexSobolevWeight (lt_trans two_pos hp) hσ s
  let hV := (ScalarLikelihood.weighted_scalar_domain hp hb σ hσ L hL s hs1 hs2).choose
  let γ := physicalGaussianLaw p b hp hb σ hσ L hL
  let : IsProbabilityMeasure γ := (physicalGaussianLaw_characterization p b hp hb σ hσ L hL).1
  let : Fact (∀ r : ℝ, 0 < evenSeries σ r) :=
    ⟨IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hσ⟩
  let : MeasurableSpace (WeightedCircle w L) := borel _
  let : BorelSpace (WeightedCircle w L) := ⟨rfl⟩
  let e := NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
  have he : MeasurableEmbedding e :=
    NlsGge.Probability.measurableEmbedding_cmPhysicalCoefficients (evenSeries σ) L s
  let K : SmoothPeriodic L → WeightedCircle w L :=
    fun u => he.invFun (smoothFourierCoefficients L u)
  have hK : Measurable K := he.measurable_invFun.comp (measurable_smoothFourierCoefficients L)
  have hcont : Continuous (scalarOnDomain w L σ hV) :=
    (ScalarLikelihood.weighted_scalar_domain hp hb σ hσ L hL s hs1 hs2).choose_spec.2
  let f : SmoothPeriodic L → ℝ := fun u => Real.exp (-scalarOnDomain w L σ hV (K u))
  have hfm : Measurable f := Real.measurable_exp.comp ((hcont.measurable.comp hK).neg)
  have hfp (u : SmoothPeriodic L) : 0 < f u := Real.exp_pos _
  refine ⟨f, hfm, hfp, ?_, ?_⟩
  · filter_upwards [ScalarLikelihood.ae_weighted_representative p b hp hb σ hσ L hL s hs1]
      with u hu
    obtain ⟨c, rfl⟩ := hu
    refine ⟨c, rfl, ?_⟩
    have hcoeff : smoothFourierCoefficients L
        (smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL c) = e c :=
      smoothFromCoefficients_fourier (lt_trans two_pos hp) hb hσ s hL c
    change Real.exp (-scalarOnDomain w L σ hV
      (he.invFun (smoothFourierCoefficients L
        (smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL c)))) = _
    rw [hcoeff, he.leftInverse_invFun c]
  · apply (lintegral_pos_iff_support hfm.ennreal_ofReal).2
    have hsupp : Function.support (fun u => ENNReal.ofReal (f u)) = Set.univ := by
      ext u
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (ENNReal.ofReal_pos.mpr (hfp u)).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one

/-- Nonnegative mass shifts preserve the same convex-reference margin. -/
theorem mass_shift_convex {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (t : ℝ) (ht : 0 ≤ t) :
    IsConvexReference p b (physicalCorrection σ t 0) := by
  obtain ⟨B, η, hB, hη, hbound, hzero, hsecond⟩ := hσ
  have hbound' : ∀ j, |physicalCorrection σ t 0 j| ≤
      (B + t) * factorialWeight p b j := by
    simpa only [zero_div, add_zero] using physicalCorrection_abs_le hb hbound ht le_rfl
  have hs := abs_summable_of_abs_bound hp hbound
  have hs' := abs_summable_of_abs_bound hp hbound'
  refine ⟨B + t, η, add_pos_of_pos_of_nonneg hB ht, hη, hbound', ?_, ?_⟩
  · rw [evenSeries_zero, physicalCorrection_zero]
    rw [evenSeries_zero] at hzero
    exact hzero.trans (le_add_of_nonneg_right ht)
  · intro r
    rw [iteratedDeriv_evenSeries _ hs', evenSeriesDeriv_two_physicalCorrection σ t 0 r hs]
    simpa only [mul_zero, add_zero, iteratedDeriv_evenSeries _ hs] using hsecond r

/-- The varying Gaussian has symbol exactly S+t, with all frequencies retained. -/
theorem mass_shift_symbol {p b : ℝ} (hp : 0 < p)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (t r : ℝ) :
    evenSeries (physicalCorrection σ t 0) r = evenSeries σ r + t := by
  obtain ⟨B, η, hB, hη, hbound, hrest⟩ := hσ
  have hsum := abs_summable_of_abs_bound hp hbound r
  have hsum' : Summable (fun j => σ j * r ^ (2 * j)) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, pow_mul, abs_pow] using hsum
  simpa only [zero_mul, add_zero] using evenSeries_physicalCorrection σ t 0 r hsum'

/-- Adding mass precision leaves EVERY nonlinear scalar summand unchanged. -/
theorem mass_shift_remainder_term (σ : ℕ → ℝ) (t : ℝ)
    (w : PositiveWeight) (L : ℝ) (c : WeightedCircle w L) (j : ℕ) :
    physicalCorrection σ t 0 j * remainderOn w L j c = σ j * remainderOn w L j c := by
  by_cases hj : j = 0
  · subst j
    have hrem : remainderOn w L 0 c = 0 := by
      simp only [remainderOn, scalarRemainder,
        NlsGge.Hierarchy.Positive.periodCharge_zero, iteratedDeriv_zero, sub_self]
    rw [hrem, mul_zero, mul_zero]
  · simp only [physicalCorrection, hj, ite_false, ite_self, add_zero]

/-- For every source mass shift t≥0 there is a Borel version of the UNCHANGED
σ-potential, with strictly positive extended normalizer. This does not assert
Gaussian exponential integrability or define a real pressure. -/
theorem mass_shift_borel_exponential_positive
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (t : ℝ) (ht : 0 ≤ t) :
    let τ := physicalCorrection σ t 0
    ∃ hτ : IsConvexReference p b τ,
      let w := convexSobolevWeight (lt_trans two_pos hp) hτ s
      let γ := physicalGaussianLaw p b hp hb τ hτ L hL
      ∃ hV : ∀ c : WeightedCircle w L,
        Summable (fun j => |σ j * remainderOn w L j c|),
      ∃ f : SmoothPeriodic L → ℝ,
        Measurable f ∧ (∀ u, 0 < f u) ∧
        (∀ᵐ u ∂γ, ∃ c : WeightedCircle w L,
          smoothFromCoefficients (lt_trans two_pos hp) hb hτ s hL c = u ∧
          f u = Real.exp (-scalarOnDomain w L σ hV c)) ∧
        0 < ∫⁻ u, ENNReal.ofReal (f u) ∂γ := by
  dsimp only
  let τ := physicalCorrection σ t 0
  let hτ := mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht
  let w := convexSobolevWeight (lt_trans two_pos hp) hτ s
  let hVτ := (ScalarLikelihood.weighted_scalar_domain hp hb τ hτ L hL s hs1 hs2).choose
  have hV : ∀ c : WeightedCircle w L,
      Summable (fun j => |σ j * remainderOn w L j c|) := by
    intro c
    exact (hVτ c).congr (fun j => congrArg abs (mass_shift_remainder_term σ t w L c j))
  obtain ⟨f, hfm, hfp, hae, hpos⟩ :=
    borel_exponential_positive p b hp hb τ hτ L hL s hs1 hs2
  refine ⟨hτ, hV, f, hfm, hfp, ?_, hpos⟩
  filter_upwards [hae] with u hu
  obtain ⟨c, hc, hf⟩ := hu
  refine ⟨c, hc, hf.trans ?_⟩
  congr 2
  exact tsum_congr (mass_shift_remainder_term σ t w L c)

/-- The finite Gaussian likelihood integrates to the exact relative Fourier
partition. Every raw integral is converted to real only with its finite guard. -/
theorem finite_likelihood_integral
    {p b : ℝ} (hp : 2 < p) (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (hE : EnergySummable σ L N)
    (hfin : rawCanonical σ L N hE < ⊤)
    (hE5 : CP7FP05Probe.FourierEnergySummable σ L hL N) :
    (∫⁻ z, ENNReal.ofReal (CP7FP05Probe.likelihood σ σ L hL N hE5 z)
      ∂fourierCoordinateLaw (evenSeries σ) L) =
      ENNReal.ofReal (relativeFourierPartition σ σ L N hE) := by
  classical
  let a : ↥(CP7FP05Probe.modes N) → ℝ :=
    fun i => evenSeries σ (physicalFrequency L i)
  have ha : ∀ i, 0 < a i := fun i =>
    IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hσ _
  let E : CP7FP05Probe.Coordinates N → ℝ :=
    CP7FP05Probe.fourierEnergy σ L hL N hE5
  let G : CP7FP05Probe.Coordinates N → ℝ :=
    fun z => Real.exp (-E z + ∑ i, a i * ‖z i‖ ^ 2)
  have hG : Measurable G := Real.measurable_exp.comp
    ((CP7FP05Probe.measurable_fourierEnergy σ L hL N hE5).neg.add (by fun_prop))
  have hmap : (fourierCoordinateLaw (evenSeries σ) L).map
      (CP7FP05Probe.modes N).restrict = NlsGge.Measure.finiteComplexGaussian a :=
    NlsGge.Measure.countableComplexGaussian_map_finiteRestriction _ _
  have hpoint (z : ℤ → ℂ) :
      CP7FP05Probe.likelihood σ σ L hL N hE5 z = G ((CP7FP05Probe.modes N).restrict z) := by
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
  change ENNReal.ofReal C * (∫⁻ z : CP7FP05Probe.Coordinates N,
    ENNReal.ofReal (Real.exp (-E z))) = _
  have hraw : (∫⁻ z : CP7FP05Probe.Coordinates N,
      ENNReal.ofReal (Real.exp (-E z))) = rawCanonical σ L N hE := by
    let hE1 := CP7FP01Probe.fourierEnergySummable_of_energySummable σ L N hE
    exact (CP7FP01Probe.fourierPartition_FP01_eq_FP05 σ L hL N hE1 hE5).symm.trans
      (CP7FP01Probe.fourierPartition_eq_rawCanonical σ L N hE hE1)
  rw [hraw, ← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul hC.le]
  congr 1
  unfold relativeFourierPartition
  have hprod : (∏ i : Fin (2 * N + 1), Real.pi /
      evenSeries σ (physicalFrequency L (mode N i))) = C⁻¹ := by
    rw [show C⁻¹ = ∏ i : ↥(CP7FP05Probe.modes N), Real.pi / a i by
      simp only [C, ← Finset.prod_inv_distrib, inv_div]]
    exact Equiv.prod_comp (ScalarLikelihood.planeModeEquiv N)
      (fun i : FourierChart.Modes N => Real.pi / evenSeries σ (physicalFrequency L i))
  rw [hprod, div_inv_eq_mul, mul_comm]

/-- Convex references satisfy the source admissibility condition, globally. -/
theorem convex_admissible {p b : ℝ} (hp : 0 < p) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) : IsAdmissible p b σ := by
  obtain ⟨B, η, hW⟩ := hσ
  exact ⟨B, η, 0, hW.1, hW.2.1, le_rfl, hW.2.2.1,
    fun r _ => hW.le_evenSeries hp r⟩

/-- FP-13 and Fatou give exponential integrability of the actual nonlinear
scalar under its physical Gaussian, before any real normalizer is used. -/
theorem exponential_integrable_of_FP13
    (hFP13 : FP13Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    let w := convexSobolevWeight (lt_trans two_pos hp) hσ s
    let hV := (ScalarLikelihood.weighted_scalar_domain hp hb σ hσ L hL s hs1 hs2).choose
    let γ := physicalGaussianLaw p b hp hb σ hσ L hL
    ∃ f : SmoothPeriodic L → ℝ,
      Measurable f ∧ (∀ u, 0 < f u) ∧
      (∀ᵐ u ∂γ, ∃ c : WeightedCircle w L,
        smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL c = u ∧
        f u = Real.exp (-scalarOnDomain w L σ hV c)) ∧
      Integrable f γ ∧
      0 < ∫⁻ u, ENNReal.ofReal (f u) ∂γ ∧
      (∫⁻ u, ENNReal.ofReal (f u) ∂γ) < ⊤ ∧ 0 < ∫ u, f u ∂γ := by
  dsimp only
  let w := convexSobolevWeight (lt_trans two_pos hp) hσ s
  let hV := (ScalarLikelihood.weighted_scalar_domain hp hb σ hσ L hL s hs1 hs2).choose
  let γ := physicalGaussianLaw p b hp hb σ hσ L hL
  let : IsProbabilityMeasure γ := (physicalGaussianLaw_characterization p b hp hb σ hσ L hL).1
  obtain ⟨f, hfm, hfp, hfae, hpos⟩ := borel_exponential_positive p b hp hb σ hσ L hL s hs1 hs2
  have hcorr : physicalCorrection σ 0 0 = σ := by
    funext j
    simp only [physicalCorrection, ite_self, add_zero]
  have hσ' : IsConvexReference p b (physicalCorrection σ 0 0) := hcorr.symm ▸ hσ
  have hlimit := ScalarLikelihood.ae_likelihood_projection_limit hp hb σ
    (convex_admissible (lt_trans two_pos hp) hσ) 0 0 hσ' L hL s hs1 hs2
  simp only [hcorr, zero_mul, add_zero] at hlimit
  obtain ⟨hV', _, _, hE, hlim⟩ := hlimit
  let hE5 : ∀ N, CP7FP05Probe.FourierEnergySummable σ L hL N :=
    fun N z => (hE N z).of_abs
  let F : ℕ → SmoothPeriodic L → ℝ := fun N u =>
    CP7FP09Probe.liftedFourierDensity σ σ L hL N (hE N) u
  have hFm (N : ℕ) : Measurable (F N) :=
    (CP7FP01Probe.measurable_likelihood σ σ L hL N (hE5 N)).comp
      (measurable_smoothFourierCoefficients L)
  have hae : ∀ᵐ u ∂γ, Tendsto (fun N => F N u) atTop (𝓝 (f u)) := by
    filter_upwards [hfae, hlim] with u hu hv
    obtain ⟨c, hc, hfc⟩ := hu
    obtain ⟨d, hd, hfd⟩ := hv
    have hcoeff : (c : ℤ → ℂ) = (d : ℤ → ℂ) := by
      have heq := congrArg (smoothFourierCoefficients L) (hc.trans hd.symm)
      simpa only [smoothFromCoefficients_fourier] using heq
    have hscalar : scalarOnDomain w L σ hV c =
        scalarOnDomain (convexSobolevWeight (lt_trans two_pos hp) hσ' s) L σ hV' d := by
      dsimp only [scalarOnDomain, remainderOn]
      rw [hcoeff]
    rw [hfc, hscalar]
    exact hfd
  obtain ⟨C, hC⟩ := (hFP13 p b hp hb σ hσ L hL).1
  have hbound (N : ℕ) : (∫⁻ u, ENNReal.ofReal (F N u) ∂γ) ≤ ENNReal.ofReal C := by
    obtain ⟨hEN, hfin, hCN⟩ := hC N
    have heq : (∫⁻ u, ENNReal.ofReal (F N u) ∂γ) =
        ENNReal.ofReal (relativeFourierPartition σ σ L N hEN) := by
      rw [← finite_likelihood_integral hp σ hσ L hL N hEN hfin (hE5 N)]
      rw [← (physicalGaussianLaw_characterization p b hp hb σ hσ L hL).2.1,
        lintegral_map (CP7FP01Probe.measurable_likelihood σ σ L hL N (hE5 N)).ennreal_ofReal
          (measurable_smoothFourierCoefficients L)]
      rfl
    rw [heq]
    exact ENNReal.ofReal_le_ofReal hCN
  have hfatou : (∫⁻ u, ENNReal.ofReal (f u) ∂γ) ≤
      liminf (fun N => ∫⁻ u, ENNReal.ofReal (F N u) ∂γ) atTop := by
    calc
      _ = ∫⁻ u, liminf (fun N => ENNReal.ofReal (F N u)) atTop ∂γ :=
        lintegral_congr_ae (hae.mono fun u hu => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hu).liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le fun N => (hFm N).ennreal_ofReal
  have hfinite : (∫⁻ u, ENNReal.ofReal (f u) ∂γ) < ⊤ :=
    lt_of_le_of_lt (hfatou.trans
      (liminf_le_of_frequently_le' (Filter.Eventually.frequently (Filter.Eventually.of_forall hbound)))) ENNReal.ofReal_lt_top
  have hint : Integrable f γ := ⟨hfm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all γ fun u => (hfp u).le)).mpr hfinite⟩
  refine ⟨f, hfm, hfp, hfae, hint, hpos, hfinite, ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun u => (hfp u).le) hint]
  have hsupp : Function.support f = Set.univ := by
    ext u
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (hfp u).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- For all source mass shifts t≥0, FP-13 gives exponential integrability of
the UNCHANGED σ-potential under the varying Gaussian of symbol S+t. -/
theorem mass_shift_exponential_integrable_of_FP13
    (hFP13 : FP13Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (t : ℝ) (ht : 0 ≤ t) :
    let τ := physicalCorrection σ t 0
    let hτ := mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht
    let w := convexSobolevWeight (lt_trans two_pos hp) hτ s
    let γ := physicalGaussianLaw p b hp hb τ hτ L hL
    ∃ hV : ∀ c : WeightedCircle w L,
        Summable (fun j => |σ j * remainderOn w L j c|),
    ∃ f : SmoothPeriodic L → ℝ,
      Measurable f ∧ (∀ u, 0 < f u) ∧
      (∀ᵐ u ∂γ, ∃ c : WeightedCircle w L,
        smoothFromCoefficients (lt_trans two_pos hp) hb hτ s hL c = u ∧
        f u = Real.exp (-scalarOnDomain w L σ hV c)) ∧
      Integrable f γ ∧
      0 < ∫⁻ u, ENNReal.ofReal (f u) ∂γ ∧
      (∫⁻ u, ENNReal.ofReal (f u) ∂γ) < ⊤ ∧ 0 < ∫ u, f u ∂γ := by
  dsimp only
  let τ := physicalCorrection σ t 0
  let hτ := mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht
  let w := convexSobolevWeight (lt_trans two_pos hp) hτ s
  let hVτ := (ScalarLikelihood.weighted_scalar_domain hp hb τ hτ L hL s hs1 hs2).choose
  have hV : ∀ c : WeightedCircle w L,
      Summable (fun j => |σ j * remainderOn w L j c|) := by
    intro c
    exact (hVτ c).congr (fun j => congrArg abs (mass_shift_remainder_term σ t w L c j))
  obtain ⟨f, hfm, hfp, hae, hint, hpos, hfin, hrealpos⟩ :=
    exponential_integrable_of_FP13 hFP13 p b hp hb τ hτ L hL s hs1 hs2
  refine ⟨hV, f, hfm, hfp, ?_, hint, hpos, hfin, hrealpos⟩
  filter_upwards [hae] with u hu
  obtain ⟨c, hc, hf⟩ := hu
  refine ⟨c, hc, hf.trans ?_⟩
  congr 2
  exact tsum_congr (mass_shift_remainder_term σ t w L c)

/-- After exponential integrability, the extended normalizer is the ofReal
of a strictly positive finite real integral. Applies to the zero-mass and
every nonnegative-mass helper above, with the same Borel representative. -/
theorem normalizer_realization {L : ℝ} {γ : Measure (SmoothPeriodic L)}
    {f : SmoothPeriodic L → ℝ} (hfp : ∀ u, 0 < f u) (hint : Integrable f γ)
    (hpos : 0 < ∫ u, f u ∂γ) :
    (∫⁻ u, ENNReal.ofReal (f u) ∂γ) = ENNReal.ofReal (∫ u, f u ∂γ) ∧
    0 < (∫⁻ u, ENNReal.ofReal (f u) ∂γ).toReal ∧
    (∫⁻ u, ENNReal.ofReal (f u) ∂γ).toReal = ∫ u, f u ∂γ := by
  have heq := ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all γ fun u => (hfp u).le)
  rw [← heq, ENNReal.toReal_ofReal hpos.le]
  exact ⟨rfl, hpos, rfl⟩

end NlsGge.Pressure.MassAnchorConditional
