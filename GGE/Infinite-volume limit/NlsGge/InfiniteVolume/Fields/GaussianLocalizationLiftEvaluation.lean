import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftPairing

/-!
# ST-07 bridge (a1) (signed worker): point evaluation on the Gaussian Hilbert carrier

* `pointEvalC`, `pointEvalRe`, `pointEvalIm`: `u ↦ u(x)` as a continuous real-linear functional on
  `GaussianHilbert S L s` (weighted Cauchy-Schwarz; needs `∑ ⟨ξ⟩^{2m}/S(ξ) < ∞` for all `m`,
  which is clause 1 of `gaussian_support`).
* `pointEvalC_physical_ae`: for the physical Gaussian law `γ` and any measurable-section `K` whose
  Hilbert coefficients are a.s. the Fourier coefficients of `u`, a.s. `pointEvalC (K u) = u x`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace NlsGge.Probability.Lift

open NlsGge.Pilot NlsGge.Signed.Periodic

/-- Complex point evaluation at `x`, a continuous real-linear functional on the Gaussian Hilbert
carrier. -/
def pointEvalC (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n))) (x : ℝ) :
    GaussianHilbert S L s →L[ℝ] ℂ :=
  weightedPairing (NlsGge.Probability.cmPhysicalAmbientWeight S L s) (evalCoeff L x)
    (evalCoeff_summable L hL x _ (summable_inv_ambientWeight S L s hsum))

/-- Real part of the point evaluation. -/
def pointEvalRe (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n))) (x : ℝ) :
    GaussianHilbert S L s →L[ℝ] ℝ :=
  Complex.reCLM.comp (pointEvalC S L s hL hsum x)

/-- Imaginary part of the point evaluation. -/
def pointEvalIm (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n))) (x : ℝ) :
    GaussianHilbert S L s →L[ℝ] ℝ :=
  Complex.imCLM.comp (pointEvalC S L s hL hsum x)

theorem pointEvalC_hasSum (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n))) (x : ℝ)
    (z : GaussianHilbert S L s) :
    HasSum (fun n : ℤ => evalCoeff L x n *
      NlsGge.Probability.cmPhysicalCoefficients S L s z n) (pointEvalC S L s hL hsum x z) :=
  weightedPairing_hasSum _ _ _ z

/-- Symmetric partial sums of the pairing are the Fourier partial sums. -/
theorem pointEvalC_tendsto_fourierPartial (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n))) (x : ℝ)
    (z : GaussianHilbert S L s) :
    Tendsto (fun N : ℕ => fourierPartial L N
      (NlsGge.Probability.cmPhysicalCoefficients S L s z) x) atTop
      (𝓝 (pointEvalC S L s hL hsum x z)) := by
  have h := (pointEvalC_hasSum S L s hL hsum x z).comp symmetricModes_tendsto
  refine h.congr fun N => ?_
  simp only [Function.comp_apply, fourierPartial, evalCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- `evalCoeff` is `L`-periodic in the point. -/
theorem evalCoeff_add_int_mul (L : ℝ) (hL : 0 < L) (y : ℝ) (k : ℤ) (n : ℤ) :
    evalCoeff L (y + k * L) n = evalCoeff L y n := by
  unfold evalCoeff
  congr 1
  have h : (((physicalFrequency L n * (y + k * L) : ℝ) : ℂ) * Complex.I) =
      ((physicalFrequency L n * y : ℝ) : ℂ) * Complex.I + ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    unfold physicalFrequency
    push_cast
    field_simp
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A.s. identity `ev_x(K u) = u(x)` for the physical Gaussian law, at every real `x`. -/
theorem pointEvalC_physical_ae (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : NlsGge.Signed.IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ)
    [Fact (∀ ξ : ℝ, 0 < NlsGge.Signed.evenSeries σ ξ)]
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / NlsGge.Signed.evenSeries σ (physicalFrequency L n)))
    (K : SmoothPeriodic L → GaussianHilbert (NlsGge.Signed.evenSeries σ) L s)
    (hK : ∀ᵐ u ∂(physicalGaussianLaw p b hp hb σ hσ L hL),
      NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (K u) =
        smoothFourierCoefficients L u) (x : ℝ) :
    ∀ᵐ u ∂(physicalGaussianLaw p b hp hb σ hσ L hL),
      pointEvalC (NlsGge.Signed.evenSeries σ) L s hL hsum x (K u) = u.val.toFun x := by
  obtain ⟨_, hmap, U, hU, hmapU, hsample⟩ :=
    physicalGaussianLaw_characterization p b hp hb σ hσ L hL
  set γ := physicalGaussianLaw p b hp hb σ hσ L hL with hγ
  have hs1 : ∀ᵐ z ∂γ.map (smoothFourierCoefficients L),
      smoothFourierCoefficients L (U z) = z ∧ ∀ k : ℕ, TendstoUniformlyOn
          (fun N y => iteratedDeriv k (fourierPartial L N z) y)
          (iteratedDeriv k (U z).val.toFun) atTop (Set.Icc 0 L) := by
    rw [hmap]; exact hsample
  have hinverse : ∀ᵐ u ∂γ, U (smoothFourierCoefficients L u) = u := by
    filter_upwards [ae_of_ae_map (measurable_smoothFourierCoefficients L).aemeasurable
      (hs1.mono fun z hz => hz.1)] with u hu
    exact smoothFourierCoefficients_injective L hL hu
  have hs2 := ae_of_ae_map (measurable_smoothFourierCoefficients L).aemeasurable hs1
  filter_upwards [hinverse, hs2, hK] with u hu hu2 huK
  -- reduce to a point of the fundamental cell
  have hmem : ∀ y ∈ Set.Icc 0 L,
      pointEvalC (NlsGge.Signed.evenSeries σ) L s hL hsum y (K u) = u.val.toFun y := by
    intro y hy
    have hlim := pointEvalC_tendsto_fourierPartial (NlsGge.Signed.evenSeries σ) L s hL hsum y (K u)
    rw [huK] at hlim
    have hunif := (hu2.2 0).tendsto_at hy
    simp only [iteratedDeriv_zero, hu] at hunif
    exact tendsto_nhds_unique hlim hunif
  let y := toIcoMod hL 0 x
  let k := toIcoDiv hL 0 x
  have hy : y ∈ Set.Icc 0 L := by
    have := toIcoMod_mem_Ico hL 0 x
    exact ⟨this.1, by linarith [this.2]⟩
  have hx : x = y + (k : ℝ) * L := by
    have := toIcoMod_add_toIcoDiv_zsmul hL 0 x
    simp only [zsmul_eq_mul] at this
    linarith
  have h1 : pointEvalC (NlsGge.Signed.evenSeries σ) L s hL hsum x (K u) =
      pointEvalC (NlsGge.Signed.evenSeries σ) L s hL hsum y (K u) := by
    have e1 := pointEvalC_hasSum (NlsGge.Signed.evenSeries σ) L s hL hsum x (K u)
    have e2 := pointEvalC_hasSum (NlsGge.Signed.evenSeries σ) L s hL hsum y (K u)
    have : (fun n : ℤ => evalCoeff L x n *
      NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (K u) n) =
      fun n : ℤ => evalCoeff L y n *
      NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (K u) n := by
      funext n; rw [hx, evalCoeff_add_int_mul L hL y k n]
    rw [this] at e1
    exact e1.unique e2
  rw [h1, hmem y hy]
  have hper : u.val.toFun x = u.val.toFun y := by
    rw [hx]
    exact (u.property.int_mul k) y
  exact hper.symm

end NlsGge.Probability.Lift
