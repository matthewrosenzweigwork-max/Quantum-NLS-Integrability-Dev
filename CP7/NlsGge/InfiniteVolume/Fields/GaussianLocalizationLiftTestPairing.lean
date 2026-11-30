import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftEvaluation

/-!
# ST-07 bridge (c1), deterministic part (signed worker): Fourier pairing with a test function

For `u` the uniform limit of the Fourier partial sums with coefficients `z`, and `g` integrable,
`∑_{|n| ≤ N} z_n conj(ĝ_n) → ∫_ℝ u conj g`, with `ĝ_n = cellFourierCoeff L g n`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace NlsGge.Probability.Lift

open NlsGge.Pilot NlsGge.Signed.Periodic

theorem fourierPartial_eq_sum_evalCoeff (L : ℝ) (N : ℕ) (z : ℤ → ℂ) (x : ℝ) :
    fourierPartial L N z x = ∑ n ∈ symmetricModes N, z n * evalCoeff L x n := by
  simp only [fourierPartial, evalCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

theorem conj_cellFourierCoeff (L : ℝ) (g : ℝ → ℂ) (n : ℤ) :
    starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n) =
      (Real.sqrt L : ℂ)⁻¹ * ∫ x : ℝ, starRingEnd ℂ (g x) *
        Complex.exp (((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I) := by
  unfold NlsGge.InfiniteVolume.cellFourierCoeff
  rw [map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
  congr 2
  funext x
  rw [map_mul, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, NlsGge.InfiniteVolume.freq,
    physicalFrequency]
  push_cast
  ring

theorem norm_cellFourierCoeff_le (L : ℝ) (hL : 0 < L) (g : ℝ → ℂ) (n : ℤ) :
    ‖NlsGge.InfiniteVolume.cellFourierCoeff L g n‖ ≤ (Real.sqrt L)⁻¹ * ∫ x : ℝ, ‖g x‖ := by
  unfold NlsGge.InfiniteVolume.cellFourierCoeff
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext x
  rw [norm_mul]
  have : ‖Complex.exp (-(Complex.I * ((NlsGge.InfiniteVolume.freq L n : ℝ) : ℂ) * (x : ℂ)))‖ = 1 := by
    rw [show -(Complex.I * ((NlsGge.InfiniteVolume.freq L n : ℝ) : ℂ) * (x : ℂ)) =
      ((-(NlsGge.InfiniteVolume.freq L n * x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [this, mul_one]

theorem integrable_conj' {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable (fun x => starRingEnd ℂ (g x)) :=
  (Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap).integrable_comp hg

theorem integral_fourierPartial_conj (L : ℝ) (hL : 0 < L) (N : ℕ) (z : ℤ → ℂ) (g : ℝ → ℂ)
    (hg : Integrable g) :
    ∫ x : ℝ, fourierPartial L N z x * starRingEnd ℂ (g x) =
      ∑ n ∈ symmetricModes N, z n * starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n) := by
  have hint : ∀ n : ℤ, Integrable (fun x : ℝ => starRingEnd ℂ (g x) *
      Complex.exp (((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)) := by
    intro n
    refine (integrable_conj' hg).mul_bdd (c := 1) ?_ ?_
    · exact (by fun_prop : Continuous fun x : ℝ =>
        Complex.exp (((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable
    · exact Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have h1 : (fun x : ℝ => fourierPartial L N z x * starRingEnd ℂ (g x)) = fun x =>
      ∑ n ∈ symmetricModes N, ((Real.sqrt L : ℂ)⁻¹ * z n) * (starRingEnd ℂ (g x) *
        Complex.exp (((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)) := by
    funext x
    rw [fourierPartial_eq_sum_evalCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [evalCoeff]
    ring
  rw [h1, integral_finsetSum _ (fun n _ => (hint n).const_mul _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, conj_cellFourierCoeff]
  ring

theorem norm_evalCoeff (L : ℝ) (x : ℝ) (n : ℤ) : ‖evalCoeff L x n‖ = (Real.sqrt L)⁻¹ := by
  simp only [evalCoeff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one]

theorem norm_fourierPartial_le (L : ℝ) (N : ℕ) (z : ℤ → ℂ) (x : ℝ) :
    ‖fourierPartial L N z x‖ ≤ ∑ n ∈ symmetricModes N, ‖z n‖ * (Real.sqrt L)⁻¹ := by
  rw [fourierPartial_eq_sum_evalCoeff]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_evalCoeff]

theorem continuous_fourierPartial (L : ℝ) (N : ℕ) (z : ℤ → ℂ) :
    Continuous (fourierPartial L N z) := by
  unfold fourierPartial
  fun_prop

/-- Deterministic Parseval-type identity: uniform convergence of the Fourier partial sums to `u`
on all of `ℝ` and integrability of `g` give `∑ z_n conj ĝ_n = ∫ u conj g`. -/
theorem tendsto_sum_conj_cellFourierCoeff (L : ℝ) (hL : 0 < L) (z : ℤ → ℂ) (u : ℝ → ℂ)
    (hu : Continuous u) (g : ℝ → ℂ) (hg : Integrable g)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      ‖u x - fourierPartial L N z x‖ ≤ ε) :
    Tendsto (fun N : ℕ => ∑ n ∈ symmetricModes N,
      z n * starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n)) atTop
      (𝓝 (∫ x : ℝ, u x * starRingEnd ℂ (g x))) := by
  obtain ⟨N0, hN0⟩ := (hconv 1 one_pos).exists
  set C : ℝ := 1 + ∑ n ∈ symmetricModes N0, ‖z n‖ * (Real.sqrt L)⁻¹ with hC
  have hub : ∀ x, ‖u x‖ ≤ C := fun x => by
    have h1 : ‖u x‖ ≤ ‖u x - fourierPartial L N0 z x‖ + ‖fourierPartial L N0 z x‖ := by
      calc ‖u x‖ = ‖(u x - fourierPartial L N0 z x) + fourierPartial L N0 z x‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [hN0 x, norm_fourierPartial_le L N0 z x]
  have hgc := integrable_conj' hg
  have hI : Integrable (fun x => u x * starRingEnd ℂ (g x)) :=
    hgc.bdd_mul hu.aestronglyMeasurable (Eventually.of_forall hub)
  have hF : ∀ N, Integrable (fun x => fourierPartial L N z x * starRingEnd ℂ (g x)) := fun N =>
    hgc.bdd_mul (continuous_fourierPartial L N z).aestronglyMeasurable
      (Eventually.of_forall (norm_fourierPartial_le L N z))
  rw [Metric.tendsto_nhds]
  intro ε hε
  set G : ℝ := ∫ x, ‖g x‖
  have hG : 0 ≤ G := integral_nonneg fun x => norm_nonneg _
  have hδ : 0 < ε / (G + 1) := div_pos hε (by linarith)
  filter_upwards [hconv _ hδ] with N hN
  rw [← integral_fourierPartial_conj L hL N z g hg, dist_eq_norm, ← integral_sub (hF N) hI]
  have hbd : ‖∫ x, (fourierPartial L N z x * starRingEnd ℂ (g x) - u x * starRingEnd ℂ (g x))‖ ≤
      ∫ x, (ε / (G + 1)) * ‖g x‖ := by
    refine norm_integral_le_of_norm_le (hg.norm.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [← sub_mul, norm_mul, RCLike.norm_conj, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (hN x) (norm_nonneg _)
  refine lt_of_le_of_lt hbd ?_
  rw [integral_const_mul]
  calc ε / (G + 1) * G < ε / (G + 1) * (G + 1) := by gcongr; linarith
    _ = ε := by field_simp

theorem fourierPartial_add_int_mul (L : ℝ) (hL : 0 < L) (N : ℕ) (z : ℤ → ℂ) (y : ℝ) (k : ℤ) :
    fourierPartial L N z (y + k * L) = fourierPartial L N z y := by
  rw [fourierPartial_eq_sum_evalCoeff, fourierPartial_eq_sum_evalCoeff]
  exact Finset.sum_congr rfl fun n _ => by rw [evalCoeff_add_int_mul L hL]

/-- For the physical Gaussian law, almost surely the Fourier partial sums of the coefficients of `u`
converge to `u` uniformly on all of `ℝ`. -/
theorem ae_fourierPartial_uniform (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : NlsGge.Signed.IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    ∀ᵐ u ∂(physicalGaussianLaw p b hp hb σ hσ L hL), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ x : ℝ, ‖u.val.toFun x - fourierPartial L N (smoothFourierCoefficients L u) x‖ ≤ ε := by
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
  filter_upwards [hinverse, hs2] with u hu hu2 ε hε
  have h0 := hu2.2 0
  simp only [iteratedDeriv_zero, hu] at h0
  rw [Metric.tendstoUniformlyOn_iff] at h0
  filter_upwards [h0 ε hε] with N hN x
  obtain ⟨y, k, hy, hx⟩ : ∃ (y : ℝ) (k : ℤ), y ∈ Set.Icc 0 L ∧ x = y + (k : ℝ) * L := by
    refine ⟨toIcoMod hL 0 x, toIcoDiv hL 0 x, ?_, ?_⟩
    · have := toIcoMod_mem_Ico hL 0 x
      exact ⟨this.1, by linarith [this.2]⟩
    · have := toIcoMod_add_toIcoDiv_zsmul hL 0 x
      simp only [zsmul_eq_mul] at this
      linarith
  subst hx
  rw [(u.property.int_mul k) y, fourierPartial_add_int_mul L hL, ← dist_eq_norm]
  exact (hN y hy).le

theorem summable_testPairing (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n)))
    (g : ℝ → ℂ) :
    Summable (fun n : ℤ => ‖starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n)‖ ^ 2 /
      NlsGge.Probability.cmPhysicalAmbientWeight S L s n) := by
  set B : ℝ := (Real.sqrt L)⁻¹ * ∫ x : ℝ, ‖g x‖
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_inv_ambientWeight S L s hsum).mul_left (B ^ 2))
  · exact div_nonneg (sq_nonneg _)
      (((NlsGge.Probability.cmPhysicalAmbientWeight_pos S L s).out n).le)
  · rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr
      (((NlsGge.Probability.cmPhysicalAmbientWeight_pos S L s).out n).le))
    rw [RCLike.norm_conj]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_cellFourierCoeff_le L hL g n) 2

/-- The test-function pairing `z ↦ ∑ z_n conj ĝ_n` as a continuous real-linear functional into `ℂ`
on the Gaussian Hilbert carrier (`= ∫ u conj g` almost surely, see
`testPairing_physical_ae`). -/
def testPairing (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n)))
    (g : ℝ → ℂ) : GaussianHilbert S L s →L[ℝ] ℂ :=
  weightedPairing (NlsGge.Probability.cmPhysicalAmbientWeight S L s)
    (fun n => starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n))
    (summable_testPairing S L s hL hsum g)

/-- The real variable `2 Re ∫ u conj g` as a continuous real-linear functional. -/
def testPairingRe (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n)))
    (g : ℝ → ℂ) : GaussianHilbert S L s →L[ℝ] ℝ :=
  (2 : ℝ) • (Complex.reCLM.comp (testPairing S L s hL hsum g))

theorem testPairingRe_apply (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n)))
    (g : ℝ → ℂ) (z : GaussianHilbert S L s) :
    testPairingRe S L s hL hsum g z = 2 * (testPairing S L s hL hsum g z).re := rfl

/-- A.s. identity `⟨K u, g⟩ = ∫_ℝ u conj g` for the physical Gaussian law and integrable `g`. -/
theorem testPairing_physical_ae (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : NlsGge.Signed.IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ)
    [Fact (∀ ξ : ℝ, 0 < NlsGge.Signed.evenSeries σ ξ)]
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / NlsGge.Signed.evenSeries σ (physicalFrequency L n)))
    (K : SmoothPeriodic L → GaussianHilbert (NlsGge.Signed.evenSeries σ) L s)
    (hK : ∀ᵐ u ∂(physicalGaussianLaw p b hp hb σ hσ L hL),
      NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (K u) =
        smoothFourierCoefficients L u)
    (g : ℝ → ℂ) (hg : Integrable g) :
    ∀ᵐ u ∂(physicalGaussianLaw p b hp hb σ hσ L hL),
      testPairing (NlsGge.Signed.evenSeries σ) L s hL hsum g (K u) =
        ∫ x : ℝ, u.val.toFun x * starRingEnd ℂ (g x) := by
  filter_upwards [ae_fourierPartial_uniform p b hp hb σ hσ L hL, hK] with u hu huK
  have hlim := tendsto_sum_conj_cellFourierCoeff L hL (smoothFourierCoefficients L u) u.val.toFun
    (smoothPeriodic_contDiff L u).continuous g hg hu
  have hHS := (weightedPairing_hasSum _ _ (summable_testPairing (NlsGge.Signed.evenSeries σ) L s hL hsum g)
    (K u)).comp symmetricModes_tendsto
  have hHS' : Tendsto (fun N : ℕ => ∑ n ∈ symmetricModes N,
      smoothFourierCoefficients L u n *
        starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n)) atTop
      (𝓝 (testPairing (NlsGge.Signed.evenSeries σ) L s hL hsum g (K u))) := by
    refine hHS.congr fun N => ?_
    simp only [Function.comp_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    have := congrFun huK n
    change (_ : ℂ) * _ = _
    rw [mul_comm]
    exact congrArg₂ _ (by exact this) rfl
  exact tendsto_nhds_unique hHS' hlim

end NlsGge.Probability.Lift
