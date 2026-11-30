import NlsGge.Signed.FourierLikelihoodLimit
import NlsGge.Signed.FixedChargeRootFP06
import NlsGge.Signed.FourierLowChargeTailsProof
import NlsGge.Signed.FourierPartitionBoundSchurFinal


/-! ===== FP-06 (hard-chain2), part E: the normalizer limit (source FP-06 proof ¶3) from the LOCALIZED identification
(the `G = 1` case of the source's FP-14 limit, stated here independently of the escalated FP-14 packet) and the
unnormalized tail FP-15, which is DISCHARGED: `low_charge_uniform_tails_of_fp13` (built) applied to the built FP-13
`fourier_partition_upper_bound`.  Source order: `N → ∞` at fixed `R`, then `R → ∞`.

* `FP06LocalizedNormalizer` (named; source FP-14 with `G ≡ 1`): for every continuous `[0,1]`-valued cutoff `χ` on `H²`
  equal to one on the radius-`R` ball and zero outside the radius-`2R` ball,
  `∫ χ(P_N x) f_{S;S,L,N}(x) dΓ → Z ∫ χ dμ = ∫ χ(Ψ z) e^{-Rz z} dΓ(z)`.
* `normalizerLimit_of_localized : FP06LocalizedNormalizer → FP06NormalizerLimit`. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace NlsGge.Signed.Periodic.FP06HC
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.Probability NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FiniteGap NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe
open NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations

/-- Source FP-14 (localized Fourier identification) with test `G ≡ 1`, at each fixed cutoff. -/
def FP06LocalizedNormalizer : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p),
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
      ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
    ∀ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
      (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
      (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
      IsProbabilityMeasure Γ → Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L →
      (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) → Measurable Ψ →
      (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) →
      let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
        remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
      ∀ ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2,
        (∀ x n, (show WeightedHilbert (physicalSobolevWeight L 2) from ι2 x) n = coeff x n) →
        ∀ R : ℝ, 0 < R → ∀ χ : PeriodicSobolev L 2 → ℝ, Continuous χ → (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) →
          (∀ y, ‖y‖ ≤ R → χ y = 1) → (∀ y, 2 * R < ‖y‖ → χ y = 0) →
          Tendsto (fun N : ℕ => ∫ x, χ (ι2 (weightedRealProjectionContinuous
              (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x)) *
              fourierLikelihood σ L N (coeff x) ∂Γ) atTop
            (𝓝 (∫ z, χ (ι2 (Ψ z)) * Real.exp (-Rz z) ∂Γ))

section Cutoff
variable {E : Type*} [NormedAddCommGroup E]

/-- the explicit cutoff `min 1 (max 0 (2 − ‖y‖/R))` -/
def cutoff (R : ℝ) (y : E) : ℝ := min 1 (max 0 (2 - ‖y‖ / R))

theorem continuous_cutoff (R : ℝ) : Continuous (cutoff (E := E) R) := by
  unfold cutoff; fun_prop

theorem cutoff_bounds (R : ℝ) (y : E) : 0 ≤ cutoff R y ∧ cutoff R y ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem cutoff_one {R : ℝ} (hR : 0 < R) (y : E) (hy : ‖y‖ ≤ R) : cutoff R y = 1 := by
  unfold cutoff
  have h1 : ‖y‖ / R ≤ 1 := (div_le_one hR).2 hy
  apply min_eq_left
  exact le_trans (by linarith) (le_max_right _ _)

theorem cutoff_zero {R : ℝ} (hR : 0 < R) (y : E) (hy : 2 * R < ‖y‖) : cutoff R y = 0 := by
  unfold cutoff
  have h1 : 2 < ‖y‖ / R := (lt_div_iff₀ hR).2 (by linarith)
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

end Cutoff

section Tail
variable {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

/-- FP-15's literal likelihood equals FP-06's (relabelling `Fin (2N+1) ≃ [-N,N]`). -/
theorem liftedLikelihood_eq (L : ℝ) (N : ℕ) (c : ℤ → ℂ) :
    liftedLikelihood σ L N c = fourierLikelihood σ L N c := by
  unfold liftedLikelihood fourierLikelihood planeEnergy NlsGge.Signed.chargeEnergy
  rw [fourierPartial_eq_planeField, sum_symmetricModes_eq_fin N
    (fun n => evenSeries σ (2 * Real.pi * n / L) * ‖c n‖ ^ 2)]
  rfl

theorem norm_iota_proj_sq (L s : ℝ) (N : ℕ)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
    (hι2 : ∀ x n, (show WeightedHilbert (physicalSobolevWeight L 2) from ι2 x) n =
      cmPhysicalCoefficients (evenSeries σ) L s x n)
    (x : GaussianHilbert (evenSeries σ) L s) :
    ‖ι2 (weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x)‖ ^ 2 =
      sobolevTwoSq L N (cmPhysicalCoefficients (evenSeries σ) L s x) := by
  set y := ι2 (weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x)
  have h := weightedHilbert_hasSum (physicalSobolevWeight L 2) (show WeightedHilbert (physicalSobolevWeight L 2) from y)
  have hcoef : ∀ n, ((show WeightedHilbert (physicalSobolevWeight L 2) from y) : ℤ → ℂ) n =
      if n ∈ symmetricModes N then cmPhysicalCoefficients (evenSeries σ) L s x n else 0 := fun n => by
    rw [hι2, FP04HC.coeff_proj]
  have h2 : HasSum (fun n : ℤ => physicalSobolevWeight L 2 n *
      ‖((show WeightedHilbert (physicalSobolevWeight L 2) from y) : ℤ → ℂ) n‖ ^ 2)
      (∑ n ∈ symmetricModes N, physicalSobolevWeight L 2 n *
        ‖((show WeightedHilbert (physicalSobolevWeight L 2) from y) : ℤ → ℂ) n‖ ^ 2) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by rw [hcoef, if_neg hn]; simp
  have e : ‖(show WeightedHilbert (physicalSobolevWeight L 2) from y)‖ ^ 2 = _ := h.unique h2
  have e' : ‖y‖ ^ 2 = ∑ n ∈ symmetricModes N, physicalSobolevWeight L 2 n *
      ‖cmPhysicalCoefficients (evenSeries σ) L s x n‖ ^ 2 := by
    refine e.trans (Finset.sum_congr rfl fun n hn => ?_)
    rw [hcoef, if_pos hn]
  rw [e', sum_symmetricModes_eq_fin N (fun n => physicalSobolevWeight L 2 n *
      ‖cmPhysicalCoefficients (evenSeries σ) L s x n‖ ^ 2)]
  rfl

/-- FP-15's tail, on `Γ` and through the coefficient-characterized `ι₂`. -/
theorem tail_on_Gamma (L : ℝ) (s : ℝ) (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
    (hι2 : ∀ x n, (show WeightedHilbert (physicalSobolevWeight L 2) from ι2 x) n =
      cmPhysicalCoefficients (evenSeries σ) L s x n)
    (N : ℕ) (R T : ℝ)
    (htail : ∫⁻ c, Set.indicator {c : ℤ → ℂ | R < Real.sqrt (sobolevTwoSq L N c)}
        (fun c => ENNReal.ofReal (liftedLikelihood σ L N c)) c
        ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ ENNReal.ofReal T) :
    ∫⁻ x, Set.indicator {x | R < ‖ι2 (weightedRealProjectionContinuous
        (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x)‖}
      (fun x => ENNReal.ofReal (fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x))) x ∂Γ
      ≤ ENNReal.ofReal T := by
  rw [← hΓm, (measurableEmbedding_cmPhysicalCoefficients (evenSeries σ) L s).lintegral_map] at htail
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) htail
  have hn : ‖ι2 (weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s)
      (symmetricModes N) x)‖ = Real.sqrt (sobolevTwoSq L N (cmPhysicalCoefficients (evenSeries σ) L s x)) := by
    rw [← norm_iota_proj_sq L s N ι2 hι2 x, Real.sqrt_sq (norm_nonneg _)]
  simp only [Set.indicator_apply, Set.mem_setOf_eq, hn, liftedLikelihood_eq]

end Tail

/-- **¶3 of the source proof**: localized identification (FP-14, `G ≡ 1`) + FP-15 tail ⇒ normalizer limit. -/
theorem normalizerLimit_of_localized (hloc : FP06LocalizedNormalizer) : FP06NormalizerLimit := by
  intro p b hp hb σ hσ L hL s hs1 hs2
  dsimp only
  intro Γ ℓ Ψ hΓp hΓm hℓ hΨm hΨ
  have hF : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) := ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
  have hloc' := hloc p b hp hb σ hσ L hL s hs1 hs2 Γ ℓ Ψ hΓp hΓm hℓ hΨm hΨ
  dsimp only at hloc'
  obtain ⟨ι2, hι2⟩ := iota_exists (σ := σ) (by linarith) hb hσ L s (by linarith) 2
  obtain ⟨-, η₀, C, hη, hC, hT⟩ := low_charge_uniform_tails_of_fp13 p b hp hb σ hσ L hL
    (fun p b hp hb σ hσ L hL => fourier_partition_upper_bound p b hp hb σ hσ L hL)
  set P : ℕ → GaussianHilbert (evenSeries σ) L s →L[ℝ] GaussianHilbert (evenSeries σ) L s := fun N =>
    weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) with hP
  set fN : ℕ → GaussianHilbert (evenSeries σ) L s → ℝ := fun N x =>
    fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x) with hfN
  set Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
    remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) with hRz
  have hRc : Continuous Rz := FP04HC.remainder_continuous hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ
  have hR0 : ∀ z, 0 ≤ Rz z := fun z => (FP04HC.remainder_props hp hb hσ L hL s hs1 hs2 ℓ Ψ hΨ z).2.2
  have hΨc := FP04HC.psi_continuous hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ
  have hint : Integrable (fun z => Real.exp (-Rz z)) Γ :=
    NlsGge.Signed.FiniteGapAux.integrable_exp_neg_of_nonneg Γ hRc.measurable.aemeasurable (Eventually.of_forall hR0)
  have hfNi : ∀ N, Integrable (fN N) Γ := fun N => by
    obtain ⟨hE, -, hfin⟩ := fourier_guard hp hb hσ L hL N
    exact (relNorm_eq_integral L hL s N Γ hΓm hE hfin).1
  have hfN0 : ∀ N x, 0 ≤ fN N x := fun N x => (Real.exp_pos _).le
  -- (i) the localized limits at each fixed R
  have hc : ∀ R : ℝ, 0 < R → Tendsto (fun N => ∫ x, cutoff R (ι2 (P N x)) * fN N x ∂Γ) atTop
      (𝓝 (∫ z, cutoff R (ι2 (Ψ z)) * Real.exp (-Rz z) ∂Γ)) := fun R hR =>
    hloc' ι2 hι2 R hR (cutoff R) (continuous_cutoff R) (cutoff_bounds R) (cutoff_one hR) (cutoff_zero hR)
  -- (ii) the uniform tail
  have hdiff : ∀ R : ℝ, 0 < R → ∀ N, |∫ x, fN N x ∂Γ - ∫ x, cutoff R (ι2 (P N x)) * fN N x ∂Γ| ≤
      C * Real.exp (-(η₀ * R ^ 2)) := by
    intro R hR N
    set k : GaussianHilbert (evenSeries σ) L s → ℝ := fun x => cutoff R (ι2 (P N x)) with hk
    have hkc : Continuous k := (continuous_cutoff R).comp (ι2.continuous.comp (P N).continuous)
    have hkb : ∀ x, 0 ≤ k x ∧ k x ≤ 1 := fun x => cutoff_bounds R _
    have hI1 : Integrable (fun x => k x * fN N x) Γ := (hfNi N).bdd_mul hkc.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hkb x).1]; exact (hkb x).2)
    have hI2 : Integrable (fun x => (1 - k x) * fN N x) Γ := (hfNi N).bdd_mul (c := 1)
      (continuous_const.sub hkc).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hkb x).2])]; linarith [(hkb x).1])
    set S : Set (GaussianHilbert (evenSeries σ) L s) := {x | R < ‖ι2 (P N x)‖} with hS
    have hSm : MeasurableSet S :=
      (isOpen_lt continuous_const (continuous_norm.comp (ι2.continuous.comp (P N).continuous))).measurableSet
    have heq : ∫ x, fN N x ∂Γ - ∫ x, k x * fN N x ∂Γ = ∫ x, (1 - k x) * fN N x ∂Γ := by
      rw [← integral_sub (hfNi N) hI1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show fN N x - k x * fN N x = (1 - k x) * fN N x
      ring
    have hnn : 0 ≤ ∫ x, (1 - k x) * fN N x ∂Γ :=
      integral_nonneg fun x => mul_nonneg (by linarith [(hkb x).2]) (hfN0 N x)
    have hle : ∫ x, (1 - k x) * fN N x ∂Γ ≤ ∫ x, S.indicator (fN N) x ∂Γ := by
      refine integral_mono hI2 ((hfNi N).indicator hSm) fun x => ?_
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        nlinarith [(hkb x).1, hfN0 N x]
      · rw [Set.indicator_of_notMem hx]
        have hxR : ‖ι2 (P N x)‖ ≤ R := not_lt.1 hx
        have : k x = 1 := cutoff_one hR _ hxR
        rw [this]; simp
    have htail := tail_on_Gamma L s Γ hΓm ι2 hι2 N R (C * Real.exp (-(η₀ * R ^ 2)))
      ((hT N).2 R hR.le)
    have hind : ∫ x, S.indicator (fN N) x ∂Γ ≤ C * Real.exp (-(η₀ * R ^ 2)) := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => Set.indicator_nonneg
        (fun y _ => hfN0 N y) x) ((hfNi N).indicator hSm).aestronglyMeasurable]
      have hcongr : ∫⁻ x, ENNReal.ofReal (S.indicator (fN N) x) ∂Γ =
          ∫⁻ x, S.indicator (fun x => ENNReal.ofReal (fN N x)) x ∂Γ := by
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
      rw [hcongr]
      have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
      rwa [ENNReal.toReal_ofReal (mul_nonneg hC (Real.exp_pos _).le)] at h'
    rw [heq, abs_of_nonneg hnn]
    exact hle.trans hind
  -- (iii) removing the cutoff on the limit side
  have hb : Tendsto (fun R : ℝ => ∫ z, cutoff R (ι2 (Ψ z)) * Real.exp (-Rz z) ∂Γ) atTop
      (𝓝 (∫ z, Real.exp (-Rz z) ∂Γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => Real.exp (-Rz z))
      (Eventually.of_forall fun R => (((continuous_cutoff R).comp (ι2.continuous.comp hΨc)).mul
        (Real.continuous_exp.comp hRc.neg)).aestronglyMeasurable)
      (Eventually.of_forall fun R => Eventually.of_forall fun z => ?_) hint (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_bounds R _).1, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (cutoff_bounds R _).2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max 1 ‖ι2 (Ψ z)‖)] with R hR
      rw [cutoff_one (lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hR)) _
        (le_trans (le_max_right _ _) hR), one_mul]
  -- (iv) the tail bound vanishes
  have htail0 : Tendsto (fun R : ℝ => C * Real.exp (-(η₀ * R ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => η₀ * R ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop hη
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    simpa [Function.comp_def] using h2
  -- N → ∞ first, then R → ∞
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ R in atTop, 0 < R ∧ C * Real.exp (-(η₀ * R ^ 2)) < ε / 3 ∧
      dist (∫ z, cutoff R (ι2 (Ψ z)) * Real.exp (-Rz z) ∂Γ) (∫ z, Real.exp (-Rz z) ∂Γ) < ε / 3 :=
    (eventually_gt_atTop 0).and ((htail0.eventually (gt_mem_nhds (by linarith))).and
      (Metric.tendsto_nhds.1 hb _ (by linarith)))
  obtain ⟨R, hR0, hR1, hR2⟩ := hev.exists
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 (hc R hR0) (ε / 3) (by linarith)
  refine ⟨N0, fun N hN => ?_⟩
  have h1 := hdiff R hR0 N
  have h2 := hN0 N hN
  rw [Real.dist_eq] at h2 hR2 ⊢
  have t1 := abs_sub_le (∫ x, fN N x ∂Γ) (∫ x, cutoff R (ι2 (P N x)) * fN N x ∂Γ) (∫ z, Real.exp (-Rz z) ∂Γ)
  have t2 := abs_sub_le (∫ x, cutoff R (ι2 (P N x)) * fN N x ∂Γ)
    (∫ z, cutoff R (ι2 (Ψ z)) * Real.exp (-Rz z) ∂Γ) (∫ z, Real.exp (-Rz z) ∂Γ)
  show |∫ x, fN N x ∂Γ - ∫ z, Real.exp (-Rz z) ∂Γ| < ε
  linarith

end NlsGge.Signed.Periodic.FP06HC

namespace NlsGge.Signed.Periodic.FP06HC

/-- FP-06 (rev3 literal, as `FP06Statement`) conditional only on ¶1, ¶2 and the localized identification (FP-14, `G≡1`). -/
theorem fp06Statement_of_localized (hG1 : FP06LikelihoodIdentification) (hG2 : FP06LikelihoodInProbability)
    (hloc : FP06LocalizedNormalizer) : NlsGge.Signed.Periodic.FixedChargeRoot.FP06Statement :=
  NlsGge.Signed.Periodic.fp06Statement_of_gaps hG1 hG2 (normalizerLimit_of_localized hloc)

/-- FP-11, same three named propositions -/
theorem fp11_of_localized (hG1 : FP06LikelihoodIdentification) (hG2 : FP06LikelihoodInProbability)
    (hloc : FP06LocalizedNormalizer) : NlsGge.Signed.Periodic.FP11Statement :=
  NlsGge.Signed.Periodic.FixedChargeRoot.fixed_charge_reference_reserve_of_FP06
    (fp06Statement_of_localized hG1 hG2 hloc)

end NlsGge.Signed.Periodic.FP06HC
