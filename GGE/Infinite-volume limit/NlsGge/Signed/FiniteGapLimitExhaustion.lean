import NlsGge.Signed.FiniteGapLimitContinuity

set_option autoImplicit false
noncomputable section

/-! ===== Round 94 (hard-chain), part B: exhaustion.  Coordinate projections of an increasing exhaustion converge
in `H`; the remainder along the projections converges at every input; the relative finite-gap normalizers converge
to `Z = ∫ e^{-Rz} dΓ` (dominated convergence, integrand in `(0,1]`). -/

namespace NlsGge.Signed.Periodic.FP04HC
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.InfiniteVolume NlsGge.Birkhoff
open NlsGge.GKDefinitionDesign NlsGge.Probability NlsGge.Signed.Periodic.FiniteGap
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.SpectralFoundations
open MeasureTheory Filter Topology

section B
variable {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

theorem coeff_proj (L s : ℝ) (Λ : Finset ℤ) (x : GaussianHilbert (evenSeries σ) L s) (n : ℤ) :
    cmPhysicalCoefficients (evenSeries σ) L s
        (weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) Λ x) n =
      if n ∈ Λ then cmPhysicalCoefficients (evenSeries σ) L s x n else 0 :=
  weightedRealProjection_apply (cmPhysicalAmbientWeight (evenSeries σ) L s) Λ x n

/-- projections along an increasing exhaustion converge in `H` -/
theorem proj_tendsto (L s : ℝ) (Λ : ℕ → Finset ℤ) (hΛ : Monotone Λ) (hcov : ∀ n : ℤ, ∃ k, n ∈ Λ k)
    (x : GaussianHilbert (evenSeries σ) L s) :
    Tendsto (fun k => weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) (Λ k) x)
      atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hw : ∀ n, 0 ≤ cmPhysicalAmbientWeight (evenSeries σ) L s n := fun n =>
    ((cmPhysicalAmbientWeight_pos (evenSeries σ) L s).out n).le
  have hsq : ∀ k, ‖weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) (Λ k) x - x‖ ^ 2 =
      ∑' n : ℤ, (if n ∈ Λ k then 0 else cmPhysicalAmbientWeight (evenSeries σ) L s n *
        ‖cmPhysicalCoefficients (evenSeries σ) L s x n‖ ^ 2) := by
    intro k
    rw [← (cm_hasSum (σ := σ) L s _).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [cm_coeff_sub, coeff_proj]
    split_ifs <;> simp
  have hsum : Summable (fun n : ℤ => cmPhysicalAmbientWeight (evenSeries σ) L s n *
      ‖cmPhysicalCoefficients (evenSeries σ) L s x n‖ ^ 2) := (cm_hasSum (σ := σ) L s x).summable
  have hlim : Tendsto (fun k => ∑' n : ℤ, (if n ∈ Λ k then 0 else cmPhysicalAmbientWeight (evenSeries σ) L s n *
      ‖cmPhysicalCoefficients (evenSeries σ) L s x n‖ ^ 2)) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun k n => if n ∈ Λ k then 0 else cmPhysicalAmbientWeight (evenSeries σ) L s n *
        ‖cmPhysicalCoefficients (evenSeries σ) L s x n‖ ^ 2) (g := fun _ => (0 : ℝ))
      (bound := fun n => cmPhysicalAmbientWeight (evenSeries σ) L s n *
        ‖cmPhysicalCoefficients (evenSeries σ) L s x n‖ ^ 2) hsum (fun n => ?_)
      (Eventually.of_forall fun k n => ?_)
    · simpa using h
    · obtain ⟨k0, hk0⟩ := hcov n
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k0] with k hk
      rw [if_pos (hΛ hk hk0)]
    · split_ifs
      · simp only [norm_zero]; exact mul_nonneg (hw n) (sq_nonneg _)
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw n) (sq_nonneg _))]
  have h2 : Tendsto (fun k => ‖weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s)
      (Λ k) x - x‖ ^ 2) atTop (𝓝 0) := by
    simp only [hsq]; exact hlim
  have h3 := h2.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h3
  exact h3

/-- the relative finite-gap normalizers converge to `Z` along every exhaustion -/
theorem relNorm_tendsto (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s)) [IsProbabilityMeasure Γ]
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)))
    (Λ : ℕ → Finset ℤ) (hΛ : Monotone Λ) (hcov : ∀ n : ℤ, ∃ k, n ∈ Λ k)
    (hE : ∀ k, FiniteGapEnergySummable σ L hL (Λ k)) :
    Tendsto (fun k => finiteGapRelNorm σ L hL (Λ k) (hE k)) atTop
      (𝓝 (∫ z, Real.exp (-remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) ∂Γ)) := by
  set Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
    remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) with hRz
  have hRc : Continuous Rz := remainder_continuous hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ
  have hR0 : ∀ z, 0 ≤ Rz z := fun z => (remainder_props hp hb hσ L hL s hs1 hs2 ℓ Ψ hΨ z).2.2
  set P : ℕ → GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s := fun k =>
    weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) (Λ k) with hP
  have heq : ∀ k, finiteGapRelNorm σ L hL (Λ k) (hE k) = ∫ z, Real.exp (-Rz (P k z)) ∂Γ := fun k =>
    (finiteGap_relNorm_eq hp hb hσ L hL s Γ hΓm ℓ hℓ (Λ k) (hE k)).2.2
  simp only [heq]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_) (integrable_const 1)
    (fun k => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · exact (Real.continuous_exp.comp ((hRc.comp
      (weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) (Λ k)).continuous).neg)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact hR0 _
  · have h := (Real.continuous_exp.comp hRc.neg).continuousAt.tendsto.comp (proj_tendsto L s Λ hΛ hcov z)
    exact h

end B

end NlsGge.Signed.Periodic.FP04HC

/-! ===== Round 94 (hard-chain), part C: the finite-gap coordinate laws in `H` and their weak limit.
`∫ g d(finiteGapCoordinateMeasure) = (Z^{fg}_{rel})⁻¹ ∫ g(P_Λ-coordinates) e^{-R(Φ_L⁻¹ P_Λ z)} dΓ` (energy identity +
Gaussian density, as in the frozen `finiteGap_relNorm_eq`), hence weak convergence of the `H`-valued laws
`(Ψ∘e_k)_# (coordinate measure)` to `μ` along every exhaustion, against every bounded continuous test. -/

namespace NlsGge.Signed.Periodic.FP04HC
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.InfiniteVolume NlsGge.Birkhoff
open NlsGge.GKDefinitionDesign NlsGge.Probability NlsGge.Signed.Periodic.FiniteGap
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.SpectralFoundations
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

section C
variable {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

theorem coordMeasure_integral (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (Λ : Finset ℤ) (hE : FiniteGapEnergySummable σ L hL Λ)
    (hpos : 0 < finiteGapPartition σ L hL Λ hE) (hfin : finiteGapPartition σ L hL Λ hE < ⊤)
    (g : (Λ → ℂ) → ℝ) (hgm : Measurable g) :
    ∫ ζ, g ζ ∂(finiteGapCoordinateMeasure σ L hL Λ hE hpos hfin) =
      (finiteGapRelNorm σ L hL Λ hE)⁻¹ * ∫ z, g (activeCoords L s Λ z) *
        Real.exp (-remainderLFP (evenSeries σ) L (unitChartL2 L Λ (activeCoords L s Λ z))) ∂Γ := by
  set Rc : (Λ → ℂ) → ℝ := fun ζ => remainderLFP (evenSeries σ) L (unitChartL2 L Λ ζ) with hRc
  set a : Λ → ℝ := fun i => evenSeries σ (2 * Real.pi * (i : ℤ) / L) with ha
  have hapos : ∀ i, 0 < a i := fun i => (Fact.out : ∀ ξ : ℝ, 0 < evenSeries σ ξ) _
  have hpi := Real.pi_pos
  have hmap := activeCoords_map (σ := σ) L s Λ Γ hΓm
  have hmeasA := measurable_activeCoords (σ := σ) L s Λ
  have hRceq : ∀ ζ, Rc ζ = finiteGapEnergy σ L hL Λ hE ζ - ∑ i : Λ, a i * ‖ζ i‖ ^ 2 :=
    fun ζ => (remainder_identity hp hb hσ L hL Λ ζ).2
  have hEm := measurable_finiteGapEnergy σ L hL Λ hE
  have hRcm : Measurable Rc := by
    have : Rc = fun ζ => finiteGapEnergy σ L hL Λ hE ζ - ∑ i : Λ, a i * ‖ζ i‖ ^ 2 := funext hRceq
    rw [this]
    exact hEm.sub (by fun_prop)
  set pdf : (Λ → ℂ) → ℝ := fun ζ => ∏ i : Λ, (a i / Real.pi) * Real.exp (-a i * ‖ζ i‖ ^ 2) with hpdf
  have hden : NlsGge.Measure.finiteComplexGaussian a =
      (volume : Measure (Λ → ℂ)).withDensity (fun ζ => ENNReal.ofReal (pdf ζ)) :=
    NlsGge.Measure.finiteComplexGaussian_density a hapos
  have hpdfm : Measurable pdf := NlsGge.Measure.measurable_finiteGaussianPDF a
  have hpdfnn : ∀ ζ, 0 ≤ pdf ζ := fun ζ => Finset.prod_nonneg fun i _ =>
    mul_nonneg (div_nonneg (hapos i).le hpi.le) (Real.exp_pos _).le
  set C : ℝ := ∏ i : Λ, a i / Real.pi with hC
  have hCpos : 0 < C := Finset.prod_pos fun i _ => div_pos (hapos i) hpi
  have hprod : ∀ ζ, pdf ζ * Real.exp (-Rc ζ) = C * Real.exp (-finiteGapEnergy σ L hL Λ hE ζ) := by
    intro ζ
    have e1 : pdf ζ = C * Real.exp (-∑ i : Λ, a i * ‖ζ i‖ ^ 2) := by
      simp only [hpdf, hC]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, hRceq ζ, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hdens : Measurable (fun ζ : Λ → ℂ => ENNReal.ofReal (pdf ζ)) :=
    ENNReal.measurable_ofReal.comp hpdfm
  have hsm : ∀ ζ, (ENNReal.ofReal (pdf ζ)).toReal = pdf ζ := fun ζ => ENNReal.toReal_ofReal (hpdfnn ζ)
  -- right-hand integral
  have hR : ∫ z, g (activeCoords L s Λ z) * Real.exp (-Rc (activeCoords L s Λ z)) ∂Γ =
      C * ∫ ζ, Real.exp (-finiteGapEnergy σ L hL Λ hE ζ) * g ζ := by
    have hm : AEStronglyMeasurable (fun ζ => g ζ * Real.exp (-Rc ζ))
        (Measure.map (activeCoords (σ := σ) L s Λ) Γ) :=
      (hgm.mul (Real.measurable_exp.comp hRcm.neg)).aestronglyMeasurable
    rw [← integral_map (f := fun ζ => g ζ * Real.exp (-Rc ζ)) hmeasA.aemeasurable hm, hmap, hden,
      integral_withDensity_eq_integral_toReal_smul hdens (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [hsm, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1
    funext ζ
    linear_combination (g ζ) * hprod ζ
  -- left-hand integral
  have hdm : Measurable (fun ζ : Λ → ℂ => ENNReal.ofReal (finiteGapDensity σ L hL Λ hE ζ)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hEm.neg)
  have hL1 : ∫ ζ, g ζ ∂(finiteGapCoordinateMeasure σ L hL Λ hE hpos hfin) =
      ((finiteGapPartition σ L hL Λ hE)⁻¹).toReal * ∫ ζ, Real.exp (-finiteGapEnergy σ L hL Λ hE ζ) * g ζ := by
    unfold finiteGapCoordinateMeasure
    rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hdm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), smul_eq_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [finiteGapDensity, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  -- the relative normalizer
  have hrel : finiteGapRelNorm σ L hL Λ hE = (finiteGapPartition σ L hL Λ hE).toReal * C := by
    unfold finiteGapRelNorm
    have hP : ∏ n ∈ Λ, (Real.pi / evenSeries σ (2 * Real.pi * n / L)) = ∏ i : Λ, Real.pi / a i :=
      (Finset.prod_coe_sort Λ (fun n => Real.pi / evenSeries σ (2 * Real.pi * n / L))).symm
    have hC' : C = (∏ i : Λ, Real.pi / a i)⁻¹ := by
      simp only [hC]
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ => (inv_div _ _).symm
    rw [hP, hC', div_eq_mul_inv]
  have hZr : 0 < (finiteGapPartition σ L hL Λ hE).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [hL1, hR, hrel, ENNReal.toReal_inv]
  field_simp

end C

end NlsGge.Signed.Periodic.FP04HC

/-! ===== Round 94 (hard-chain), part D: weak convergence of the `H`-valued finite-gap laws to `μ`. -/

namespace NlsGge.Signed.Periodic.FP04HC
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.InfiniteVolume NlsGge.Birkhoff
open NlsGge.GKDefinitionDesign NlsGge.Probability NlsGge.Signed.Periodic.FiniteGap
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.SpectralFoundations
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

section D
variable {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

theorem measurable_embed (L s : ℝ) (Λ : Finset ℤ) (e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s)
    (he : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (e z) n = extZeroFun Λ z n) : Measurable e := by
  refine measurable_of_coord (evenSeries σ) L s e fun n => ?_
  have : (fun z => cmPhysicalCoefficients (evenSeries σ) L s (e z) n) = fun z => extZeroFun Λ z n :=
    funext fun z => he z n
  rw [this]
  unfold extZeroFun
  split_ifs with h
  · exact measurable_pi_apply _
  · exact measurable_const

theorem embed_activeCoords (L s : ℝ) (Λ : Finset ℤ) (e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s)
    (he : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (e z) n = extZeroFun Λ z n)
    (x : GaussianHilbert (evenSeries σ) L s) :
    e (activeCoords L s Λ x) = weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) Λ x := by
  apply (measurableEmbedding_cmPhysicalCoefficients (evenSeries σ) L s).injective
  funext n
  rw [he, coeff_proj]
  unfold extZeroFun activeCoords
  split_ifs <;> rfl

/-- `∫ G dμ = Z⁻¹ ∫ G(Ψ z) e^{-Rz z} dΓ` -/
theorem integral_mu (L s : ℝ) (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s) (hΨm : Measurable Ψ)
    (Rz : GaussianHilbert (evenSeries σ) L s → ℝ) (hRm : Measurable Rz) (Z : ℝ) (hZ : 0 < Z)
    (G : GaussianHilbert (evenSeries σ) L s → ℝ) (hGc : Continuous G) :
    ∫ x, G x ∂(Measure.map Ψ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z)))) =
      Z⁻¹ * ∫ z, G (Ψ z) * Real.exp (-Rz z) ∂Γ := by
  have hρ : Measurable (fun z => ENNReal.ofReal (Real.exp (-Rz z))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hRm.neg)
  rw [integral_map hΨm.aemeasurable hGc.aestronglyMeasurable, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hρ (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]

/-- **weak convergence of the finite-gap laws in `H`** (against every bounded continuous test) -/
theorem weak_tendsto_H (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s)) [IsProbabilityMeasure Γ]
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)))
    (Λ : ℕ → Finset ℤ) (hΛ : Monotone Λ) (hcov : ∀ n : ℤ, ∃ k, n ∈ Λ k)
    (hE : ∀ k, FiniteGapEnergySummable σ L hL (Λ k))
    (hpos : ∀ k, 0 < finiteGapPartition σ L hL (Λ k) (hE k))
    (hfin : ∀ k, finiteGapPartition σ L hL (Λ k) (hE k) < ⊤)
    (e : ∀ k, (Λ k → ℂ) → GaussianHilbert (evenSeries σ) L s)
    (he : ∀ k z n, cmPhysicalCoefficients (evenSeries σ) L s (e k z) n = extZeroFun (Λ k) z n)
    (G : GaussianHilbert (evenSeries σ) L s → ℝ) (hGc : Continuous G) (B : ℝ) (hGb : ∀ x, |G x| ≤ B) :
    Tendsto (fun k => ∫ x, G x ∂(Measure.map (fun z => Ψ (e k z))
        (finiteGapCoordinateMeasure σ L hL (Λ k) (hE k) (hpos k) (hfin k))))
      atTop (𝓝 (∫ x, G x ∂(Measure.map Ψ ((ENNReal.ofReal (∫ z, Real.exp (-remainderLFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) ∂Γ))⁻¹ •
        Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-remainderLFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)))))))) := by
  set Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
    remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) with hRz
  have hRc : Continuous Rz := remainder_continuous hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ
  have hR0 : ∀ z, 0 ≤ Rz z := fun z => (remainder_props hp hb hσ L hL s hs1 hs2 ℓ Ψ hΨ z).2.2
  have hΨc := psi_continuous hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ
  obtain ⟨hZpos, -⟩ := NlsGge.Signed.FiniteGapAux.normalizer_pos_le_one Γ hRc.measurable.aemeasurable
    (Eventually.of_forall hR0)
  set Z := ∫ z, Real.exp (-Rz z) ∂Γ with hZ
  set P : ℕ → GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s := fun k =>
    weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) (Λ k) with hP
  have hlaw : ∀ k, ∫ x, G x ∂(Measure.map (fun z => Ψ (e k z))
      (finiteGapCoordinateMeasure σ L hL (Λ k) (hE k) (hpos k) (hfin k))) =
      (finiteGapRelNorm σ L hL (Λ k) (hE k))⁻¹ * ∫ z, G (Ψ (P k z)) * Real.exp (-Rz (P k z)) ∂Γ := by
    intro k
    have hem := measurable_embed L s (Λ k) (e k) (he k)
    rw [integral_map (φ := fun z => Ψ (e k z)) (hΨc.measurable.comp hem).aemeasurable hGc.aestronglyMeasurable]
    rw [coordMeasure_integral hp hb hσ L hL s Γ hΓm (Λ k) (hE k) (hpos k) (hfin k)
      (fun ζ => G (Ψ (e k ζ))) (hGc.measurable.comp (hΨc.measurable.comp hem))]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [embed_activeCoords L s (Λ k) (e k) (he k) z, ← projected_field (σ := σ) L s (Λ k) ℓ hℓ z]
  simp only [hlaw]
  rw [integral_mu L s Γ Ψ hΨc.measurable Rz hRc.measurable Z hZpos G hGc]
  refine ((relNorm_tendsto hp hb hσ L hL s hs1 hs2 Γ hΓm ℓ hℓ Ψ hΨ Λ hΛ hcov hE).inv₀ hZpos.ne').mul ?_
  refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun k => ?_) (integrable_const B)
    (fun k => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · exact ((hGc.comp (hΨc.comp (weightedRealProjectionContinuous
      (cmPhysicalAmbientWeight (evenSeries σ) L s) (Λ k)).continuous)).mul
      (Real.continuous_exp.comp (hRc.comp (weightedRealProjectionContinuous
        (cmPhysicalAmbientWeight (evenSeries σ) L s) (Λ k)).continuous).neg)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-Rz (P k z)) ≤ 1 := by rw [Real.exp_le_one_iff, neg_nonpos]; exact hR0 _
    have h2 := hGb (Ψ (P k z))
    have h3 : 0 ≤ |G (Ψ (P k z))| := abs_nonneg _
    nlinarith [Real.exp_pos (-Rz (P k z))]
  · have hpt := proj_tendsto L s Λ hΛ hcov z
    exact ((hGc.comp hΨc).continuousAt.tendsto.comp hpt).mul
      ((Real.continuous_exp.comp hRc.neg).continuousAt.tendsto.comp hpt)

end D

end NlsGge.Signed.Periodic.FP04HC
