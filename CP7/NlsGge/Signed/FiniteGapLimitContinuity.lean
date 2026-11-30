import NlsGge.Signed.FiniteGapLimitNorm
import NlsGge.Signed.FiniteGapLimitPsi
import NlsGge.Signed.FiniteGapLimitAux
import NlsGge.Signed.SpectralRemainderBound

/-! ===== Round 94 (hard-chain; FP-04 ownership transferred from static), part A.
Continuity of the coordinate map `Ψ` on `H` (IN-WEIGHTED-BIRKHOFF analytic inverse + weight comparison), and the
remainder `Rz z = R_{S,L}(Φ_L⁻¹ z)` on `H`: genuine nonnegative absolutely convergent series at EVERY `z` (FP-03 clause
1, the weighted summability being membership `Ψ z ∈ H`), continuity of `Rz` on `H` (FP-03 clause 2 + continuity of
`Ψ`), measurability, integrability of `e^{-Rz}` and `0 < Z ≤ 1`.  Frozen static modules are imported, not edited. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FP04HC
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.InfiniteVolume NlsGge.Birkhoff
open NlsGge.GKDefinitionDesign NlsGge.Probability NlsGge.Signed.Periodic.FiniteGap
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.SpectralFoundations

section A
variable {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

theorem cm_hasSum (L s : ℝ) (x : GaussianHilbert (evenSeries σ) L s) :
    HasSum (fun n : ℤ => cmPhysicalAmbientWeight (evenSeries σ) L s n *
      ‖cmPhysicalCoefficients (evenSeries σ) L s x n‖ ^ 2) (‖x‖ ^ 2) :=
  weightedHilbert_hasSum (cmPhysicalAmbientWeight (evenSeries σ) L s)
    (show WeightedHilbert (cmPhysicalAmbientWeight (evenSeries σ) L s) from x)

theorem cm_coeff_sub (L s : ℝ) (x y : GaussianHilbert (evenSeries σ) L s) (n : ℤ) :
    cmPhysicalCoefficients (evenSeries σ) L s (x - y) n =
      cmPhysicalCoefficients (evenSeries σ) L s x n - cmPhysicalCoefficients (evenSeries σ) L s y n := rfl

/-- the weighted physical weight of FP-03 is the Cameron–Martin ambient weight -/
theorem convexSobolevWeight_eq (hp : 2 < p) (hσ : IsConvexReference p b σ) (L s : ℝ) (n : ℤ) :
    (convexSobolevWeight (by linarith : (0 : ℝ) < p) hσ s).toFun (freq L n) =
      cmPhysicalAmbientWeight (evenSeries σ) L s n := rfl

/-- `Ψ` is continuous on `H` -/
theorem psi_continuous (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) :
    Continuous Ψ := by
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨⟨T, Tinv, -, hTinv, -, hATinv, -, -⟩, -⟩ :=
    weighted_birkhoff_smoothing hp (div_pos hb hL) (scaled_convexReference hp hb hσ L hL).1 hs1 hs2
  obtain ⟨F, hFc, hF⟩ := psi_forward hp hb hσ L hL s hs0
  have hAc : Continuous (fun x => Tinv (F x)) := (continuousOn_univ.mp hATinv.continuousOn).comp hFc
  have hA : ∀ x n, ((Tinv (F x) : PsiSpace hp hb hσ L hL s) : ℤ → ℂ) n =
      fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ x)) n := by
    intro x n
    have hz : ((F x : PsiSpace hp hb hσ L hL s) : ℤ → ℂ) = ⇑((Real.sqrt L : ℂ) • ℓ x) := by
      funext m
      rw [hF, lp.coeFn_smul, Pi.smul_apply, hℓ, smul_eq_mul]
    rw [hTinv, hz, actualTinv38_lp]
  obtain ⟨C, hC, hCw⟩ := psi_weights hp hb hσ L hL s hs0
  have heven : ∀ n, cmPhysicalAmbientWeight (evenSeries σ) L s (-n) = cmPhysicalAmbientWeight (evenSeries σ) L s n :=
    cmWeight_even (evenSeries σ) (fun r => evenSeries_even σ r) L s
  -- the key bound
  have hbound : ∀ z z0, ‖Ψ z - Ψ z0‖ ^ 2 ≤ (L⁻¹ * C) * ‖Tinv (F z) - Tinv (F z0)‖ ^ 2 := by
    intro z z0
    set D : PsiSpace hp hb hσ L hL s := Tinv (F z) - Tinv (F z0) with hD
    have h1 := cm_hasSum (σ := σ) L s (Ψ z - Ψ z0)
    have h2 := weightedHilbert_hasSum _ D
    have h3 := ((Equiv.neg ℤ).hasSum_iff.mpr h2).mul_left (L⁻¹ * C)
    refine hasSum_le (fun n => ?_) h1 h3
    have hc : cmPhysicalCoefficients (evenSeries σ) L s (Ψ z - Ψ z0) n =
        -((Real.sqrt L : ℂ)⁻¹ * (D : ℤ → ℂ) (-n)) := by
      rw [cm_coeff_sub, hΨ, hΨ, ← hA, ← hA]
      show _ = -((Real.sqrt L : ℂ)⁻¹ * (((Tinv (F z) : PsiSpace hp hb hσ L hL s) : ℤ → ℂ) (-n) -
        ((Tinv (F z0) : PsiSpace hp hb hσ L hL s) : ℤ → ℂ) (-n)))
      ring
    rw [hc]
    simp only [Function.comp_apply, Equiv.neg_apply, norm_neg, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L), mul_pow, inv_pow, Real.sq_sqrt hL.le]
    have hw := (hCw (-n)).2
    rw [heven] at hw
    have hL' : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
    have hn := sq_nonneg ‖(D : ℤ → ℂ) (-n)‖
    calc cmPhysicalAmbientWeight (evenSeries σ) L s n * (L⁻¹ * ‖(D : ℤ → ℂ) (-n)‖ ^ 2)
        ≤ (C * (convexEWeight (by linarith : (0 : ℝ) < p) (scaled_convexReference hp hb hσ L hL).1 s).toFun
            (freq 1 (-n))) * (L⁻¹ * ‖(D : ℤ → ℂ) (-n)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hw (mul_nonneg hL' hn)
      _ = _ := by ring
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hK : 0 ≤ L⁻¹ * C := mul_nonneg (inv_nonneg.mpr hL.le) hC.le
  have hT : Tendsto (fun z => ‖Tinv (F z) - Tinv (F z0)‖) (𝓝 z0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hAc.tendsto z0)
  have hT2 : Tendsto (fun z => Real.sqrt (L⁻¹ * C) * ‖Tinv (F z) - Tinv (F z0)‖) (𝓝 z0) (𝓝 0) := by
    simpa using hT.const_mul (Real.sqrt (L⁻¹ * C))
  refine squeeze_zero (fun z => norm_nonneg _) (fun z => ?_) hT2
  have hb2 := hbound z z0
  rw [← Real.sqrt_sq (norm_nonneg (Ψ z - Ψ z0)), ← Real.sqrt_sq (norm_nonneg (Tinv (F z) - Tinv (F z0))),
    ← Real.sqrt_mul hK]
  exact Real.sqrt_le_sqrt hb2

/-- FP-03 clause 1 at every `z` (the weighted summability is `Ψ z ∈ H`) -/
theorem remainder_props (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)))
    (z : GaussianHilbert (evenSeries σ) L s) :
    (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
          actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) MeasureTheory.volume
          (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
          (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
      Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧
      0 ≤ remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) := by
  have hFP := (CP7FP03Probe.spectral_remainder_bound hp hb hσ hs1 hs2).2 L hL
  have hsum : Summable (fun n : ℤ => (convexSobolevWeight (by linarith : (0 : ℝ) < p) hσ s).toFun (freq L n) *
      ‖CP7FP03Probe.physicalCoeffs L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n‖ ^ 2) := by
    have h := (cm_hasSum (σ := σ) L s (Ψ z)).summable
    refine h.congr fun n => ?_
    rw [hΨ]
    rfl
  obtain ⟨h1, h2, -, -, -, -, h7⟩ := hFP.1 _ hsum
  exact ⟨h1, h2, h7⟩

/-- `Rz` is continuous on `H` (FP-03 clause 2 + continuity of `Ψ`) -/
theorem remainder_continuous (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) :
    Continuous (fun z => remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) := by
  have hFP := (CP7FP03Probe.spectral_remainder_bound hp hb hσ hs1 hs2).2 L hL
  have hΨc := psi_continuous hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ
  have hsum : ∀ z, Summable (fun n : ℤ => (convexSobolevWeight (by linarith : (0 : ℝ) < p) hσ s).toFun (freq L n) *
      ‖CP7FP03Probe.physicalCoeffs L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n‖ ^ 2) := by
    intro z
    have h := (cm_hasSum (σ := σ) L s (Ψ z)).summable
    refine h.congr fun n => ?_
    rw [hΨ]
    rfl
  have hdist : ∀ z z0, ∑' n : ℤ, (convexSobolevWeight (by linarith : (0 : ℝ) < p) hσ s).toFun (freq L n) *
      ‖CP7FP03Probe.physicalCoeffs L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z) -
        physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z0)) n‖ ^ 2 = ‖Ψ z - Ψ z0‖ ^ 2 := by
    intro z z0
    rw [← (cm_hasSum (σ := σ) L s (Ψ z - Ψ z0)).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [cm_coeff_sub, hΨ, hΨ]
    show _ * ‖-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z) -
        physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z0)) (-n))‖ ^ 2 = _
    have e : fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z) -
        physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z0)) (-n) =
        fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n) -
          fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z0)) (-n) := by
      unfold fourierSeq38
      rw [map_sub]
      rfl
    rw [e]
    congr 2
    ring
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := hFP.2.1 _ (hsum z0) ε hε
  have hc := Metric.continuousAt_iff.mp (hΨc.continuousAt (x := z0)) (Real.sqrt δ) (Real.sqrt_pos.mpr hδ)
  obtain ⟨η, hη, hηc⟩ := hc
  refine ⟨η, hη, fun z hz => ?_⟩
  have h1 := hηc hz
  rw [dist_eq_norm] at h1
  have h2 : ‖Ψ z - Ψ z0‖ ^ 2 < δ := by
    have := pow_lt_pow_left₀ h1 (norm_nonneg _) (two_ne_zero)
    rwa [Real.sq_sqrt hδ.le] at this
  have h3 := hδε _ (hsum z) (by rw [hdist]; exact h2)
  rw [Real.dist_eq]
  exact h3

end A

end NlsGge.Signed.Periodic.FP04HC
