import NlsGge.Signed.FiniteGapLimit

/-! ===== FP-06 prop 1, item (c) (hard-chain2, part F): `Rz = R̃ ∘ Ψ` with `R̃` CONTINUOUS (hence Borel) on `H`.
`fieldOf ℓ y` is the physical field (unit class) whose orthonormal period-`L` Fourier coefficients are those of
`y ∈ H` (field reconstruction through the isometry `reflectedFourierL2`); `remTilde y = R_{S,L}(fieldOf y)` is the
source's `R_S(𝓕⁻¹ x)`.  Continuity uses FP-03 clause 2 exactly as `FP04HC.remainder_continuous`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FP06HC
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.InfiniteVolume NlsGge.Birkhoff
open NlsGge.GKDefinitionDesign NlsGge.Probability NlsGge.Signed.Periodic.FiniteGap
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.SpectralFoundations NlsGge.Signed.Periodic.FP04HC

section Remainder
variable {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

/-- the physical field with the Fourier coefficients of `y` -/
def fieldOf (L s : ℝ) (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (y : GaussianHilbert (evenSeries σ) L s) : PhysicalL2 :=
  reflectedFourierL2.symm ((Real.sqrt L : ℂ) • squareReflection (ℓ y))

theorem fourierSeq38_fieldOf (L s : ℝ) (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (y : GaussianHilbert (evenSeries σ) L s) (m : ℤ) :
    fourierSeq38 (fieldOf L s ℓ y) m = -((Real.sqrt L : ℂ) * cmPhysicalCoefficients (evenSeries σ) L s y (-m)) := by
  unfold fourierSeq38 fieldOf
  rw [LinearIsometryEquiv.apply_symm_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  show (Real.sqrt L : ℂ) * (-((ℓ y : ℤ → ℂ) (-m))) = _
  rw [hℓ]; ring

theorem physicalCoeffs_fieldOf (L : ℝ) (hL : 0 < L) (s : ℝ)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (y : GaussianHilbert (evenSeries σ) L s) (n : ℤ) :
    CP7FP03Probe.physicalCoeffs L (fieldOf L s ℓ y) n = cmPhysicalCoefficients (evenSeries σ) L s y n := by
  unfold CP7FP03Probe.physicalCoeffs
  rw [fourierSeq38_fieldOf L s ℓ hℓ, neg_neg]
  have h : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hL).ne'
  field_simp

/-- the reconstruction inverts the coefficient formula of `Ψ` -/
theorem fieldOf_psi (L : ℝ) (hL : 0 < L) (s : ℝ)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)))
    (z : GaussianHilbert (evenSeries σ) L s) :
    fieldOf L s ℓ (Ψ z) = physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z) := by
  apply reflectedFourierL2.injective
  apply lp.ext
  funext m
  have h1 := fourierSeq38_fieldOf L s ℓ hℓ (Ψ z) m
  unfold fourierSeq38 at h1
  rw [h1, hΨ, neg_neg]
  have h : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hL).ne'
  show -((Real.sqrt L : ℂ) * -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 _ m)) = fourierSeq38 _ m
  field_simp

/-- `R̃(y) = R_{S,L}(𝓕⁻¹ y)` -/
def remTilde (L s : ℝ) (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (y : GaussianHilbert (evenSeries σ) L s) : ℝ :=
  remainderLFP (evenSeries σ) L (fieldOf L s ℓ y)

theorem remTilde_psi (L : ℝ) (hL : 0 < L) (s : ℝ)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)))
    (z : GaussianHilbert (evenSeries σ) L s) :
    remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) =
      remTilde L s ℓ (Ψ z) := by
  unfold remTilde
  rw [fieldOf_psi L hL s ℓ hℓ Ψ hΨ z]

/-- `R̃` is continuous on `H` (FP-03 clause 2; the weighted coefficients of `fieldOf y` are those of `y`). -/
theorem continuous_remTilde (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n) :
    Continuous (remTilde L s ℓ) := by
  have hFP := (CP7FP03Probe.spectral_remainder_bound hp hb hσ hs1 hs2).2 L hL
  have hsum : ∀ y, Summable (fun n : ℤ => (convexSobolevWeight (by linarith : (0 : ℝ) < p) hσ s).toFun (freq L n) *
      ‖CP7FP03Probe.physicalCoeffs L (fieldOf L s ℓ y) n‖ ^ 2) := by
    intro y
    have h := (cm_hasSum (σ := σ) L s y).summable
    refine h.congr fun n => ?_
    rw [physicalCoeffs_fieldOf L hL s ℓ hℓ]
    rfl
  have hdist : ∀ y y0, ∑' n : ℤ, (convexSobolevWeight (by linarith : (0 : ℝ) < p) hσ s).toFun (freq L n) *
      ‖CP7FP03Probe.physicalCoeffs L (fieldOf L s ℓ y - fieldOf L s ℓ y0) n‖ ^ 2 = ‖y - y0‖ ^ 2 := by
    intro y y0
    rw [← (cm_hasSum (σ := σ) L s (y - y0)).tsum_eq]
    refine tsum_congr fun n => ?_
    have e : CP7FP03Probe.physicalCoeffs L (fieldOf L s ℓ y - fieldOf L s ℓ y0) n =
        CP7FP03Probe.physicalCoeffs L (fieldOf L s ℓ y) n - CP7FP03Probe.physicalCoeffs L (fieldOf L s ℓ y0) n := by
      unfold CP7FP03Probe.physicalCoeffs fourierSeq38
      rw [map_sub]
      show -((Real.sqrt L : ℂ)⁻¹ * ((reflectedFourierL2 (fieldOf L s ℓ y) : ℤ → ℂ) (-n) -
        (reflectedFourierL2 (fieldOf L s ℓ y0) : ℤ → ℂ) (-n))) = _
      ring
    rw [e, physicalCoeffs_fieldOf L hL s ℓ hℓ, physicalCoeffs_fieldOf L hL s ℓ hℓ, cm_coeff_sub]
    rfl
  refine continuous_iff_continuousAt.2 fun y0 => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := hFP.2.1 _ (hsum y0) ε hε
  refine ⟨Real.sqrt δ, Real.sqrt_pos.mpr hδ, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy
  have h2 : ‖y - y0‖ ^ 2 < δ := by
    have := pow_lt_pow_left₀ hy (norm_nonneg _) (two_ne_zero)
    rwa [Real.sq_sqrt hδ.le] at this
  have h3 := hδε _ (hsum y) (by rw [hdist]; exact h2)
  rw [Real.dist_eq]
  exact h3

end Remainder

end NlsGge.Signed.Periodic.FP06HC

