import NlsGge.Signed.FourierLikelihoodRemainderTilde


/-! ===== FP-06 prop 1, item (b) (hard-chain2, part G).
* `reflectSeq c = (n ↦ −c(−n))` preserves every countable complex Gaussian with even rates (proof pattern of the
  unbuilt `Birkhoff.countableComplexGaussian_map_reflect38`, re-proved here from Mathlib `infinitePi_map_pi`,
  `infinitePi_map_piCongrLeft` and the built `complexGaussian_map_neg`).
* `ρ : H → H` with `coeff (ρ y) = reflectSeq (coeff y)`: measurable, involutive, `Γ.map ρ = Γ`.
* At period one, the IN-GAUSSIAN-JACOBIAN coefficient formula for `T.symm` gives `Ψ = ρ ∘ T.symm` (here ρ' = id).
* Pushforward calculus: `Γ.map Ψ = (J∘ρ)Γ` and `Ψ_#((h∘Ψ)Γ) = h·Ψ_#Γ`.
* `identification_unit`: prop 1's conclusion at `L = 1` from the IN-GAUSSIAN-JACOBIAN-type data
  (`Tinv` measurable with that coefficient formula, `Γ.map Tinv = J Γ`, `J` a.e.-measurable, `J > 0` a.e.), with
  `f = e^{−R̃}·(J̃∘ρ)` (`R̃` from part F, `J̃` a measurable version of `J`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FP06HC
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.InfiniteVolume NlsGge.Birkhoff
open NlsGge.GKDefinitionDesign NlsGge.Probability NlsGge.Signed.Periodic.FiniteGap
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.SpectralFoundations NlsGge.Signed.Periodic.FP04HC

/-- `c ↦ (n ↦ −c(−n))` -/
def reflectSeq (c : ℤ → ℂ) : ℤ → ℂ := fun n => -c (-n)

theorem measurable_reflectSeq : Measurable reflectSeq :=
  measurable_pi_iff.2 fun n => (measurable_pi_apply (-n)).neg

theorem countableComplexGaussian_map_reflectSeq (q : ℤ → ℝ) (hq : ∀ n, q (-n) = q n) :
    (NlsGge.Measure.countableComplexGaussian q).map reflectSeq = NlsGge.Measure.countableComplexGaussian q := by
  have h1 := Measure.infinitePi_map_pi (μ := fun n : ℤ => NlsGge.Measure.complexGaussian (q n))
    (Y := fun _ : ℤ => ℂ) (f := fun _ (z : ℂ) => -z) (fun _ => measurable_neg)
  have h2 := Measure.infinitePi_map_piCongrLeft (μ := fun n : ℤ => NlsGge.Measure.complexGaussian (q n))
    (X := fun _ : ℤ => ℂ) (Equiv.neg ℤ)
  simp only [NlsGge.Measure.complexGaussian_map_neg] at h1
  have hq' : (fun i : ℤ => NlsGge.Measure.complexGaussian (q ((Equiv.neg ℤ) i))) =
      fun i => NlsGge.Measure.complexGaussian (q i) := by
    funext i; simp [hq]
  simp only [hq'] at h2
  have hneg : Measurable (fun (z : ℤ → ℂ) (n : ℤ) => -z n) :=
    measurable_pi_iff.2 fun n => (measurable_pi_apply n).neg
  have hrefl : reflectSeq = (MeasurableEquiv.piCongrLeft (fun _ : ℤ => ℂ) (Equiv.neg ℤ)) ∘
      (fun (z : ℤ → ℂ) (n : ℤ) => -z n) := by
    funext z n
    simp [reflectSeq, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  unfold NlsGge.Measure.countableComplexGaussian
  rw [hrefl, ← Measure.map_map
    (MeasurableEquiv.piCongrLeft (fun _ : ℤ => ℂ) (Equiv.neg ℤ)).measurable hneg, h1]
  exact h2

section Rho
variable {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

theorem rho_exists (L s : ℝ) :
    ∃ ρ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s,
      ∀ y, cmPhysicalCoefficients (evenSeries σ) L s (ρ y) = reflectSeq (cmPhysicalCoefficients (evenSeries σ) L s y) := by
  have heven : ∀ n, cmPhysicalAmbientWeight (evenSeries σ) L s (-n) = cmPhysicalAmbientWeight (evenSeries σ) L s n :=
    cmWeight_even (evenSeries σ) (fun r => evenSeries_even σ r) L s
  have h : ∀ y : GaussianHilbert (evenSeries σ) L s, ∃ x : GaussianHilbert (evenSeries σ) L s,
      cmPhysicalCoefficients (evenSeries σ) L s x = reflectSeq (cmPhysicalCoefficients (evenSeries σ) L s y) := by
    intro y
    have hmem : reflectSeq (cmPhysicalCoefficients (evenSeries σ) L s y) ∈
        Set.range (cmPhysicalCoefficients (evenSeries σ) L s) := by
      rw [cmPhysicalCoefficients_range]
      have hs := (cm_hasSum (σ := σ) L s y).summable
      have hs' := (Equiv.neg ℤ).summable_iff.2 hs
      refine hs'.congr fun n => ?_
      simp only [Function.comp_apply, Equiv.neg_apply, reflectSeq, norm_neg, heven]
    exact hmem
  choose ρ hρ using h
  exact ⟨ρ, hρ⟩

variable {L s : ℝ} (ρ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
  (hρ : ∀ y, cmPhysicalCoefficients (evenSeries σ) L s (ρ y) = reflectSeq (cmPhysicalCoefficients (evenSeries σ) L s y))
include hρ

theorem measurable_rho : Measurable ρ := by
  refine measurable_of_coord (evenSeries σ) L s ρ fun n => ?_
  simp only [hρ, reflectSeq]
  exact ((measurable_pi_apply (-n)).comp (continuous_cmPhysicalCoefficients (evenSeries σ) L s).measurable).neg

theorem rho_rho (y : GaussianHilbert (evenSeries σ) L s) : ρ (ρ y) = y := by
  apply cmPhysicalCoefficients_injective (evenSeries σ) L s
  rw [hρ, hρ]
  funext n
  simp [reflectSeq]

theorem map_rho (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L) :
    Γ.map ρ = Γ := by
  have hE := measurableEmbedding_cmPhysicalCoefficients (evenSeries σ) L s
  have hm := measurable_rho ρ hρ
  have hc : (Γ.map ρ).map (cmPhysicalCoefficients (evenSeries σ) L s) =
      Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) := by
    rw [Measure.map_map hE.measurable hm]
    have : cmPhysicalCoefficients (evenSeries σ) L s ∘ ρ = reflectSeq ∘ cmPhysicalCoefficients (evenSeries σ) L s :=
      funext hρ
    rw [this, ← Measure.map_map measurable_reflectSeq hE.measurable, hΓm]
    unfold fourierCoordinateLaw
    refine countableComplexGaussian_map_reflectSeq _ fun n => ?_
    simp only [physicalFrequency]
    rw [show (2 * Real.pi * ((-n : ℤ) : ℝ) / L) = -(2 * Real.pi * (n : ℝ) / L) by push_cast; ring]
    exact evenSeries_even σ _
  rw [← hE.comap_map (Γ.map ρ), hc, hE.comap_map]

end Rho

/-- `Ψ_#((h∘Ψ)Γ) = h·Ψ_#Γ` -/
theorem map_withDensity_comp {X : Type*} [MeasurableSpace X] (Γ : Measure X) (Ψ : X → X) (hΨ : Measurable Ψ)
    (h : X → ℝ≥0∞) (hh : Measurable h) :
    Measure.map Ψ (Γ.withDensity (fun z => h (Ψ z))) = (Γ.map Ψ).withDensity h := by
  ext A hA
  rw [Measure.map_apply hΨ hA, withDensity_apply _ (hΨ hA), withDensity_apply _ hA,
    setLIntegral_map hA hh hΨ]

/-- an involutive `Γ`-preserving `ρ` transports densities: `(gΓ).map ρ = (g∘ρ)Γ` -/
theorem map_withDensity_invol {X : Type*} [MeasurableSpace X] (Γ : Measure X) (ρ : X → X) (hρm : Measurable ρ)
    (hρρ : ∀ y, ρ (ρ y) = y) (hΓ : Γ.map ρ = Γ) (g : X → ℝ≥0∞) (hg : Measurable g) :
    (Γ.withDensity g).map ρ = Γ.withDensity (fun y => g (ρ y)) := by
  ext A hA
  rw [Measure.map_apply hρm hA, withDensity_apply _ (hρm hA), withDensity_apply _ hA]
  conv_rhs => rw [← hΓ]
  rw [setLIntegral_map (f := fun a => g (ρ a)) hA (hg.comp hρm) hρm]
  simp only [hρρ]

section Unit
variable {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

/-- **conjugacy at period one**: the IN-GAUSSIAN-JACOBIAN coefficient formula for `T.symm` gives `Ψ = ρ ∘ T.symm`. -/
theorem psi_eq_rho_comp (s : ℝ)
    (ℓ : GaussianHilbert (evenSeries σ) 1 s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) 1 s x n)
    (Ψ : GaussianHilbert (evenSeries σ) 1 s → GaussianHilbert (evenSeries σ) 1 s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) 1 s (Ψ z) n =
      -((Real.sqrt 1 : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt 1 : ℂ) • ℓ z)) (-n)))
    (ρ : GaussianHilbert (evenSeries σ) 1 s → GaussianHilbert (evenSeries σ) 1 s)
    (hρ : ∀ y, cmPhysicalCoefficients (evenSeries σ) 1 s (ρ y) = reflectSeq (cmPhysicalCoefficients (evenSeries σ) 1 s y))
    (Tinv : GaussianHilbert (evenSeries σ) 1 s → GaussianHilbert (evenSeries σ) 1 s)
    (hT : ∀ x, ∃ u : PhysicalL2, fourierSeq38 u = cmPhysicalCoefficients (evenSeries σ) 1 s x ∧
      cmPhysicalCoefficients (evenSeries σ) 1 s (Tinv x) = fourierSeq38 (physicalInverseBirkhoff (reflectedFourierL2 u)))
    (x : GaussianHilbert (evenSeries σ) 1 s) : Ψ x = ρ (Tinv x) := by
  obtain ⟨u, hu, hTu⟩ := hT x
  have hlu : reflectedFourierL2 u = ℓ x := by
    apply lp.ext
    funext m
    rw [hℓ]
    exact congrFun hu m
  apply cmPhysicalCoefficients_injective (evenSeries σ) 1 s
  funext n
  rw [hΨ, hρ, hTu, ← hlu]
  simp [reflectSeq]

/-- **prop 1 at period one**, from IN-GAUSSIAN-JACOBIAN-type data for `T⁻¹`. -/
theorem identification_unit (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (Γ : Measure (GaussianHilbert (evenSeries σ) 1 s))
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) 1 s) = fourierCoordinateLaw (evenSeries σ) 1)
    (ℓ : GaussianHilbert (evenSeries σ) 1 s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) 1 s x n)
    (Ψ : GaussianHilbert (evenSeries σ) 1 s → GaussianHilbert (evenSeries σ) 1 s) (hΨm : Measurable Ψ)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) 1 s (Ψ z) n =
      -((Real.sqrt 1 : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt 1 : ℂ) • ℓ z)) (-n)))
    (Tinv : GaussianHilbert (evenSeries σ) 1 s → GaussianHilbert (evenSeries σ) 1 s) (hTm : Measurable Tinv)
    (hT : ∀ x, ∃ u : PhysicalL2, fourierSeq38 u = cmPhysicalCoefficients (evenSeries σ) 1 s x ∧
      cmPhysicalCoefficients (evenSeries σ) 1 s (Tinv x) = fourierSeq38 (physicalInverseBirkhoff (reflectedFourierL2 u)))
    (J : GaussianHilbert (evenSeries σ) 1 s → ℝ) (hJm : AEMeasurable J Γ) (hJpos : ∀ᵐ x ∂Γ, 0 < J x)
    (hJac : Γ.map Tinv = Γ.withDensity (fun x => ENNReal.ofReal (J x))) :
    ∃ f : GaussianHilbert (evenSeries σ) 1 s → ℝ, Measurable f ∧ (∀ᵐ x ∂Γ, 0 < f x) ∧
      Measure.map Ψ (Γ.withDensity fun z => ENNReal.ofReal (Real.exp
        (-remainderLFP (evenSeries σ) 1 (physicalInverseBirkhoff ((Real.sqrt 1 : ℂ) • ℓ z))))) =
        Γ.withDensity (fun x => ENNReal.ofReal (f x)) := by
  obtain ⟨ρ, hρ⟩ := rho_exists (σ := σ) 1 s
  have hρm := measurable_rho ρ hρ
  have hρρ := rho_rho ρ hρ
  have hΓρ := map_rho ρ hρ Γ hΓm
  set J' := hJm.mk J with hJ'
  have hJ'm : Measurable J' := hJm.measurable_mk
  have hJJ' : J =ᵐ[Γ] J' := hJm.ae_eq_mk
  have hJ'pos : ∀ᵐ x ∂Γ, 0 < J' x := by filter_upwards [hJpos, hJJ'] with x h1 h2; rwa [← h2]
  have hJ'ρ : ∀ᵐ y ∂Γ, 0 < J' (ρ y) := by
    have : ∀ᵐ x ∂(Γ.map ρ), 0 < J' x := by rw [hΓρ]; exact hJ'pos
    exact ae_of_ae_map hρm.aemeasurable this
  have hRc := continuous_remTilde hp hb hσ 1 one_pos s hs1 hs2 ℓ hℓ
  refine ⟨fun y => J' (ρ y) * Real.exp (-remTilde 1 s ℓ y), (hJ'm.comp hρm).mul
    (Real.measurable_exp.comp hRc.measurable.neg), ?_, ?_⟩
  · filter_upwards [hJ'ρ] with y hy
    exact mul_pos hy (Real.exp_pos _)
  -- Γ.map Ψ = (J'∘ρ) Γ
  have hΨeq : Ψ = ρ ∘ Tinv := funext fun x => psi_eq_rho_comp s ℓ hℓ Ψ hΨ ρ hρ Tinv hT x
  have hmapΨ : Γ.map Ψ = Γ.withDensity (fun y => ENNReal.ofReal (J' (ρ y))) := by
    rw [hΨeq, ← Measure.map_map hρm hTm, hJac, withDensity_congr_ae (hJJ'.mono fun x hx => by rw [hx]),
      map_withDensity_invol Γ ρ hρm hρρ hΓρ _ hJ'm.ennreal_ofReal]
  have hR : (fun z => ENNReal.ofReal (Real.exp
      (-remainderLFP (evenSeries σ) 1 (physicalInverseBirkhoff ((Real.sqrt 1 : ℂ) • ℓ z))))) =
      fun z => (fun y => ENNReal.ofReal (Real.exp (-remTilde 1 s ℓ y))) (Ψ z) := by
    funext z
    rw [remTilde_psi 1 one_pos s ℓ hℓ Ψ hΨ z]
  have hhm : Measurable (fun y => ENNReal.ofReal (Real.exp (-remTilde 1 s ℓ y))) :=
    (Real.measurable_exp.comp hRc.measurable.neg).ennreal_ofReal
  rw [hR, map_withDensity_comp Γ Ψ hΨm _ hhm, hmapΨ,
    ← withDensity_mul Γ (f := fun y => ENNReal.ofReal (J' (ρ y)))
      (g := fun y => ENNReal.ofReal (Real.exp (-remTilde 1 s ℓ y))) (hJ'm.comp hρm).ennreal_ofReal hhm]
  refine withDensity_congr_ae ?_
  filter_upwards [hJ'ρ] with y hy
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul hy.le]

end Unit

end NlsGge.Signed.Periodic.FP06HC
