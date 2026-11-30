import NlsGge.Signed.FourierLikelihoodConjugacy
import NlsGge.Signed.FourierLikelihoodLimit
import NlsGge.Signed.PhysicalJacobianBridgeL

/-! FP-06 prop 1 at every period `L > 0` (static2): `identification_L` generalizes hard-chain2's `identification_unit`
(`FourierLikelihoodConjugacy`, `L = 1`), and `fp06Prop1_of_bridgeOne : PhysicalJacobianBridgeOne → FP06LikelihoodIdentification`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FP06HC
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.InfiniteVolume NlsGge.Birkhoff
open NlsGge.GKDefinitionDesign NlsGge.Probability NlsGge.Signed.Periodic.FiniteGap
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.SpectralFoundations NlsGge.Signed.Periodic.FP04HC

section PeriodL
variable {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

theorem psi_eq_rho_comp_L (L s : ℝ)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)))
    (ρ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hρ : ∀ y, cmPhysicalCoefficients (evenSeries σ) L s (ρ y) =
      reflectSeq (cmPhysicalCoefficients (evenSeries σ) L s y))
    (Tinv : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hT : ∀ x, ∃ u : PhysicalL2,
      fourierSeq38 u = (fun n => (Real.sqrt L : ℂ) * cmPhysicalCoefficients (evenSeries σ) L s x n) ∧
      cmPhysicalCoefficients (evenSeries σ) L s (Tinv x) =
        (fun n => (Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff (reflectedFourierL2 u)) n))
    (x : GaussianHilbert (evenSeries σ) L s) : Ψ x = ρ (Tinv x) := by
  obtain ⟨u, hu, hTu⟩ := hT x
  have hlu : reflectedFourierL2 u = (Real.sqrt L : ℂ) • ℓ x := by
    apply lp.ext
    funext m
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hℓ]
    exact congrFun hu m
  apply cmPhysicalCoefficients_injective (evenSeries σ) L s
  funext n
  rw [hΨ, hρ, hTu, ← hlu]
  simp [reflectSeq]

/-- **prop 1 at every period**, from period-`L` IN-GAUSSIAN-JACOBIAN-type data for `T⁻¹`. -/
theorem identification_L (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s) (hΨm : Measurable Ψ)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)))
    (Tinv : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s) (hTm : Measurable Tinv)
    (hT : ∀ x, ∃ u : PhysicalL2,
      fourierSeq38 u = (fun n => (Real.sqrt L : ℂ) * cmPhysicalCoefficients (evenSeries σ) L s x n) ∧
      cmPhysicalCoefficients (evenSeries σ) L s (Tinv x) =
        (fun n => (Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff (reflectedFourierL2 u)) n))
    (J : GaussianHilbert (evenSeries σ) L s → ℝ) (hJm : AEMeasurable J Γ) (hJpos : ∀ᵐ x ∂Γ, 0 < J x)
    (hJac : Γ.map Tinv = Γ.withDensity (fun x => ENNReal.ofReal (J x))) :
    ∃ f : GaussianHilbert (evenSeries σ) L s → ℝ, Measurable f ∧ (∀ᵐ x ∂Γ, 0 < f x) ∧
      Measure.map Ψ (Γ.withDensity fun z => ENNReal.ofReal (Real.exp
        (-remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))))) =
        Γ.withDensity (fun x => ENNReal.ofReal (f x)) := by
  obtain ⟨ρ, hρ⟩ := rho_exists (σ := σ) L s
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
  have hRc := continuous_remTilde hp hb hσ L hL s hs1 hs2 ℓ hℓ
  refine ⟨fun y => J' (ρ y) * Real.exp (-remTilde L s ℓ y), (hJ'm.comp hρm).mul
    (Real.measurable_exp.comp hRc.measurable.neg), ?_, ?_⟩
  · filter_upwards [hJ'ρ] with y hy
    exact mul_pos hy (Real.exp_pos _)
  have hΨeq : Ψ = ρ ∘ Tinv := funext fun x => psi_eq_rho_comp_L L s ℓ hℓ Ψ hΨ ρ hρ Tinv hT x
  have hmapΨ : Γ.map Ψ = Γ.withDensity (fun y => ENNReal.ofReal (J' (ρ y))) := by
    rw [hΨeq, ← Measure.map_map hρm hTm, hJac, withDensity_congr_ae (hJJ'.mono fun x hx => by rw [hx]),
      map_withDensity_invol Γ ρ hρm hρρ hΓρ _ hJ'm.ennreal_ofReal]
  have hR : (fun z => ENNReal.ofReal (Real.exp
      (-remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))))) =
      fun z => (fun y => ENNReal.ofReal (Real.exp (-remTilde L s ℓ y))) (Ψ z) := by
    funext z
    rw [remTilde_psi L hL s ℓ hℓ Ψ hΨ z]
  have hhm : Measurable (fun y => ENNReal.ofReal (Real.exp (-remTilde L s ℓ y))) :=
    (Real.measurable_exp.comp hRc.measurable.neg).ennreal_ofReal
  rw [hR, map_withDensity_comp Γ Ψ hΨm _ hhm, hmapΨ,
    ← withDensity_mul Γ (f := fun y => ENNReal.ofReal (J' (ρ y)))
      (g := fun y => ENNReal.ofReal (Real.exp (-remTilde L s ℓ y))) (hJ'm.comp hρm).ennreal_ofReal hhm]
  refine withDensity_congr_ae ?_
  filter_upwards [hJ'ρ] with y hy
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul hy.le]

end PeriodL


end NlsGge.Signed.Periodic.FP06HC

section FP06Prop1
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Pilot NlsGge.Probability

/-- **FP-06 prop 1 at every `L`**, conditional ONLY on the exact period-one physical Gaussian-Jacobian bridge. -/
theorem fp06Prop1_of_bridgeOne (h1 : PhysicalJacobianBridgeOne) : FP06HC.FP06LikelihoodIdentification := by
  intro p b hp hb σ hσ L hL s hs1 hs2
  have inst : Fact (∀ ξ : ℝ, 0 < NlsGge.Signed.evenSeries σ ξ) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos (by linarith) hσ⟩
  intro coeff Γ ℓ Ψ hΓp hΓm hℓ hΨm hΨ Rz
  obtain ⟨T, J, hφ, hJm, hmap, hpos, hint, hI, hconv⟩ :=
    physicalJacobianBridgeL_of_one h1 p b hp hb σ hσ L hL s hs1 hs2 Γ hΓm
  refine FP06HC.identification_L hp hb hσ L hL s hs1 hs2 Γ hΓm ℓ hℓ Ψ hΨm hΨ T.symm
    T.symm.continuous.measurable (fun x => ?_) J hJm.aemeasurable hpos hmap
  obtain ⟨u, hu1, -, hu3⟩ := hφ x
  exact ⟨u, hu1, hu3⟩

end NlsGge.Signed.Periodic
end FP06Prop1

