import NlsGge.Signed.IdentificationFP05Clauses

/-!
# FP-01 clauses CONDITIONAL on FP-05 (hard-chain, round 41)

Source route (`proof:FP-01`): IN-CONVEXIFICATION gives a convex reference `S = W + a₀ + a₂ r²`; FP-05 with
`P = −a₀ − a₂ r²` identifies the limits of the original Fourier energies and of every finite-gap exhaustion, the
weighted laws, and the product likelihood; FP-02 gives the normalizers.  Every theorem here takes `FP05Statement`
explicitly and is named `*_of_FP05`.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.InfiniteVolume
open scoped ENNReal

namespace NlsGge.Signed.Periodic.CP7FP01Probe

noncomputable section

/-- existence and uniqueness of the Fourier canonical limit law (conditional on FP-05) -/
theorem existsUnique_of_FP05 (hFP05 : FP05Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) (L : ℝ) (hL : 0 < L) :
    ∃! μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧ IsFourierCanonicalLimit β L hL μ := by
  obtain ⟨a₀, a₂, hσ, -⟩ := convexification_data hp hb hβ
  obtain ⟨μ, hμ⟩ := canonicalLimit_of_FP05 hFP05 p b hp hb β a₀ a₂ hσ L hL
  exact ⟨μ, hμ, fun ν hν => fourierCanonicalLimit_unique' β L hL ν μ hν hμ⟩

/-- every increasing finite-gap exhaustion converges to the canonical law (conditional on FP-05) -/
theorem finiteGapExhaustion_of_FP05 (hFP05 : FP05Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ]
    (hμ : IsFourierCanonicalLimit β L hL μ) :
    ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k : ℕ, n ∈ Λs k) →
      ∃ (hE : ∀ k : ℕ, FiniteGap.FiniteGapEnergySummable β L hL (Λs k))
        (hpos : ∀ k : ℕ, 0 < FiniteGap.finiteGapPartition β L hL (Λs k) (hE k))
        (hfin : ∀ k : ℕ, FiniteGap.finiteGapPartition β L hL (Λs k) (hE k) < ⊤),
        ∀ m : ℕ, 1 ≤ m → ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
          Tendsto (fun k : ℕ => ∫ u, G (physicalSobolevEmbedding L hL m u)
              ∂(FiniteGap.finiteGapLaw β L hL (Λs k) (hE k) (hpos k) (hfin k)))
            atTop (𝓝 (∫ u, G (physicalSobolevEmbedding L hL m u) ∂μ)) := by
  intro Λs hmono hexh
  obtain ⟨a₀, a₂, hσ, -⟩ := convexification_data hp hb hβ
  have h := hFP05 p b hp hb (physicalCorrection β a₀ a₂) hσ L hL (Finsupp.single 0 (-a₀) + Finsupp.single 1 (-a₂))
  dsimp only at h
  rw [physicalCorrection_add_poly β a₀ a₂] at h
  obtain ⟨_, _, _, hEP, hPP, hFP, _, _, _, hGP, hGPP, hGFP, μS, μP, fS, fP, hr⟩ := h
  obtain ⟨-, hμP, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSob, -⟩ := hr
  have hμeq : μ = μP := fourierCanonicalLimit_unique β L hL hμ
    (canonical_of_fourierLaw_limit β L hL hEP hPP hFP μP fun m H => (hSob m H).2.1)
  subst hμeq
  exact ⟨fun k => hGP (Λs k), fun k => hGPP (Λs k), fun k => hGFP (Λs k),
    fun m _ G => ((hSob m G).2.2 Λs hmono hexh).2⟩

/-- the likelihood representation for every convexifying reference (conditional on FP-05) -/
theorem likelihood_of_FP05 (hFP05 : FP05Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ]
    (hμ : IsFourierCanonicalLimit β L hL μ) (a₀ a₂ : ℝ)
    (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)) :
    ∃ (f : SmoothPeriodic L → ℝ) (hE : ∀ N : ℕ, FourierEnergySummable β L N),
      Measurable f ∧ (∀ u, 0 < f u) ∧
      Integrable f (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) ∧
      0 < ∫ u, f u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) ∧
      (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
          liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE N) u.val)
        (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)) ∧
      Tendsto (fun N : ℕ => ∫ u, |liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE N) u.val - f u|
          ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL))
        atTop (𝓝 0) ∧
      μ = (ENNReal.ofReal (∫ u, f u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)))⁻¹ •
        (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL).withDensity
          (fun u => ENNReal.ofReal (f u)) := by
  set γ := physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL with hγdef
  have hγmap : γ.map (smoothFourierCoefficients L) =
      fourierCoordinateLaw (evenSeries (physicalCorrection β a₀ a₂)) L :=
    (physicalGaussianLaw_characterization p b hp hb _ hσ L hL).2.1
  have hc := measurable_smoothFourierCoefficients L
  have h := hFP05 p b hp hb (physicalCorrection β a₀ a₂) hσ L hL (Finsupp.single 0 (-a₀) + Finsupp.single 1 (-a₂))
  dsimp only at h
  rw [physicalCorrection_add_poly β a₀ a₂] at h
  obtain ⟨_, _, _, hEP, hPP, hFP, _, _, _, _, _, _, μS, μP, fS, fP, hr⟩ := h
  obtain ⟨-, hμP, -, -, -, hfPm, hfpos, -, hfPi, hZS, -, hM, -, -, -, hfPint, hμPmap, hlik, -, hlikP, -, -, -,
    hSob, -⟩ := hr
  have hμeq : μ = μP := fourierCanonicalLimit_unique β L hL hμ
    (canonical_of_fourierLaw_limit β L hL hEP hPP hFP μP fun m H => (hSob m H).2.1)
  subst hμeq
  set g : (ℤ → ℂ) → ℝ := positiveRep fP with hg
  set f : SmoothPeriodic L → ℝ := g ∘ smoothFourierCoefficients L with hfdef
  have hgm : Measurable g := measurable_positiveRep hfPm
  have hgae : g =ᵐ[fourierCoordinateLaw (evenSeries (physicalCorrection β a₀ a₂)) L] fP :=
    ae_eq_modified (hfpos.mono fun x hx => hx.2)
  have hfae : f =ᵐ[γ] fP ∘ smoothFourierCoefficients L := by
    have := ae_of_ae_map hc.aemeasurable (hγmap ▸ hgae)
    exact this
  have hE : ∀ N, FourierEnergySummable β L N := fun N => (energySummable_FP01_iff_FP05 β L hL N).2 (hEP N)
  have hint_f : ∫ u, f u ∂γ = ∫ x, fP x ∂(fourierCoordinateLaw (evenSeries (physicalCorrection β a₀ a₂)) L) := by
    rw [integral_congr_ae hfae, ← hγmap, integral_map hc.aemeasurable hfPm.aestronglyMeasurable]
    rfl
  have hZpos : 0 < ∫ u, f u ∂γ := by rw [hint_f, hfPint]; positivity
  refine ⟨f, hE, hgm.comp hc, fun u => positiveRep_pos fP _, ?_, hZpos, fun N => ?_, ?_, ?_⟩
  · refine (Integrable.congr ?_ hfae.symm)
    rw [← integrable_map_measure hfPm.aestronglyMeasurable hc.aemeasurable, hγmap]
    exact hfPi
  · have hl := (hlik N).2
    rw [← hγmap, integrable_map_measure (measurable_likelihood β _ L hL N (hEP N)).aestronglyMeasurable
      hc.aemeasurable] at hl
    refine hl.congr (Filter.Eventually.of_forall fun u => ?_)
    exact (lifted_eq_likelihood β _ L hL N (hE N) (hEP N) u).symm
  · refine hlikP.congr' (Filter.Eventually.of_forall fun N => ?_)
    have hmF : Measurable (fun x : ℤ → ℂ =>
        |CP7FP05Probe.likelihood β (physicalCorrection β a₀ a₂) L hL N (hEP N) x - fP x|) :=
      continuous_abs.measurable.comp ((measurable_likelihood β _ L hL N (hEP N)).sub hfPm)
    show ∫ x, |CP7FP05Probe.likelihood β (physicalCorrection β a₀ a₂) L hL N (hEP N) x - fP x|
        ∂(fourierCoordinateLaw (evenSeries (physicalCorrection β a₀ a₂)) L) = _
    rw [← hγmap, integral_map hc.aemeasurable hmF.aestronglyMeasurable]
    refine integral_congr_ae (hfae.mono fun u hu => ?_)
    simp only [Function.comp_apply] at hu ⊢
    rw [lifted_eq_likelihood β _ L hL N (hE N) (hEP N) u, hu]
  · apply measure_eq_of_coeff_map L hL
    rw [hμPmap, Measure.map_smul, hint_f, hfPint]
    congr 1
    rw [show (fun u => ENNReal.ofReal (f u)) = (fun x => ENNReal.ofReal (g x)) ∘ smoothFourierCoefficients L from rfl,
      map_withDensity_comp (g := fun x => ENNReal.ofReal (g x)) γ hc (ENNReal.measurable_ofReal.comp hgm), hγmap]
    exact withDensity_congr_ae (hgae.mono fun x hx => by simp only [hx])
    exact hc.aemeasurable

end

end NlsGge.Signed.Periodic.CP7FP01Probe
