import NlsGge.Signed.IdentificationFP05Clauses

/-!
# FP-01 weighted clause CONDITIONAL on FP-05 (hard-chain, round 41)

FP-05's weighted laws live on `GaussianHilbert (evenSeries S) L s`, FP-01's on `X_{S,s,L}`; both are the coefficient
space with weights `S(ξ_n)(1+ξ_n²)^{-s}` and `gaussToX` is the identity (continuous).  Laws on `X` are determined by
their coefficient laws (`measurableEmbedding_coeffX`), laws on smooth fields by theirs (`measure_eq_of_coeff_map`).
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.InfiniteVolume
open scoped ENNReal

namespace NlsGge.Signed.Periodic.CP7FP01Probe

noncomputable section

theorem weighted_of_FP05 (hFP05 : FP05Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ]
    (hμ : IsFourierCanonicalLimit β L hL μ) (a₀ a₂ : ℝ)
    (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    ∃ ν : @Measure (NlsGge.InfiniteVolume.WeightedCircle
        (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) (borel _),
      @IsProbabilityMeasure _ (borel _) ν ∧
      @Measure.map _ _ (borel _) _ (smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL) ν = μ ∧
      (∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N)
        (hpos : ∀ N : ℕ, 0 < fourierPartition β L N (hE N))
        (hfin : ∀ N : ℕ, fourierPartition β L N (hE N) < ⊤),
        ∀ G : BoundedContinuousFunction (NlsGge.InfiniteVolume.WeightedCircle
            (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) ℝ,
          Tendsto (fun N : ℕ => ∫ z, G (coordsToCircle
              (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L N z)
              ∂(normalizedFourierCoordinateMeasure β L N (hE N) (hpos N) (hfin N)))
            atTop (𝓝 (∫ x, G x ∂ν))) ∧
      (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k : ℕ, n ∈ Λs k) →
        ∃ (hE : ∀ k : ℕ, FiniteGap.FiniteGapEnergySummable β L hL (Λs k))
          (hpos : ∀ k : ℕ, 0 < FiniteGap.finiteGapPartition β L hL (Λs k) (hE k))
          (hfin : ∀ k : ℕ, FiniteGap.finiteGapPartition β L hL (Λs k) (hE k) < ⊤)
          (ν' : ℕ → @Measure (NlsGge.InfiniteVolume.WeightedCircle
            (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) (borel _)),
          (∀ k : ℕ, @IsProbabilityMeasure _ (borel _) (ν' k) ∧
            @Measure.map _ _ (borel _) _ (smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL) (ν' k) =
              FiniteGap.finiteGapLaw β L hL (Λs k) (hE k) (hpos k) (hfin k)) ∧
          ∀ G : BoundedContinuousFunction (NlsGge.InfiniteVolume.WeightedCircle
              (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) ℝ,
            Tendsto (fun k : ℕ => ∫ x, G x ∂(ν' k)) atTop (𝓝 (∫ x, G x ∂ν))) := by
  have hp0 : 0 < p := lt_trans two_pos hp
  set σ' := physicalCorrection β a₀ a₂ with hσ'
  haveI : Fact (∀ ξ : ℝ, 0 < evenSeries σ' ξ) := ⟨IsConvexReference.evenSeries_pos hp0 hσ⟩
  let X := WeightedCircle (convexSobolevWeight hp0 hσ s) L
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  let J := gaussToX hp0 hσ L s
  have hJc : Continuous J := continuous_gaussToX hp0 hσ L s
  have hJm : Measurable J := hJc.measurable
  have hCX := measurableEmbedding_coeffX hp0 hσ L s
  have hF := measurable_smoothFromCoefficients hp0 hb hσ s hL
  have hc := measurable_smoothFourierCoefficients L
  have hcm : Measurable (NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ') L s) :=
    (NlsGge.Probability.continuous_cmPhysicalCoefficients _ L s).measurable
  -- coefficient identities
  have hcoefJ : (fun c : X => (c : ℤ → ℂ)) ∘ J = NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ') L s :=
    rfl
  have hcoefF : smoothFourierCoefficients L ∘ smoothFromCoefficients hp0 hb hσ s hL = fun c : X => (c : ℤ → ℂ) :=
    funext fun c => smoothFromCoefficients_fourier hp0 hb hσ s hL c
  -- a law on X carried by ρ through J has smooth image with the same coefficient law as ρ
  have hpush : ∀ (ρ : Measure (GaussianHilbert (evenSeries σ') L s)) (lw : Measure (SmoothPeriodic L)),
      ρ.map (NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ') L s) = lw.map (smoothFourierCoefficients L) →
      (ρ.map J).map (smoothFromCoefficients hp0 hb hσ s hL) = lw := by
    intro ρ lw hρ
    apply measure_eq_of_coeff_map L hL
    rw [Measure.map_map hc hF, Measure.map_map (hc.comp hF) hJm, hcoefF, hcoefJ, hρ]
  have h := hFP05 p b hp hb σ' hσ L hL (Finsupp.single 0 (-a₀) + Finsupp.single 1 (-a₂))
  dsimp only at h
  rw [physicalCorrection_add_poly β a₀ a₂] at h
  obtain ⟨_, _, _, hEP, hPP, hFP, _, _, _, hGP, hGPP, hGFP, μS, μP, fS, fP, hr⟩ := h
  obtain ⟨-, hμP, hνF, hνG, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSob, hW, -⟩ := hr
  have hμeq : μ = μP := fourierCanonicalLimit_unique β L hL hμ
    (canonical_of_fourierLaw_limit β L hL hEP hPP hFP μP fun m H => (hSob m H).2.1)
  subst hμeq
  obtain ⟨ρS, ρP, ρSF, ρPF, ρSG, ρPG, -, hρP, -, hρPmap, hρF, hρG, hconv⟩ := hW s hs1 hs2
  have hE : ∀ N, FourierEnergySummable β L N := fun N => (energySummable_FP01_iff_FP05 β L hL N).2 (hEP N)
  have hpos : ∀ N, 0 < fourierPartition β L N (hE N) := fun N => by
    rw [fourierPartition_FP01_eq_FP05 β L hL N (hE N) (hEP N)]; exact hPP N
  have hfin : ∀ N, fourierPartition β L N (hE N) < ⊤ := fun N => by
    rw [fourierPartition_FP01_eq_FP05 β L hL N (hE N) (hEP N)]; exact hFP N
  refine ⟨ρP.map J, (Measure.isProbabilityMeasure_map_iff hJm.aemeasurable).2 hρP,
    hpush ρP _ hρPmap, ⟨hE, hpos, hfin, fun G => ?_⟩, fun Λs hmono hexh => ?_⟩
  · -- Fourier coordinate laws on X
    let H : BoundedContinuousFunction (GaussianHilbert (evenSeries σ') L s) ℝ := G.compContinuous ⟨J, hJc⟩
    have hint : ∀ ρ : Measure (GaussianHilbert (evenSeries σ') L s), ∫ x, G x ∂(ρ.map J) = ∫ x, H x ∂ρ :=
      fun ρ => integral_map hJm.aemeasurable G.continuous.aestronglyMeasurable
    rw [hint]
    refine (hconv H).2.1.congr fun N => ?_
    have hctc : Continuous (coordsToCircle (convexSobolevWeight hp0 hσ s) L N) := by
      have := FourierChart.continuous_coordsToCircle (convexSobolevWeight hp0 hσ s) L N
      exact this.congr fun z => (coordsToCircle_eq_shared _ L N z).symm
    have hfun : (fun c : X => (c : ℤ → ℂ)) ∘ coordsToCircle (convexSobolevWeight hp0 hσ s) L N =
        smoothFourierCoefficients L ∘ fourierSmooth L hL.ne' N := by
      funext z
      funext n
      show (coordsToCircle (convexSobolevWeight hp0 hσ s) L N z : ℤ → ℂ) n =
        smoothFourierCoefficients L (fourierSmooth L hL.ne' N z) n
      rw [fourierSmooth_eq_fourierChart L hL N z]
      exact (FourierChart.fourierChart_coeff L hL N z n).symm
    have hmeas : (normalizedFourierCoordinateMeasure β L N (hE N) (hpos N) (hfin N)).map
        (coordsToCircle (convexSobolevWeight hp0 hσ s) L N) = (ρPF N).map J := by
      apply hCX.map_injective
      rw [Measure.map_map hCX.measurable hctc.measurable, Measure.map_map hCX.measurable hJm, hcoefJ,
        (hρF N).2.2.2, ← map_normalizedFourierCoordinateMeasure β L hL N (hE N) (hpos N) (hfin N)
          (hEP N) (hPP N) (hFP N), Measure.map_map hc (measurable_fourierSmooth L hL N), hfun]
    rw [← integral_map hctc.measurable.aemeasurable G.continuous.aestronglyMeasurable, hmeas, hint]
  · refine ⟨fun k => hGP (Λs k), fun k => hGPP (Λs k), fun k => hGFP (Λs k),
      fun k => (ρPG (Λs k)).map J, fun k => ⟨(Measure.isProbabilityMeasure_map_iff hJm.aemeasurable).2
        (hρG (Λs k)).2.1, hpush _ _ (hρG (Λs k)).2.2.2⟩, fun G => ?_⟩
    let H : BoundedContinuousFunction (GaussianHilbert (evenSeries σ') L s) ℝ := G.compContinuous ⟨J, hJc⟩
    have hint : ∀ ρ : Measure (GaussianHilbert (evenSeries σ') L s), ∫ x, G x ∂(ρ.map J) = ∫ x, H x ∂ρ :=
      fun ρ => integral_map hJm.aemeasurable G.continuous.aestronglyMeasurable
    simp_rw [hint]
    exact ((hconv H).2.2 Λs hmono hexh).2

end

end NlsGge.Signed.Periodic.CP7FP01Probe
