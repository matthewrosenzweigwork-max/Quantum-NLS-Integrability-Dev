import NlsGge.InfiniteVolume.Moments.ReferenceReservesPartial
import NlsGge.InfiniteVolume.Moments.ReferenceReservesLimits

/-! The continuum all-index reserve IDENTITY, conditional on the two complete
approved FP-04/FP-11 inputs. No FP-03, FP-06 or FP-12 premise is used. The
extensive denominator bound and full MO-13 remain open. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.Probability
open NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FiniteGap
open NlsGge.Signed.Periodic.FiniteTiltsFP05
open scoped ENNReal
namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

variable (hFP04 : ∀ (p b : ℝ) (hp : 2 < p) (_hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (_hs1 : 1 / 2 < s) (_hs2 : s < 1 - 1 / p),
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
      ⟨IsConvexReference.evenSeries_pos (lt_trans zero_lt_two hp) hσ⟩
    let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
    ∃ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
      (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
      (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
      IsProbabilityMeasure Γ ∧ Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L ∧
      (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) ∧ Measurable Ψ ∧
      -- Ψ z = physical Fourier coefficients of the physical field Φ_L⁻¹ z (unit class Φ_1⁻¹(√L z))
      (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) ∧
      let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
        remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
      let Z : ℝ := ∫ z, Real.exp (-Rz z) ∂Γ
      let μ : Measure (GaussianHilbert (evenSeries σ) L s) :=
        Measure.map Ψ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z)))
      -- the remainder is a genuine nonnegative absolutely convergent sum of interval-integrable gap terms on
      -- Γ-almost every input (established BEFORE its real `tsum` is consumed), and `e^{-Rz}` is integrable
      (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) MeasureTheory.volume
          (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
          (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
        Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
      Integrable (fun z => Real.exp (-Rz z)) Γ ∧
      -- Z ∈ (0,1] and the integrand is measurable
      (AEMeasurable Rz Γ ∧ 0 < Z ∧ Z ≤ 1) ∧
      -- finite active sets: the embedding of active coordinates into H exists, is determined by its coefficients,
      -- and Ψ∘embedding is the actual finite-gap chart's physical Fourier coefficient sequence
      (∀ Λ : Finset ℤ, (∃ e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s,
          ∀ z n, coeff (e z) n = extZeroFun Λ z n) ∧
        ∀ e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s, (∀ z n, coeff (e z) n = extZeroFun Λ z n) →
          ∀ z n, coeff (Ψ (e z)) n = smoothFourierCoefficients L (finiteGapChart L hL Λ z) n) ∧
      -- finite normalizers identified with the guarded chart partition: for every finite Λ and every energy-summability
      -- witness, the remainder along the coordinate projection is summable at EVERY input, `e^{-R(Φ⁻¹P_Λ z)}` is
      -- integrable, and `Z^{fg}_{S;S,L,Λ} = ∫ e^{-R(Φ_L⁻¹ P_Λ z)} dΓ(z)` (the spec's rewriting by the energy identity)
      (∀ (Λ : Finset ℤ) (hE : FiniteGapEnergySummable σ L hL Λ),
        (∀ z : GaussianHilbert (evenSeries σ) L s,
          Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) •
            ℓ (weightedRealProjectionContinuous (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z))) n|)) ∧
        Integrable (fun z => Real.exp (-Rz (weightedRealProjectionContinuous
          (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z))) Γ ∧
        finiteGapRelNorm σ L hL Λ hE = ∫ z, Real.exp (-Rz (weightedRealProjectionContinuous
          (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z)) ∂Γ) ∧
      -- every finite-gap energy-summability domain and partition integral is established (finite, positive)
      (∀ Λ : Finset ℤ, ∃ hE : FiniteGapEnergySummable σ L hL Λ,
        0 < finiteGapPartition σ L hL Λ hE ∧ finiteGapPartition σ L hL Λ hE < ⊤) ∧
      -- every increasing finite-gap exhaustion
      (∀ Λ : ℕ → Finset ℤ, Monotone Λ → (∀ n : ℤ, ∃ k, n ∈ Λ k) →
        ∀ (hE : ∀ k, FiniteGapEnergySummable σ L hL (Λ k))
          (hpos : ∀ k, 0 < finiteGapPartition σ L hL (Λ k) (hE k))
          (hfin : ∀ k, finiteGapPartition σ L hL (Λ k) (hE k) < ⊤)
          (e : ∀ k, (Λ k → ℂ) → GaussianHilbert (evenSeries σ) L s),
          (∀ k z n, coeff (e k z) n = extZeroFun (Λ k) z n) →
        Tendsto (fun k => finiteGapRelNorm σ L hL (Λ k) (hE k)) atTop (𝓝 Z) ∧
        (∀ G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ,
          Tendsto (fun k => ∫ x, G x ∂(Measure.map (fun z => Ψ (e k z))
              (finiteGapCoordinateMeasure σ L hL (Λ k) (hE k) (hpos k) (hfin k))))
            atTop (𝓝 (∫ x, G x ∂μ))) ∧
        (∀ m : ℕ, 1 ≤ m → ∃ ιm : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L m,
          (∀ x n, (show WeightedHilbert (physicalSobolevWeight L m) from ιm x) n = coeff x n) ∧
          ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
            Tendsto (fun k => ∫ x, G (ιm x) ∂(Measure.map (fun z => Ψ (e k z))
                (finiteGapCoordinateMeasure σ L hL (Λ k) (hE k) (hpos k) (hfin k))))
              atTop (𝓝 (∫ x, G (ιm x) ∂μ)))) ∧
      -- uniform positive lower bound over ALL finite active sets
      (∃ c : ℝ, 0 < c ∧ ∀ (Λ : Finset ℤ) (hE : FiniteGapEnergySummable σ L hL Λ),
        c ≤ finiteGapRelNorm σ L hL Λ hE))

include hFP04

/-- The SAME smooth law and reference normalizer precede all reserve indices.
The moment is the ratio of the OWN-reference limits times the genuine complex
Gaussian product. This is only the identity portion of MO-13, conditional on
complete FP-04/FP-11; no period-uniform lower bound is asserted. -/
theorem all_index_continuum_reserve_identity_conditional
    (hFP11 : FP11Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (B η : ℝ) (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 1 ≤ L) :
    ∃ (hES : ∀ Λ, FiniteGapEnergySummable σ L (lt_of_lt_of_le zero_lt_one hL) Λ)
      (hPS : ∀ Λ, 0 < finiteGapPartition σ L (lt_of_lt_of_le zero_lt_one hL) Λ (hES Λ))
      (hFS : ∀ Λ, finiteGapPartition σ L (lt_of_lt_of_le zero_lt_one hL) Λ (hES Λ) < ⊤)
      (μ : Measure (SmoothPeriodic L)) (Z : ℝ),
      IsProbabilityMeasure μ ∧ 0 < Z ∧ Z ≤ 1 ∧
      (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
        Tendsto (fun k => finiteGapRelNorm σ L (lt_of_lt_of_le zero_lt_one hL)
          (Λs k) (hES (Λs k))) atTop (𝓝 Z) ∧
        ∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
          Tendsto (fun k => ∫ u : SmoothPeriodic L,
            H (physicalSobolevEmbedding L (lt_of_lt_of_le zero_lt_one hL) m u)
              ∂finiteGapLaw σ L (lt_of_lt_of_le zero_lt_one hL) (Λs k)
                (hES (Λs k)) (hPS (Λs k)) (hFS (Λs k))) atTop
            (𝓝 (∫ u : SmoothPeriodic L,
              H (physicalSobolevEmbedding L (lt_of_lt_of_le zero_lt_one hL) m u) ∂μ))) ∧
      ∀ j : ℕ, ∃ Zd : ℝ, 0 < Zd ∧ Zd ≤ 1 ∧
      (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
        ∀ hE : ∀ k, FiniteGapEnergySummable (decrementSeq p b σ j (η / 4)) L (lt_of_lt_of_le zero_lt_one hL) (Λs k),
          Tendsto (fun k => finiteGapRelNorm (decrementSeq p b σ j (η / 4)) L (lt_of_lt_of_le zero_lt_one hL)
            (Λs k) (hE k)) atTop (𝓝 Zd)) ∧
      let q := fun n : ℤ => evenSeries σ (physicalFrequency L n) /
        evenSeries (decrementSeq p b σ j (η / 4)) (physicalFrequency L n)
      Summable (fun n => Real.log (q n)) ∧
      HasProd q (Real.exp (∑' n, Real.log (q n))) ∧
      Integrable (fun u : SmoothPeriodic L =>
        Real.exp (η * factorialWeight p b j / 4 * periodCharge j L u.val.toFun)) μ ∧
      (∫ u : SmoothPeriodic L,
        Real.exp (η * factorialWeight p b j / 4 * periodCharge j L u.val.toFun) ∂μ) =
          (Zd / Z) * Real.exp (∑' n, Real.log (q n)) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hσe : IsConvexReference p b σ := ⟨B, η, hσ⟩
  obtain ⟨μ, Z, hμ, hZ, hZhi, hdata⟩ :=
    all_index_reference_reserves_finiteGap_partial_of_FP04_FP11 hFP04 hFP11
      p b hp hb σ hσe L hL0
  obtain ⟨hES0, hPS0, hFS0, _, _, _, _, _, _, _, _, _, hlim0⟩ := hdata 0
  refine ⟨hES0, hPS0, hFS0, μ, Z, hμ, hZ, hZhi,
    fun Λs hmono hexh => ⟨(hlim0 Λs hmono hexh).1,
      fun m H => ((hlim0 Λs hmono hexh).2.2 m H).1⟩, fun j => ?_⟩
  let P : ℕ →₀ ℝ := Finsupp.single j (-(η * factorialWeight p b j / 4))
  have hcoeff : (fun i => σ i + P i) = decrementSeq p b σ j (η / 4) :=
    singleton_decrement_eq p b σ η j
  have hdataj := hdata P
  rw [hcoeff] at hdataj
  obtain ⟨hES, hPS, hFS, hEP, hPP, hFP, μP, _, _, hi, _, _, hlim⟩ := hdataj
  have hF (u : SmoothPeriodic L) :
      -polyCharge P L u =
        η * factorialWeight p b j / 4 * periodCharge j L u.val.toFun := by
    change -(P.sum (fun i a => a * periodCharge i L u.val.toFun)) = _
    rw [Finsupp.sum_single_index (by simp only [zero_mul])]
    ring
  simp only [hF] at hi hlim
  have hdec : IsConvexReference p b (decrementSeq p b σ j (η / 4)) :=
    ⟨B + η / 4, 3 * η / 4, uniform_reference_decrement hp hb hσ j⟩
  obtain ⟨Zd, _, hZd, hZdhi, _, _, hZdlim⟩ :=
    reference_finiteGap_normalizer_partial_of_FP04 hFP04 p b hp hb _ hdec L hL0
  obtain ⟨_, _, hlog⟩ := all_index_log_product hp hb hσ
  obtain ⟨_, hs, hprod, _⟩ := hlog j L hL
  refine ⟨Zd, hZd, hZdhi, hZdlim, hs, hprod, hi, ?_⟩
  let Λs : ℕ → Finset ℤ := fun N => Finset.Icc (-(N : ℤ)) N
  have hmono : Monotone Λs := by
    intro n m hnm
    apply Finset.Icc_subset_Icc <;> omega
  have hexh : ∀ n : ℤ, ∃ k, n ∈ Λs k := by
    intro n
    refine ⟨n.natAbs, ?_⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hP := (hlim Λs hmono hexh).2.1
  have hD := hZdlim Λs hmono hexh (fun k => hEP (Λs k))
  have hR := hprod.comp (hmono.tendsto_atTop_finset hexh)
  have hDR := hD.mul hR
  have hDR' : Tendsto (fun k =>
      (finiteGapPartition (decrementSeq p b σ j (η / 4)) L hL0 (Λs k) (hEP (Λs k))).toReal /
        ∏ n ∈ Λs k, Real.pi / evenSeries σ (physicalFrequency L n))
      atTop (𝓝 (Zd * Real.exp (∑' n : ℤ, Real.log
        (evenSeries σ (physicalFrequency L n) /
          evenSeries (decrementSeq p b σ j (η / 4)) (physicalFrequency L n))))) := by
    apply hDR.congr
    intro k
    dsimp only [Function.comp_def]
    rw [← finite_free_partition_ratio (Λs k) _ _
      (fun n _ => IsConvexReference.evenSeries_pos (lt_trans zero_lt_two hp) hσe _)
      (fun n _ => IsConvexReference.evenSeries_pos (lt_trans zero_lt_two hp) hdec _)]
    unfold finiteGapRelNorm
    have hdG : (∏ n ∈ Λs k, Real.pi /
        evenSeries (decrementSeq p b σ j (η / 4)) (physicalFrequency L n)) ≠ 0 :=
      (Finset.prod_pos (fun n _ => div_pos Real.pi_pos
        (IsConvexReference.evenSeries_pos (lt_trans zero_lt_two hp) hdec _))).ne'
    exact div_mul_div_cancel₀ hdG
  have heq := tendsto_nhds_unique hP hDR'
  apply (mul_left_cancel₀ hZ.ne')
  rw [heq]
  field_simp [hZ.ne']

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
