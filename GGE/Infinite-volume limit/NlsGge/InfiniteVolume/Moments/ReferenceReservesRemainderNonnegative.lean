import NlsGge.InfiniteVolume.Moments.ReferenceReservesRemainderTransport
import NlsGge.Atomic.I.I038FiniteGap
import NlsGge.Signed.Convexification

/-! Nonnegativity in proof:FP-03: truncate the SAME Birkhoff coordinates,
apply the finite-gap convex spectral inequality, then use weighted continuity.
There is no assertion of a sign for an individual summand. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology
open NlsGge.Pilot NlsGge.Schur NlsGge.Birkhoff NlsGge.Sobolev38
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume
open NlsGge.ThirdConsultation.PDE NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- The literal convex-reference curvature premise implies ordinary convexity
of its actual full symbol, with signed coefficients still allowed. -/
theorem convex_reference_convexOn {p b : ℝ} (hp : 2 < p) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) : ConvexOn ℝ univ (evenSeries σ) := by
  obtain ⟨B, η, hW⟩ := hσ
  have hp0 : 0 < p := lt_trans zero_lt_two hp
  have hs := summable_abs_mul_pow_of_bound hp0 σ hW.2.2.1
  have hc : ContDiff ℝ 2 (evenSeries σ) := (contDiff_evenSeries σ hs).of_le (by norm_num)
  have hd : Differentiable ℝ (evenSeries σ) := hc.differentiable (by norm_num)
  have hdd : Differentiable ℝ (deriv (evenSeries σ)) := by
    have h := hc.iterate_deriv' 1 1
    simpa using h.differentiable (by norm_num)
  apply convexOn_univ_of_deriv2_nonneg hd hdd
  intro r
  have hFs : ∀ ρ : ℝ, Summable (fun j => |factorialWeight p b j| * |ρ| ^ (2 * j)) := by
    intro ρ
    simpa only [abs_of_nonneg (factorialWeight_nonneg p b _)] using
      factorialSymbol_summable hp0 b |ρ|
  have hF : 0 ≤ iteratedDeriv 2 (factorialSymbol p b) r := by
    change 0 ≤ iteratedDeriv 2 (evenSeries (factorialWeight p b)) r
    rw [iteratedDeriv_evenSeries _ hFs]
    exact evenSeriesDeriv_two_nonneg (factorialWeight_nonneg p b) r
  have h := (mul_nonneg hW.2.1.le hF).trans (hW.2.2.2.2 r)
  simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero, Function.iterate_succ_apply',
    Function.iterate_zero_apply] using h

/-- The actual finite-gap full remainder is nonnegative, by the existing
finite-gap convex spectral inequality; no Birkhoff or FP-06 hypothesis. -/
theorem finiteGap_remainder_nonneg_weighted {p b : ℝ} (hp : 2 < p) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (u : PhysicalL2)
    (hu : SobolevSquareSummable 1 (physicalFourier u))
    (hfg : NlsGge.ThirdConsultation.finiteGap u) :
    0 ≤ remainderLFP (evenSeries σ) 1 u := by
  obtain ⟨B, η, hW⟩ := hσ
  have hSc := contDiff_evenSeries σ (summable_abs_mul_pow_of_bound
    (lt_trans zero_lt_two hp) σ hW.2.2.1)
  have hfin : {n : ℤ | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite :=
    hfg.subset (fun _ hn => ne_of_lt hn)
  have h := (NlsGge.ThirdConsultation.I038F.finiteGap_remainder (evenSeries σ)
    (hSc.of_le (by norm_num)) (convex_reference_convexOn hp ⟨B, η, hW⟩) u hu hfin).2.2
  simpa only [remainderLFP, remainderTermFP, NlsGge.ThirdConsultation.I.remainderForWeight,
    gapRemainderTermE02_38, mul_one, div_one] using h

/-- Nonnegativity on the entire weighted field carrier, using the exact two
approved interfaces as explicit conditional inputs and the same T/Tinv witnesses. -/
theorem weighted_remainder_nonneg_conditional
    (hWeighted :
      ∀ {p b : ℝ} (hp : 2 < p) (_hb : 0 < b) {sc : ℕ → ℝ}
          (hS : IsConvexReference p b sc) {s : ℝ} (_hs1 : 1 / 2 < s) (_hs2 : s < 1 - 1 / p),
          
          (∃ T Tinv : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1 →
              WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1,
            (∀ x n, T x n = NlsGge.ThirdConsultation.PDE.actualT38 x n) ∧ (∀ x n, Tinv x n = NlsGge.ThirdConsultation.PDE.actualTinv38 x n) ∧
            AnalyticOnNhd ℝ T Set.univ ∧ AnalyticOnNhd ℝ Tinv Set.univ ∧
            Function.LeftInverse Tinv T ∧ Function.RightInverse Tinv T) ∧
          
          (∃ K Kinv : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1 →
              WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS (s - 1)) 1,
            (∀ x n, K x n = NlsGge.ThirdConsultation.PDE.actualT38 x n - x n) ∧ (∀ x n, Kinv x n = NlsGge.ThirdConsultation.PDE.actualTinv38 x n - x n) ∧
            AnalyticOnNhd ℝ K Set.univ ∧ AnalyticOnNhd ℝ Kinv Set.univ) ∧
          
          (∃ J : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS (s - 1)) 1 →L[ℝ]
              WeightedCircle (convexCMWeight (lt_trans zero_lt_two hp) hS) 1, ∀ y n, J y n = y n) ∧
          
          (∃ J : WeightedCircle (convexCMWeight (lt_trans zero_lt_two hp) hS) 1 →L[ℝ]
              WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1,
            (∀ x n, J x n = x n) ∧
            ∀ (ι : Type) (e : HilbertBasis ι ℝ (WeightedCircle (convexCMWeight (lt_trans zero_lt_two hp) hS) 1)),
              Summable fun i => ‖J (e i)‖ ^ 2) ∧
          
          ((∀ x ∈ NlsGge.Birkhoff.seqSobolev38 0, ∀ θ : ℝ, NlsGge.ThirdConsultation.PDE.actualT38 (NlsGge.Birkhoff.rotSeq38 θ x) = NlsGge.Birkhoff.rotSeq38 θ (NlsGge.ThirdConsultation.PDE.actualT38 x)) ∧
            (∀ x ∈ NlsGge.Birkhoff.seqSobolev38 0, ∀ θ : ℝ,
              NlsGge.ThirdConsultation.PDE.actualTinv38 (NlsGge.Birkhoff.rotSeq38 θ x) = NlsGge.Birkhoff.rotSeq38 θ (NlsGge.ThirdConsultation.PDE.actualTinv38 x))))
    (hBirkhoff : type_of% actual_birkhoff_interface)
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) {s : ℝ}
    (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ s) 1) :
    0 ≤ remainderLFP (evenSeries σ) 1 (convexEField hp hb hσ s x) := by
  have : Fact (∀ n : ℤ, 0 < (convexEWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq 1 n)) :=
    ⟨fun n => (convexEWeight (lt_trans zero_lt_two hp) hσ s).pos _⟩
  obtain ⟨⟨T, Tinv, hT, hTinv, hTan, hTinvan, hleft, hright⟩, _⟩ :=
    hWeighted hp hb hσ hs1 hs2
  let w := fun n : ℤ => (convexEWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq 1 n)
  let zN := fun N : ℕ => weightedProjection w (symmetricModes N) (T x)
  let xN := fun N : ℕ => Tinv (zN N)
  have hlim : Tendsto xN atTop (𝓝 x) := by
    have h := (hTinvan.continuous.tendsto (T x)).comp (weightedProjection_tendsto w (T x))
    rw [hleft x] at h
    exact h
  have hfinite (N : ℕ) : NlsGge.ThirdConsultation.finiteGap
      (convexEField hp hb hσ s (xN N)) := by
    have hz : (zN N : ℤ → ℂ) ∈ seqSobolev38 0 :=
      convexE_mem_seqSobolev hp hb hσ s 0 (zN N)
    let z := seqToLp38 (zN N) hz
    have hsupport : (Function.support (z : ℤ → ℂ)).Finite := by
      apply (symmetricModes N).finite_toSet.subset
      intro n hn
      by_contra hnN
      apply hn
      change (weightedProjection w (symmetricModes N) (T x) : ℤ → ℂ) n = 0
      rw [weightedProjection_apply]
      split_ifs with h
      · exact False.elim (hnN h)
      · rfl
    have heq : convexEField hp hb hσ s (xN N) = physicalInverseBirkhoff z := by
      apply fourierSeq38_injective
      rw [fourierSeq_convexEField]
      change (Tinv (zN N) : ℤ → ℂ) = fourierSeq38 (physicalInverseBirkhoff z)
      funext n
      rw [hTinv]
      exact congrFun (actualTinv38_of_mem (zN N) hz) n
    rw [heq]
    exact (hBirkhoff.2.2.2.2.2.2.2 z hsupport).2
  have hc := (weighted_remainder_continuous_conditional hWeighted hBirkhoff
    hp hb hσ hs1 hs2).2
  have hRlim := (hc.tendsto x).comp hlim
  apply ge_of_tendsto hRlim
  exact Filter.Eventually.of_forall fun N => finiteGap_remainder_nonneg_weighted hp hσ
    (convexEField hp hb hσ s (xN N))
    (physicalH1ComplexCarrierToL2Actual22_sobolevSquareSummable
      (convexEToH1 hp hb hσ s (xN N))) (hfinite N)

/-- The same nonnegativity assertion at every fixed positive physical period,
with the exact transported reference and actual unitized field. -/
theorem physical_weighted_remainder_nonneg_conditional
    (hWeighted :
      ∀ {p b : ℝ} (hp : 2 < p) (_hb : 0 < b) {sc : ℕ → ℝ}
          (hS : IsConvexReference p b sc) {s : ℝ} (_hs1 : 1 / 2 < s) (_hs2 : s < 1 - 1 / p),
          
          (∃ T Tinv : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1 →
              WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1,
            (∀ x n, T x n = NlsGge.ThirdConsultation.PDE.actualT38 x n) ∧ (∀ x n, Tinv x n = NlsGge.ThirdConsultation.PDE.actualTinv38 x n) ∧
            AnalyticOnNhd ℝ T Set.univ ∧ AnalyticOnNhd ℝ Tinv Set.univ ∧
            Function.LeftInverse Tinv T ∧ Function.RightInverse Tinv T) ∧
          
          (∃ K Kinv : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1 →
              WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS (s - 1)) 1,
            (∀ x n, K x n = NlsGge.ThirdConsultation.PDE.actualT38 x n - x n) ∧ (∀ x n, Kinv x n = NlsGge.ThirdConsultation.PDE.actualTinv38 x n - x n) ∧
            AnalyticOnNhd ℝ K Set.univ ∧ AnalyticOnNhd ℝ Kinv Set.univ) ∧
          
          (∃ J : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS (s - 1)) 1 →L[ℝ]
              WeightedCircle (convexCMWeight (lt_trans zero_lt_two hp) hS) 1, ∀ y n, J y n = y n) ∧
          
          (∃ J : WeightedCircle (convexCMWeight (lt_trans zero_lt_two hp) hS) 1 →L[ℝ]
              WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1,
            (∀ x n, J x n = x n) ∧
            ∀ (ι : Type) (e : HilbertBasis ι ℝ (WeightedCircle (convexCMWeight (lt_trans zero_lt_two hp) hS) 1)),
              Summable fun i => ‖J (e i)‖ ^ 2) ∧
          
          ((∀ x ∈ NlsGge.Birkhoff.seqSobolev38 0, ∀ θ : ℝ, NlsGge.ThirdConsultation.PDE.actualT38 (NlsGge.Birkhoff.rotSeq38 θ x) = NlsGge.Birkhoff.rotSeq38 θ (NlsGge.ThirdConsultation.PDE.actualT38 x)) ∧
            (∀ x ∈ NlsGge.Birkhoff.seqSobolev38 0, ∀ θ : ℝ,
              NlsGge.ThirdConsultation.PDE.actualTinv38 (NlsGge.Birkhoff.rotSeq38 θ x) = NlsGge.Birkhoff.rotSeq38 θ (NlsGge.ThirdConsultation.PDE.actualTinv38 x))))
    (hBirkhoff : type_of% actual_birkhoff_interface)
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (B η : ℝ) (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 0 < L) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    let σ₁ := NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe.scaledCoefficients L σ
    let hσ₁ : IsConvexReference p (b / L) σ₁ :=
      ⟨B / L, η / L, (convexReference_physical_period L hL p b hp hb σ B η hσ).2.1⟩
    ∀ x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s) 1,
      0 ≤ remainderLFP (evenSeries σ) L (convexEField hp (div_pos hb hL) hσ₁ s x) := by
  dsimp only
  intro x
  have hS : IsConvexReference p b σ := ⟨B, η, hσ⟩
  have hσ₁ : IsConvexReference p (b / L) (NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe.scaledCoefficients L σ) :=
    ⟨B / L, η / L, (convexReference_physical_period L hL p b hp hb σ B η hσ).2.1⟩
  have h := weighted_remainder_nonneg_conditional hWeighted hBirkhoff hp (div_pos hb hL)
    hσ₁ hs1 hs2 x
  simpa only [remainderLFP, remainderTerm_scaledCoefficients hp hS L hL] using h

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
