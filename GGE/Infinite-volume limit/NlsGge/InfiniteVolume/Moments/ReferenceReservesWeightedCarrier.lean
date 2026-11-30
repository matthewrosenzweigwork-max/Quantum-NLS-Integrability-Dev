import NlsGge.Signed.WeightedBirkhoff
import NlsGge.Signed.Retained.Birkhoff
import NlsGge.Birkhoff.S03Measure38c
import NlsGge.InfiniteVolume.Moments.ReferenceReservesRemainderSeries
import NlsGge.InfiniteVolume.Moments.ReferenceReservesRemainderContinuity
import NlsGge.InfiniteVolume.Moments.ReferenceReservesRemainderBound

/-! Supporting carrier assembly for proof:FP-03. The two source interfaces
remain explicit, exact conditional inputs. Their proof compilation does not
certify their physical realization or the qualified one-smoothing foundations.
No FP-03/FP-06 conclusion is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology
open NlsGge.Pilot NlsGge.Schur NlsGge.Birkhoff NlsGge.Sobolev38
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume
open NlsGge.ThirdConsultation.PDE NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Coefficient-preserving inclusion into any Sobolev order. Only the
comparison constant is chosen; the map is the identity on every coefficient. -/
def convexEToSobolev {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (s r : ℝ) :
    WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ s) 1 →L[ℂ]
      WeightedHilbert (sobolevModeWeight r) := by
  let hg := (convexRateData hp hb hσ).growth r s
  let C := hg.choose
  have hC := hg.choose_spec.1
  have hcmp := hg.choose_spec.2
  refine weightedComparisonContinuous _ _ C hC (fun n => ?_)
  rw [congrFun (convexEWeight_eq (lt_trans zero_lt_two hp) hσ (convexRateData hp hb hσ)
    (fun _ => rfl) s) n]
  exact hcmp n

/-- The Sobolev comparison does not change any coefficient. -/
theorem convexEToSobolev_apply {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (s r : ℝ)
    (x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ s) 1) (n : ℤ) :
    (convexEToSobolev hp hb hσ s r x) n = x n := rfl

/-- Sobolev membership on the coefficient sequence itself, with the comparison
map normalized once rather than repeatedly in dependent consumer types. -/
theorem convexE_mem_seqSobolev {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (s r : ℝ)
    (x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ s) 1) :
    (x : ℤ → ℂ) ∈ seqSobolev38 r := by
  have h := (convexEToSobolev hp hb hσ s r x).property
  change (convexEToSobolev hp hb hσ s r x : ℤ → ℂ) ∈ seqSobolev38 r at h
  have he : (convexEToSobolev hp hb hσ s r x : ℤ → ℂ) = (x : ℤ → ℂ) :=
    funext (convexEToSobolev_apply hp hb hσ s r x)
  rwa [he] at h

/-- The ordinary H¹ Fourier carrier of the SAME minus-reflected field. -/
def convexEToH1 {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (s : ℝ)
    (x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ s) 1) :
    WeightedHilbert (sobolevModeWeight (1 : ℝ)) :=
  reflH1_38 (carrierMk38 ((1 : ℕ) : ℝ) (convexEToSobolev hp hb hσ s ((1 : ℕ) : ℝ) x)
    (convexEToSobolev hp hb hσ s ((1 : ℕ) : ℝ) x).property)

/-- Actual physical field, with no fallback outside an unproved carrier. -/
def convexEField {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (s : ℝ)
    (x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ s) 1) : PhysicalL2 :=
  physicalH1ComplexCarrierToL2Actual22 (convexEToH1 hp hb hσ s x)

theorem continuous_convexEToH1 {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (s : ℝ) :
    Continuous (convexEToH1 hp hb hσ s) :=
by
  have hc : Continuous (fun y : WeightedHilbert (sobolevModeWeight ((1 : ℕ) : ℝ)) =>
      carrierMk38 ((1 : ℕ) : ℝ) y y.property) := by
    exact continuous_id
  exact continuous_reflH1_38.comp (hc.comp (convexEToSobolev hp hb hσ s ((1 : ℕ) : ℝ)).continuous)

theorem fourierSeq_convexEField {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (s : ℝ)
    (x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ s) 1) :
    fourierSeq38 (convexEField hp hb hσ s x) = (x : ℤ → ℂ) := by
  funext n
  rw [fourierSeq38_apply, convexEField,
    physicalH1ComplexCarrierToL2Actual22_fourier]
  simp only [convexEToH1, reflH1_38_apply, carrierCoe38_mk, neg_neg]
  rfl

/-- Full weighted-carrier remainder assembly, conditional ONLY on the exact
approved IN-WEIGHTED-BIRKHOFF and IN-BIRKHOFF commands. No local bounds,
action identity, convergence or continuity conclusion is added as a premise. -/
theorem weighted_remainder_continuous_conditional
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
    (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    (∀ x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ s) 1,
      Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) 1
        (convexEField hp hb hσ s x) n|)) ∧
    Continuous (fun x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ s) 1 =>
      remainderLFP (evenSeries σ) 1 (convexEField hp hb hσ s x)) := by
  have : Fact (∀ n : ℤ, 0 < (convexEWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq 1 n)) :=
    ⟨fun n => (convexEWeight (lt_trans zero_lt_two hp) hσ s).pos _⟩
  obtain ⟨⟨T, Tinv, hT, hTinv, hTan, hTinvan, hleft, hright⟩, _⟩ :=
    hWeighted hp hb hσ hs1 hs2
  have hTc : Continuous T := hTan.continuous
  have hHc := continuous_convexEToH1 hp hb hσ s
  have haction := hBirkhoff.2.2.2.2.2.2.1
  have hweight (n : ℤ) :
      (convexEWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq 1 n) =
      evenSeries σ (2 * Real.pi * n) * japaneseBracket n ^ (-2 * s) :=
    congrFun (convexEWeight_eq (lt_trans zero_lt_two hp) hσ (convexRateData hp hb hσ)
      (fun _ => rfl) s) n
  have hact (x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ s) 1) (n : ℤ) :
      ‖T x n‖ ^ 2 = actualGapActionAllE02_38 (convexEField hp hb hσ s x) n := by
    rw [hT]
    have he := actualT38_fourierSeq38 (convexEField hp hb hσ s x)
    rw [fourierSeq_convexEField] at he
    rw [congrFun he n]
    exact haction _ n
  have hbound (B : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖convexEToH1 hp hb hσ s x‖ ≤ B →
      ∀ n : ℤ, |remainderTermFP (evenSeries σ) 1 (convexEField hp hb hσ s x) n| ≤
        C * japaneseBracket n ^ (2 / p - 2 + 2 * s) *
          ((convexEWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq 1 n) * ‖T x n‖ ^ 2) := by
    obtain ⟨C, hC, h⟩ := convex_remainder_summand_bound hp hb hσ B
    refine ⟨C, hC, fun x hx n => ?_⟩
    have hu := physicalH1ComplexCarrierToL2Actual22_sobolevSquareSummable
      (convexEToH1 hp hb hσ s x)
    have hn := h (convexEField hp hb hσ s x) hu
      (by change ‖physicalSobolevL2 1 (physicalH1ComplexCarrierToL2Actual22 _) _‖ ≤ B
          rw [physicalSobolevL2_norm_h1Carrier38]; exact hx) n
    have he : remainderTermFP (evenSeries σ) 1 (convexEField hp hb hσ s x) n =
        gapRemainderTermE02_38 (evenSeries σ) (convexEField hp hb hσ s x) n := by
      simp only [remainderTermFP, gapRemainderTermE02_38, mul_one, div_one]
    rw [he, hweight, hact]
    calc
      _ ≤ C * evenSeries σ (2 * Real.pi * n) *
          actualGapActionAllE02_38 (convexEField hp hb hσ s x) n *
          japaneseBracket n ^ (2 / p - 2) := hn
      _ = _ := by rw [mul_assoc C, remainder_weighted_factor]; ring
  have hd := remainder_weighted_decay p s hs2
  have hSc := continuous_evenSeries_convex (lt_trans zero_lt_two hp) hσ
  have hterm (n : ℤ) : Continuous (fun x =>
      remainderTermFP (evenSeries σ) 1 (convexEField hp hb hσ s x) n) :=
    (continuous_remainderTerm_h1 _ hSc 1 n).comp hHc
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨C, hC, h⟩ := hbound ‖convexEToH1 hp hb hσ s x‖
    exact summable_abs_of_energy_majorant _ _ _ C 1 hC.le zero_le_one
      (fun n => mul_nonneg ((convexEWeight (lt_trans zero_lt_two hp) hσ s).pos _).le (sq_nonneg _))
      (weightedHilbert_hasSum _ (T x)).summable hd.1 (h x le_rfl)
  · apply continuous_iff_continuousAt.mpr
    intro x
    let B := ‖convexEToH1 hp hb hσ s x‖ + 1
    let M := ‖T x‖ + 1
    let U := {y | ‖convexEToH1 hp hb hσ s y‖ ≤ B ∧ ‖T y‖ ≤ M}
    have hU : U ∈ 𝓝 x := by
      have h1 := (hHc.norm.tendsto x).eventually (gt_mem_nhds (lt_add_one ‖convexEToH1 hp hb hσ s x‖))
      have h2 := (hTc.norm.tendsto x).eventually (gt_mem_nhds (lt_add_one ‖T x‖))
      filter_upwards [h1, h2] with y hy1 hy2
      exact ⟨hy1.le, hy2.le⟩
    obtain ⟨C, hC, h⟩ := hbound B
    have hc := continuousOn_tsum_of_weighted_energy_bound
      (fun n => (convexEWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq 1 n))
      T (fun n y => remainderTermFP (evenSeries σ) 1 (convexEField hp hb hσ s y) n)
      (fun n => japaneseBracket n ^ (2 / p - 2 + 2 * s)) U C 1 M
      hC.le zero_le_one (by dsimp [M]; exact (norm_nonneg _).trans (le_add_of_nonneg_right zero_le_one))
      (fun y hy => hy.2) hd.1 hd.2 (fun y hy => h y hy.1)
      (fun n => (hterm n).continuousOn)
    exact hc.continuousAt hU

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
