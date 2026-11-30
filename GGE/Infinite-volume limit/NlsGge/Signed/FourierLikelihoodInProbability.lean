import NlsGge.Signed.FourierLikelihoodLimit
import NlsGge.Signed.FourierLikelihoodConjugacy
import NlsGge.Signed.SymplecticCompression
import NlsGge.Signed.GaussianSupport
import NlsGge.Signed.SpectralRemainderEnergyAbs
import NlsGge.Signed.FiniteGapLimit
import NlsGge.Probability.FourierCameronMartin
import NlsGge.Signed.PhysicalJacobianBridgeL
import NlsGge.Signed.GaussianJacobian

/-! PRODUCTION `NlsGge.Signed.FourierLikelihoodInProbability` (from sonnetA2_assemblyOne.lean sha 82ac3b3d; no proof changes):
`fp06LikelihoodInProbability_of_bridgeOne` and its pieces.  Only change: local `compressionAt` replaced by the built
`GaussianJacobianProbe.compressionAt` via `open`. -/

set_option autoImplicit false
noncomputable section

section Chunk_sonnetA2_cm_tail_lean

/-! FP-06 prop 2, piece (d2): Cameron–Martin continuity of the tail term `A_S((I−P_N)K(x_N)) → 0`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Signed.Periodic.SonnetA2
open ProbabilityTheory NlsGge.Pilot NlsGge.Probability

/-- `A_a(z) = Σ a_n |z_n|²` (a real `tsum`; summability is proved before every use). -/
def weightedA (a : ℤ → ℝ) (z : ℤ → ℂ) : ℝ := ∑' n, a n * ‖z n‖ ^ 2

/-- the coefficients of `(I − P_N) h` for a sequence `z` of coefficients of `h`. -/
def tailCut (N : ℕ) (z : ℤ → ℂ) : ℤ → ℂ := fun n => if n ∈ symmetricModes N then 0 else z n

theorem a_tailCut_eq (a : ℤ → ℝ) (N : ℕ) (z : ℤ → ℂ) (n : ℤ) :
    a n * ‖tailCut N z n‖ ^ 2 = if n ∈ symmetricModes N then 0 else a n * ‖z n‖ ^ 2 := by
  unfold tailCut
  split_ifs <;> simp

/-- the tail of a summable series tends to zero along the symmetric exhaustion -/
theorem tail_tendsto_zero_of_summable (F : ℤ → ℝ) (hF : Summable F) :
    Tendsto (fun N : ℕ => ∑' n, if n ∈ symmetricModes N then 0 else F n) atTop (𝓝 0) := by
  have h1 : HasSum F (∑' n, F n) := hF.hasSum
  have h2 : ∀ N : ℕ, HasSum (fun n => if n ∈ symmetricModes N then F n else 0)
      (∑ n ∈ symmetricModes N, F n) := by
    intro N
    have h2' : HasSum (fun n => if n ∈ symmetricModes N then F n else 0)
        (∑ n ∈ symmetricModes N, if n ∈ symmetricModes N then F n else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hn])
    rwa [Finset.sum_congr rfl (fun n hn => if_pos hn)] at h2'
  have h3 : ∀ N : ℕ, ∑' n, (if n ∈ symmetricModes N then 0 else F n) =
      ∑' n, F n - ∑ n ∈ symmetricModes N, F n := by
    intro N
    have := h1.sub (h2 N)
    have e : (fun n => F n - if n ∈ symmetricModes N then F n else 0) =
        fun n => if n ∈ symmetricModes N then 0 else F n := by
      funext n; split_ifs <;> simp
    rw [e] at this
    exact this.tsum_eq
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ symmetricModes N, F n) atTop (𝓝 (∑' n, F n)) :=
    h1.comp symmetricModes_tendsto
  have := (tendsto_const_nhds (x := ∑' n, F n)).sub hlim
  rw [sub_self] at this
  refine this.congr (fun N => ?_)
  rw [h3]

section Generic
variable {V : Type*} [NormedAddCommGroup V] (c : V → ℤ → ℂ) (a : ℤ → ℝ)
  (ha : ∀ n, 0 ≤ a n) (hsub : ∀ u v, c (u - v) = c u - c v)
  (hCM : ∀ v : V, Summable (fun n => a n * ‖c v n‖ ^ 2) ∧
    ‖v‖ ^ 2 = 2 * ∑' n, a n * ‖c v n‖ ^ 2)
include ha hCM

theorem summable_tail (N : ℕ) (v : V) :
    Summable (fun n => if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c v n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hCM v).1
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (ha n) (sq_nonneg _)
  · split_ifs
    · exact mul_nonneg (ha n) (sq_nonneg _)
    · exact le_rfl

theorem tail_le_half_norm_sq (N : ℕ) (v : V) :
    (∑' n, if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c v n‖ ^ 2) ≤ ‖v‖ ^ 2 / 2 := by
  have hs := (hCM v).1
  have hle : (∑' n, if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c v n‖ ^ 2) ≤
      ∑' n, a n * ‖c v n‖ ^ 2 := by
    refine Summable.tsum_le_tsum (fun n => ?_) (summable_tail c a ha hCM N v) hs
    split_ifs
    · exact mul_nonneg (ha n) (sq_nonneg _)
    · exact le_rfl
  have := (hCM v).2
  linarith

include hsub

theorem tail_split_le (N : ℕ) (u v : V) :
    (∑' n, if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c u n‖ ^ 2) ≤
      2 * (∑' n, if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c (u - v) n‖ ^ 2) +
      2 * (∑' n, if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c v n‖ ^ 2) := by
  have hB := (summable_tail c a ha hCM N (u - v)).mul_left 2
  have hC := (summable_tail c a ha hCM N v).mul_left 2
  calc (∑' n, if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c u n‖ ^ 2)
      ≤ ∑' n, (2 * (if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c (u - v) n‖ ^ 2) +
          2 * (if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c v n‖ ^ 2)) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_tail c a ha hCM N u) (hB.add hC)
        have hcu : c u n = c (u - v) n + c v n := by rw [hsub]; simp
        split_ifs
        · simp
        · rw [hcu]
          have h1 : ‖c (u - v) n + c v n‖ ≤ ‖c (u - v) n‖ + ‖c v n‖ := norm_add_le _ _
          have h2 : ‖c (u - v) n + c v n‖ ^ 2 ≤ 2 * ‖c (u - v) n‖ ^ 2 + 2 * ‖c v n‖ ^ 2 := by
            nlinarith [norm_nonneg (c (u - v) n + c v n), norm_nonneg (c (u - v) n),
              norm_nonneg (c v n), sq_nonneg (‖c (u - v) n‖ - ‖c v n‖)]
          nlinarith [ha n]
    _ = 2 * (∑' n, if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c (u - v) n‖ ^ 2) +
          2 * (∑' n, if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c v n‖ ^ 2) := by
        rw [hB.tsum_add hC, tsum_mul_left, tsum_mul_left]

/-- generic Cameron–Martin tail continuity: `kN → k` in the CM norm implies `A_a((I−P_N)c(kN)) → 0`. -/
theorem tail_tendsto_zero_generic (kN : ℕ → V) (k : V) (hk : Tendsto kN atTop (𝓝 k)) :
    (∀ N, Summable (fun n => a n * ‖tailCut N (c (kN N)) n‖ ^ 2)) ∧
    Tendsto (fun N => weightedA a (tailCut N (c (kN N)))) atTop (𝓝 0) := by
  have hrw : ∀ N v, weightedA a (tailCut N (c v)) =
      ∑' n, if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c v n‖ ^ 2 := by
    intro N v
    unfold weightedA
    exact tsum_congr (fun n => a_tailCut_eq a N (c v) n)
  refine ⟨fun N => ?_, ?_⟩
  · refine (summable_tail c a ha hCM N (kN N)).congr (fun n => ?_)
    rw [a_tailCut_eq]
  · have hd : Tendsto (fun N => kN N - k) atTop (𝓝 0) := by
      have := hk.sub_const k
      rwa [sub_self] at this
    have hnorm : Tendsto (fun N => ‖kN N - k‖ ^ 2 / 2) atTop (𝓝 0) := by
      have h := (tendsto_norm_zero.comp hd)
      have h2 := (h.pow 2).div_const 2
      simpa using h2
    have hk0 : Tendsto (fun N : ℕ => ∑' n, if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c k n‖ ^ 2)
        atTop (𝓝 0) := tail_tendsto_zero_of_summable _ (hCM k).1
    have hup : Tendsto (fun N : ℕ => 2 * (‖kN N - k‖ ^ 2 / 2) +
        2 * ∑' n, if n ∈ symmetricModes N then (0 : ℝ) else a n * ‖c k n‖ ^ 2) atTop (𝓝 0) := by
      have := (hnorm.const_mul 2).add (hk0.const_mul 2)
      simpa using this
    refine squeeze_zero (fun N => ?_) (fun N => ?_) hup
    · rw [hrw]
      exact tsum_nonneg (fun n => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (ha n) (sq_nonneg _))
    · rw [hrw]
      refine (tail_split_le c a ha hsub hCM N (kN N) k).trans ?_
      have := tail_le_half_norm_sq c a ha hCM N (kN N - k)
      linarith

end Generic

section Physical

/-- Source FP-06 proof (lines 463-469): `A_S((I−P_N)K(x_N)) → 0` for every base point `x`, where `K` is
continuous from the Fourier-Gaussian ambient space `E` into the Cameron–Martin space of `Γ` (it is analytic
in the bridge), `x_N = P_N x`, `A_S(h)=Σ a_n|h_n|²`, `a_n = S(ξ_n)`.  Also `e^{-A_S(..)} → 1`. -/
theorem physical_tail_tendsto_zero (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) (hL : 0 < L)
    (hs : (1 : ℝ) / 2 < s)
    (Γ : Measure (CMPhysicalAmbient S L s)) [IsProbabilityMeasure Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n))) :
    let hG : IsGaussian Γ := (physicalFourierGaussian_isGaussian_centered S L s Γ hΓ hL hs).1
    ∀ (K : CMPhysicalAmbient S L s → @CameronMartinSpace (CMPhysicalAmbient S L s) _ _ _ _ Γ hG), Continuous K →
      ∀ x : CMPhysicalAmbient S L s,
      let P : ℕ → CMPhysicalAmbient S L s →L[ℝ] CMPhysicalAmbient S L s := fun N =>
        weightedRealProjectionContinuous (cmPhysicalAmbientWeight S L s) (symmetricModes N)
      let y : ℕ → CMPhysicalAmbient S L s := fun N =>
        @cameronMartinInclusion (CMPhysicalAmbient S L s) _ _ _ _ _ _ Γ hG (K (P N x))
      (∀ N, Summable (fun n => S (cmPhysicalFrequency L n) *
        ‖cmPhysicalCoefficients S L s (y N - P N (y N)) n‖ ^ 2)) ∧
      Tendsto (fun N => weightedA (fun n => S (cmPhysicalFrequency L n))
        (cmPhysicalCoefficients S L s (y N - P N (y N)))) atTop (𝓝 0) ∧
      Tendsto (fun N => Real.exp (-weightedA (fun n => S (cmPhysicalFrequency L n))
        (cmPhysicalCoefficients S L s (y N - P N (y N))))) atTop (𝓝 1) := by
  intro hG
  intro K hK x P y
  have hGN : @IsGaussian (CMPhysicalAmbient S L s) _ _
      (inferInstance : NormedSpace ℝ (CMPhysicalAmbient S L s)).toModule _ Γ := by
    convert! hG using 1
  let _ := hGN
  have hcenter := (physicalFourierGaussian_isGaussian_centered S L s Γ hΓ hL hs).2
  have hSpos : ∀ n : ℤ, 0 ≤ S (cmPhysicalFrequency L n) := fun n => (Fact.out : ∀ ξ, 0 < S ξ) _ |>.le
  have hCM : ∀ v : CameronMartinSpace Γ,
      Summable (fun n => S (cmPhysicalFrequency L n) *
        ‖cmPhysicalCoefficients S L s (cameronMartinInclusion Γ v) n‖ ^ 2) ∧
      ‖v‖ ^ 2 = 2 * ∑' n, S (cmPhysicalFrequency L n) *
        ‖cmPhysicalCoefficients S L s (cameronMartinInclusion Γ v) n‖ ^ 2 := by
    intro v
    obtain ⟨h1, h2, -⟩ := physicalFourierGaussian_cm_norm S L s Γ hΓ hcenter v
    exact ⟨h1, h2⟩
  have hsub : ∀ u v : CameronMartinSpace Γ,
      cmPhysicalCoefficients S L s (cameronMartinInclusion Γ (u - v)) =
        cmPhysicalCoefficients S L s (cameronMartinInclusion Γ u) -
          cmPhysicalCoefficients S L s (cameronMartinInclusion Γ v) := by
    intro u v
    rw [ContinuousLinearMap.map_sub]
    rfl
  have hPx : Tendsto (fun N => P N x) atTop (𝓝 x) :=
    NlsGge.Pilot.weightedProjection_tendsto (cmPhysicalAmbientWeight S L s) x
  have hk : Tendsto (fun N => K (P N x)) atTop (𝓝 (K x)) := (hK.tendsto x).comp hPx
  obtain ⟨hsum, hlim⟩ := tail_tendsto_zero_generic
    (fun v : CameronMartinSpace Γ => cmPhysicalCoefficients S L s (cameronMartinInclusion Γ v))
    (fun n => S (cmPhysicalFrequency L n)) hSpos hsub hCM (fun N => K (P N x)) (K x) hk
  have hco : ∀ N, cmPhysicalCoefficients S L s (y N - P N (y N)) =
      tailCut N (cmPhysicalCoefficients S L s (cameronMartinInclusion Γ (K (P N x)))) := by
    intro N
    funext n
    show cmPhysicalCoefficients S L s (y N) n - cmPhysicalCoefficients S L s (P N (y N)) n = _
    have := weightedRealProjection_apply (cmPhysicalAmbientWeight S L s) (symmetricModes N) (y N) n
    have e : cmPhysicalCoefficients S L s (P N (y N)) n =
        if n ∈ symmetricModes N then cmPhysicalCoefficients S L s (y N) n else 0 := this
    rw [e]
    unfold tailCut
    split_ifs <;> simp [y]
  have hlim' : Tendsto (fun N => weightedA (fun n => S (cmPhysicalFrequency L n))
      (cmPhysicalCoefficients S L s (y N - P N (y N)))) atTop (𝓝 0) := by
    refine hlim.congr (fun N => ?_)
    rw [hco]
  refine ⟨fun N => ?_, hlim', ?_⟩
  · rw [hco]
    exact hsum N
  · have := (Real.continuous_exp.tendsto (-0 : ℝ)).comp hlim'.neg
    rw [neg_zero, Real.exp_zero] at this
    exact this

end Physical

end NlsGge.Signed.Periodic.SonnetA2



end Chunk_sonnetA2_cm_tail_lean

section Chunk_sonnetA2_detLN_lean

/-! FP-06 prop 2, piece (d1): `|det_ℝ L_N| → 1` for the bridge's compression `compressionAt T (P N) x`
(= `P_N DT(x_N) P_N |_{P_N E}`, computed with the derivative of `T` on the ambient space `E`), obtained from
the proved `compressed_symplectic_determinant` (`|detLN x N|² → 1`, `x ∈ h¹`) by matching the two finite

02c lines 463-474 (FP-06 proof).  `compressionAt` below is byte-identical to the definition of the
-/

open Filter Topology
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation.PDE
open NlsGge.Probability

namespace NlsGge.Signed.Periodic.SonnetA2
open NlsGge.Signed.Periodic.GaussianJacobianProbe (compressionAt)

-- `compressionAt` is the built `GaussianJacobianProbe.compressionAt` (local duplicate removed; same body).

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : E → ℤ → ℂ) (ι : E →L[ℝ] H0_38)
  (hι : ∀ x, carrierCoe38 ((0 : ℕ) : ℝ) (ι x) = c x)
  (hc1 : ∀ x, c x ∈ seqSobolev38 ((1 : ℕ) : ℝ))
  (hcinj : Function.Injective c)
  (hfin : ∀ (N : ℕ) (z : ℤ → ℂ), (∀ n, n ∉ symmetricModes N → z n = 0) → ∃ x, c x = z)
  (P : ℕ → E →L[ℝ] E)
  (hPcoord : ∀ N x n, c (P N x) n = if n ∈ symmetricModes N then c x n else 0)
  (T : E → E)
  (hT : ∀ x, ∃ u : PhysicalL2, fourierSeq38 u = c x ∧ c (T x) = (physicalBirkhoff u : ℤ → ℂ))
  (hTd : ∀ x, DifferentiableAt ℝ T x)

include hT in
theorem coeff_T (x : E) : c (T x) = actualT38 (c x) := by
  obtain ⟨u, hu, hTu⟩ := hT x
  rw [hTu, ← hu, actualT38_fourierSeq38]
  rfl

include hι hT in
theorem TC_comp_iota (z : E) :
    actualBirkhoffInput38.TC 0 (ι z) = ι (T z) := by
  apply carrierExt38
  show actualT38 (carrierCoe38 ((0 : ℕ) : ℝ) (ι z)) = carrierCoe38 ((0 : ℕ) : ℝ) (ι (T z))
  rw [hι, hι, coeff_T c T hT]

include hι hT hTd in
theorem fderiv_compat (p : E) :
    (fderiv ℝ (actualBirkhoffInput38.TC 0) (ι p)).comp ι = ι.comp (fderiv ℝ T p) := by
  have hdiff : DifferentiableAt ℝ (actualBirkhoffInput38.TC 0) (ι p) :=
    (actualBirkhoffInput38.analytic_T 0 (ι p) (Set.mem_univ _)).differentiableAt
  have hcomm : (actualBirkhoffInput38.TC 0) ∘ ι = ι ∘ T :=
    funext fun z => TC_comp_iota c ι hι T hT z
  have h1 : HasFDerivAt ((actualBirkhoffInput38.TC 0) ∘ ι)
      ((fderiv ℝ (actualBirkhoffInput38.TC 0) (ι p)).comp ι) p :=
    HasFDerivAt.comp p hdiff.hasFDerivAt ι.hasFDerivAt
  have h2 : HasFDerivAt (ι ∘ T) (ι.comp (fderiv ℝ T p)) p :=
    HasFDerivAt.comp p ι.hasFDerivAt (hTd p).hasFDerivAt
  rw [hcomm] at h1
  exact h1.unique h2


/-- the lift of `x` to `h¹` -/
def liftH1 (x : E) : H1_38 := carrierMk38 ((1 : ℕ) : ℝ) (c x) (hc1 x)

include hι hc1 hPcoord in
theorem baseN38_lift (N : ℕ) (x : E) :
    baseN38 (liftH1 c hc1 x) N = ι (P N x) := by
  apply carrierExt38
  funext n
  show carrierCoe38 ((0 : ℕ) : ℝ) (i10_38 (projC38 ((1 : ℕ) : ℝ) N (liftH1 c hc1 x))) n =
    carrierCoe38 ((0 : ℕ) : ℝ) (ι (P N x)) n
  rw [carrierCoe38_i10, carrierCoe38_projC38, hι, hPcoord]
  rfl

include hι hPcoord in
theorem iota_P (N : ℕ) (w : E) : ι (P N w) = projC38 ((0 : ℕ) : ℝ) N (ι w) := by
  apply carrierExt38
  funext n
  rw [hι, carrierCoe38_projC38, hι, hPcoord]

include hι hPcoord hcinj hfin in
theorem exists_equiv (N : ℕ) :
    ∃ e : LinearMap.range (P N).toLinearMap ≃ₗ[ℝ] (cp38 N).V,
      ∀ v, ((e v : (cp38 N).V) : H0_38) = ι (v : E) := by
  have hV : ∀ v : LinearMap.range (P N).toLinearMap, ι (v : E) ∈ (cp38 N).V := by
    intro v
    obtain ⟨w, hw⟩ := v.2
    have hv : (v : E) = P N w := hw.symm
    rw [hv, iota_P c ι hι P hPcoord]
    exact (cp38 N).P_mem_V _
  let f : LinearMap.range (P N).toLinearMap →ₗ[ℝ] (cp38 N).V :=
    LinearMap.codRestrict (cp38 N).V
      (ι.toLinearMap ∘ₗ (LinearMap.range (P N).toLinearMap).subtype) hV
  have hf : ∀ v, ((f v : (cp38 N).V) : H0_38) = ι (v : E) := fun v => rfl
  have hbij : Function.Bijective f := by
    constructor
    · intro v v' h
      have h1 : ι (v : E) = ι (v' : E) := by
        rw [← hf, ← hf, h]
      have h2 : c (v : E) = c (v' : E) := by
        rw [← hι, ← hι, h1]
      exact Subtype.ext (hcinj h2)
    · intro w
      have hw : (cp38 N).P (w : H0_38) = w := ((cp38 N).mem_V_iff _).1 w.2
      have hsupp : ∀ n, n ∉ symmetricModes N → carrierCoe38 ((0 : ℕ) : ℝ) (w : H0_38) n = 0 := by
        intro n hn
        have := congrArg (fun z => carrierCoe38 ((0 : ℕ) : ℝ) z n) hw
        simp only [cp38_P, carrierCoe38_projC38] at this
        rw [← this]
        simp [hn]
      obtain ⟨x, hx⟩ := hfin N (carrierCoe38 ((0 : ℕ) : ℝ) (w : H0_38)) hsupp
      have hPx : P N x = x := by
        apply hcinj
        funext n
        rw [hPcoord]
        by_cases hn : n ∈ symmetricModes N
        · simp [hn]
        · rw [ite_eq_right_iff.2 (fun h => absurd h hn), hx, hsupp n hn]
      refine ⟨⟨x, ⟨x, hPx⟩⟩, ?_⟩
      apply Subtype.ext
      rw [hf]
      apply carrierExt38
      rw [hι, hx]
  exact ⟨LinearEquiv.ofBijective f hbij, fun v => hf v⟩


include hι hc1 hcinj hfin hPcoord hT hTd in
/-- the E-side compressed determinant and the `h⁰`-side `det L_N` of the realized Birkhoff input coincide
(base point `x_N = P_N x`, `x ∈ E ⊂ h¹`). -/
theorem det_compression_eq (N : ℕ) (x : E) :
    LinearMap.det (compressionAt T (P N) x) =
      actualBirkhoffInput38.detLN (liftH1 c hc1 x) N := by
  obtain ⟨e, he⟩ := exists_equiv c ι hι hcinj hfin P hPcoord N
  have hbase := baseN38_lift c ι hι hc1 P hPcoord N x
  have hint : ∀ v, e (compressionAt T (P N) x v) =
      actualBirkhoffInput38.LNmap (liftH1 c hc1 x) N (e v) := by
    intro v
    apply Subtype.ext
    rw [he]
    have hv : ((e v : (cp38 N).V) : H0_38) = ι (v : E) := he v
    have hPv : (cp38 N).P (ι (v : E)) = ι (v : E) := by
      rw [← hv]; exact ((cp38 N).mem_V_iff _).1 (e v).2
    have hkey : fderiv ℝ (actualBirkhoffInput38.TC 0) (ι (P N x)) (ι (v : E)) =
        ι (fderiv ℝ T (P N x) (v : E)) :=
      congrArg (fun A : E →L[ℝ] H0_38 => A (v : E))
        (fderiv_compat c ι hι T hT hTd (P N x))
    show ι (P N (fderiv ℝ T (P N x) (v : E))) =
      (cp38 N).P ((actualBirkhoffInput38.LxN (liftH1 c hc1 x) N) ((cp38 N).P ((e v : (cp38 N).V) : H0_38)))
    rw [hv, hPv]
    show _ = (cp38 N).P (actualBirkhoffInput38.Lop (baseN38 (liftH1 c hc1 x) N) (ι (v : E)))
    rw [hbase]
    show _ = (cp38 N).P (fderiv ℝ (actualBirkhoffInput38.TC 0) (ι (P N x)) (ι (v : E)))
    rw [hkey, iota_P c ι hι P hPcoord]
    rfl
  have hconj : ((e : _ →ₗ[ℝ] _) ∘ₗ compressionAt T (P N) x ∘ₗ (e.symm : _ →ₗ[ℝ] _)) =
      actualBirkhoffInput38.LNmap (liftH1 c hc1 x) N := by
    apply LinearMap.ext
    intro w
    show e (compressionAt T (P N) x (e.symm w)) = _
    rw [hint, LinearEquiv.apply_symm_apply]
  rw [← LinearMap.det_conj (compressionAt T (P N) x) e, hconj]
  rfl

include hι hc1 hcinj hfin hPcoord hT hTd in
/-- **(d1)** `|det_ℝ L_N| → 1` for every base point `x ∈ E` (`L_N` computed through the ambient derivative of `T`). -/
theorem abs_det_compression_tendsto_one (x : E) :
    Tendsto (fun N : ℕ => |LinearMap.det (compressionAt T (P N) x)|) atTop (𝓝 1) := by
  have h := actualBirkhoffInput38.tendsto_sq_detLN actualOneSmoothingInput38 (liftH1 c hc1 x)
  have h2 := (Real.continuous_sqrt.tendsto 1).comp h
  rw [Real.sqrt_one] at h2
  refine h2.congr (fun N => ?_)
  simp only [Function.comp_apply]
  rw [det_compression_eq c ι hι hc1 hcinj hfin P hPcoord T hT hTd N x, Real.sqrt_sq (abs_nonneg _)]

end Abstract


end NlsGge.Signed.Periodic.SonnetA2


end Chunk_sonnetA2_detLN_lean

section Chunk_sonnetA2_asm_weights_lean

/-! FP-06 prop 2 assembly: weight comparison at general period `L` (`E ↪ h¹`), and the effect of scalar rescaling
of the coefficient map on the weighted Hilbert space. -/
open Filter Topology
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation.PDE
open NlsGge.Probability

namespace NlsGge.Signed.Periodic.SonnetA2
section PhysicalL
open NlsGge.Signed

/-- `1 + n² ≤ M · w_n` for the weight `S(ξ_n)(1+ξ_n²)^{-s}` of the Fourier-Gaussian ambient space at period `L`
(from `gaussian_support`: `Σ_n ⟨ξ_n⟩^{2m}/S(ξ_n) < ∞` with `m = 2`, and `s ≤ 1`). -/
theorem weight_lower_L (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ,
      1 + (n : ℝ) ^ 2 ≤ M * cmPhysicalAmbientWeight (evenSeries σ) L s n := by
  have hs : s ≤ 1 := by
    have : 0 < 1 / p := by
      have : (0 : ℝ) < p := by linarith
      positivity
    linarith
  obtain ⟨hS, hsum, -⟩ := NlsGge.Signed.Periodic.gaussian_support p b hp hb σ hσ L hL s hs1
  have hsum2 := hsum 2
  have hSpos : ∀ ξ : ℝ, 0 < evenSeries σ ξ := (Fact.out : ∀ ξ : ℝ, 0 < evenSeries σ ξ)
  have hnn : ∀ n : ℤ, 0 ≤ physicalSobolevWeight L 2 n / evenSeries σ (physicalFrequency L n) := by
    intro n
    have h1 : 0 < physicalSobolevWeight L 2 n := (Fact.out : ∀ n, 0 < physicalSobolevWeight L 2 n) n
    exact div_nonneg h1.le (hSpos _).le
  have hc0 : 0 ≤ (L / (2 * Real.pi)) ^ 2 := sq_nonneg _
  refine ⟨(1 + (L / (2 * Real.pi)) ^ 2) * ∑' n : ℤ, physicalSobolevWeight L 2 n / evenSeries σ (physicalFrequency L n),
    mul_nonneg (by positivity) (tsum_nonneg hnn), fun n => ?_⟩
  have hle := hsum2.le_tsum n (fun j _ => hnn j)
  set X : ℝ := 1 + cmPhysicalFrequency L n ^ 2 with hX
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith [sq_nonneg (cmPhysicalFrequency L n)]
  have hXpos : 0 < X := by linarith
  have hfreq : physicalFrequency L n = cmPhysicalFrequency L n := rfl
  have hψ : physicalSobolevWeight L 2 n = X ^ 2 := by
    unfold physicalSobolevWeight
    rw [hfreq]
  rw [hfreq, hψ] at hle
  have hSn : 0 < evenSeries σ (cmPhysicalFrequency L n) := hSpos _
  set M0 := ∑' n : ℤ, physicalSobolevWeight L 2 n / evenSeries σ (physicalFrequency L n) with hM0
  have h2 : X ^ 2 ≤ M0 * evenSeries σ (cmPhysicalFrequency L n) := (div_le_iff₀ hSn).1 hle
  have hrp : 0 < X ^ (-s) := Real.rpow_pos_of_pos hXpos _
  have h3 : X ≤ X ^ 2 * X ^ (-s) := by
    have e : X ^ (2 : ℝ) * X ^ (-s) = X ^ ((2 : ℝ) + -s) := (Real.rpow_add hXpos _ _).symm
    have e2 : X ^ (2 : ℝ) = X ^ 2 := by exact_mod_cast Real.rpow_natCast X 2
    have h4 : X ^ (1 : ℝ) ≤ X ^ ((2 : ℝ) + -s) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [Real.rpow_one] at h4
    rw [← e2, e]
    exact h4
  have h5 : X ^ 2 * X ^ (-s) ≤ M0 * evenSeries σ (cmPhysicalFrequency L n) * X ^ (-s) :=
    mul_le_mul_of_nonneg_right h2 hrp.le
  have hw : cmPhysicalAmbientWeight (evenSeries σ) L s n =
      evenSeries σ (cmPhysicalFrequency L n) * X ^ (-s) := rfl
  have h6 : 1 + (n : ℝ) ^ 2 ≤ (1 + (L / (2 * Real.pi)) ^ 2) * X := by
    have hf : (n : ℝ) = (L / (2 * Real.pi)) * cmPhysicalFrequency L n := by
      unfold cmPhysicalFrequency
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      have : L ≠ 0 := hL.ne'
      field_simp
    have : 1 + (n : ℝ) ^ 2 = 1 + (L / (2 * Real.pi)) ^ 2 * cmPhysicalFrequency L n ^ 2 := by
      rw [hf]; ring
    rw [this, hX]
    nlinarith [mul_nonneg hc0 (sq_nonneg (cmPhysicalFrequency L n)), sq_nonneg (cmPhysicalFrequency L n)]
  have hK : 0 ≤ 1 + (L / (2 * Real.pi)) ^ 2 := by positivity
  rw [hw]
  calc 1 + (n : ℝ) ^ 2 ≤ (1 + (L / (2 * Real.pi)) ^ 2) * X := h6
    _ ≤ (1 + (L / (2 * Real.pi)) ^ 2) * (X ^ 2 * X ^ (-s)) := mul_le_mul_of_nonneg_left h3 hK
    _ ≤ (1 + (L / (2 * Real.pi)) ^ 2) * (M0 * evenSeries σ (cmPhysicalFrequency L n) * X ^ (-s)) :=
        mul_le_mul_of_nonneg_left h5 hK
    _ = (1 + (L / (2 * Real.pi)) ^ 2) * M0 * (evenSeries σ (cmPhysicalFrequency L n) * X ^ (-s)) := by ring

end PhysicalL

/-- real scalar multiples act on orthonormal coefficients by multiplication -/
theorem coeffw_smul (w : ℤ → ℝ) [Fact (∀ n, 0 < w n)] (κ : ℝ) (y : WeightedRealHilbert w) :
    (show WeightedHilbert w from (κ • y : WeightedRealHilbert w) : ℤ → ℂ) =
      fun n => (κ : ℂ) * (show WeightedHilbert w from y : ℤ → ℂ) n := by
  funext n
  simp [Complex.real_smul]
  rfl

end NlsGge.Signed.Periodic.SonnetA2


end Chunk_sonnetA2_asm_weights_lean

section Chunk_sonnetA2_energy_identity_lean

/-! FP-06 prop 2 / FP-14 escalation: the energy identity on Fourier-plane fields,

for the trigonometric polynomial `u_N = smoothPartial L hL N c` (`u_N.val.toFun = fourierPartial L N c`).
It is NOT proved from scratch: it is clause (4)-(5) of FP-03 (`physical_clause_four_five`,
NlsGge/Signed/SpectralRemainderEnergyAbs.lean:189, in the alternative "finitely many nonzero Fourier modes"),
instantiated at the plane field, and rewritten in the notation of `fourierLikelihood`. -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Signed.Periodic.SonnetA2
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.InfiniteVolume NlsGge.Birkhoff
open NlsGge.GKDefinitionDesign NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe

/-- the plane field `u_N` (trigonometric polynomial with Fourier coefficients `c` on `|n| ≤ N`) has finitely many
nonzero Fourier coefficients -/
theorem smoothPartial_coeff_finite (L : ℝ) (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) :
    {n : ℤ | smoothFourierCoefficients L (smoothPartial L hL N c) n ≠ 0}.Finite := by
  refine (symmetricModes N).finite_toSet.subset (fun n hn => ?_)
  by_contra hmem
  apply hn
  rw [smoothPartial_fourier]
  exact if_neg (fun h => hmem (by simpa using h))

/-- `Σ_j σ_j Q_{2j}(u_N)` is the charge energy of the Fourier partial sum of `c` (same field) -/
theorem smoothPartial_toFun (L : ℝ) (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) :
    (smoothPartial L hL N c).val.toFun = fourierPartial L N c := rfl

/-- **Energy identity on Fourier-plane fields** (source 02c:146-150), with the remainder as the literal
`remainderLFP`: the full charge energy of `fourierPartial L N c` is
`Σ_n S(ξ_n) ‖Φ_L(u_N)_n‖² + R_{S,L}(u_N)`, both series genuine (summable). -/
theorem plane_energy_identity {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) :
    Summable (fun j : ℕ => |σ j * periodCharge j L (fourierPartial L N c)|) ∧
    Summable (fun n : ℤ => evenSeries σ (2 * Real.pi * n / L) *
      physicalAction L (smoothPartial L hL N c) n) ∧
    chargeEnergy σ (fun j => periodCharge j L (fourierPartial L N c)) =
      ∑' n : ℤ, evenSeries σ (2 * Real.pi * n / L) * physicalAction L (smoothPartial L hL N c) n +
        remainderLFP (evenSeries σ) L (unitL2 L (smoothPartial L hL N c)) := by
  have h := NlsGge.InfiniteVolume.Moments.ReferenceReserves.physical_clause_four_five hp hb hσ hs1 hs2 L hL
    (smoothPartial L hL N c) (Or.inr (Or.inl (smoothPartial_coeff_finite L hL N c)))
  obtain ⟨h1, -, h3, -, -, -, h7, h8⟩ := h
  refine ⟨h1, h3, ?_⟩
  unfold chargeEnergy
  show ∑' j : ℕ, σ j * periodCharge j L (fourierPartial L N c) = _
  exact h8.trans (by rw [h7])

/-- the Fourier coefficients of the unit class of the plane field: `fourierSeq38 (unitL2 L u_N) m = -√L c_{-m}`
for `|m| ≤ N` and `0` otherwise -/
theorem fourierSeq38_unitL2_plane (L : ℝ) (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) (m : ℤ) :
    fourierSeq38 (unitL2 L (smoothPartial L hL N c)) m =
      -((Real.sqrt L : ℂ) * if -m ∈ symmetricModes N then c (-m) else 0) := by
  have h1 := fourierSeq38_neg_eq (unitL2 L (smoothPartial L hL N c)) (-m)
  rw [neg_neg] at h1
  rw [h1, physicalFourier_unitL2 L hL, smoothPartial_fourier]

/-- the likelihood of the source: `f_{S;S,L,N}(c) = exp(-R_{S,L}(u_N) - Σ_n S(ξ_n)‖Φ_L(u_N)_n‖² + Σ_{|n|≤N} S(ξ_n)|c_n|²)` -/
theorem fourierLikelihood_eq {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) :
    fourierLikelihood σ L N c = Real.exp (-(remainderLFP (evenSeries σ) L (unitL2 L (smoothPartial L hL N c))) -
      ∑' n : ℤ, evenSeries σ (2 * Real.pi * n / L) * physicalAction L (smoothPartial L hL N c) n +
      ∑ n ∈ symmetricModes N, evenSeries σ (2 * Real.pi * n / L) * ‖c n‖ ^ 2) := by
  obtain ⟨-, -, h⟩ := plane_energy_identity hp hb hσ hs1 hs2 L hL N c
  unfold fourierLikelihood
  rw [h]
  congr 1
  ring

end NlsGge.Signed.Periodic.SonnetA2


end Chunk_sonnetA2_energy_identity_lean

section Chunk_sonnetA2_asm_generic_lean

/-! FP-06 prop 2 assembly, generic measure-theoretic lemma (no model objects):
a sequence `f_N(x) = A_N(x) · B_N(ρx) · D_N(ρx)` with `A_N → A` and `B_N → 1` pointwise, `|det_N| → 1` pointwise and
`g_N = det_N · D_N → J` in `Γ`-measure, `ρ` measure preserving, converges in `Γ`-measure to `A · (J ∘ ρ)`. -/

open MeasureTheory Filter Topology

namespace NlsGge.Signed.Periodic.SonnetA2

theorem tendstoInMeasure_factorization {X : Type*} [MeasurableSpace X] (Γ : Measure X) [IsFiniteMeasure Γ]
    (ρ : X → X) (hρm : Measurable ρ) (hρ : Γ.map ρ = Γ)
    (f g A B D det : ℕ → X → ℝ) (A' J : X → ℝ)
    (hfm : ∀ N, AEStronglyMeasurable (f N) Γ)
    (h1 : ∀ N x, f N x = A N x * B N (ρ x) * D N (ρ x))
    (h2 : ∀ N y, g N y = det N y * D N y)
    (hA : ∀ x, Tendsto (fun N => A N x) atTop (𝓝 (A' x)))
    (hB : ∀ y, Tendsto (fun N => B N y) atTop (𝓝 1))
    (hdet : ∀ y, Tendsto (fun N => det N y) atTop (𝓝 1))
    (hg : TendstoInMeasure Γ g atTop J) :
    TendstoInMeasure Γ f atTop (fun x => A' x * J (ρ x)) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff hfm]
  intro ns hns
  obtain ⟨ns', hns', hae⟩ := (hg.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  have hae' : ∀ᵐ x ∂Γ, Tendsto (fun i => g (ns (ns' i)) (ρ x)) atTop (𝓝 (J (ρ x))) := by
    have : ∀ᵐ y ∂(Γ.map ρ), Tendsto (fun i => g (ns (ns' i)) y) atTop (𝓝 (J y)) := by
      rw [hρ]; exact hae
    exact ae_of_ae_map hρm.aemeasurable this
  filter_upwards [hae'] with x hx
  have hm : Tendsto (fun i => ns (ns' i)) atTop atTop := hns.tendsto_atTop.comp hns'.tendsto_atTop
  have hdet' : Tendsto (fun i => det (ns (ns' i)) (ρ x)) atTop (𝓝 1) := (hdet (ρ x)).comp hm
  have hne : ∀ᶠ i in atTop, det (ns (ns' i)) (ρ x) ≠ 0 := hdet'.eventually_ne one_ne_zero
  have hD : Tendsto (fun i => D (ns (ns' i)) (ρ x)) atTop (𝓝 (J (ρ x))) := by
    have h3 := hx.div hdet' one_ne_zero
    rw [div_one] at h3
    refine h3.congr' ?_
    filter_upwards [hne] with i hi
    show g (ns (ns' i)) (ρ x) / det (ns (ns' i)) (ρ x) = _
    rw [h2, mul_div_cancel_left₀ _ hi]
  have hA' := (hA x).comp hm
  have hB' := (hB (ρ x)).comp hm
  have := (hA'.mul hB').mul hD
  rw [mul_one] at this
  refine this.congr (fun i => ?_)
  simp only [Function.comp_apply]
  rw [h1]

end NlsGge.Signed.Periodic.SonnetA2


end Chunk_sonnetA2_asm_generic_lean

section Chunk_sonnetA2_asm_new2_lean
/-! FP-06 prop 2 (`FP06LikelihoodInProbability`): the assembly from d1-d3, the energy identity on Fourier planes and the
named bridge proposition `PhysicalJacobianBridgeL` (the IN-GAUSSIAN-JACOBIAN physical bridge at period `L`, stated in the
Fourier-coefficient frame of FP-06; NOT proved here).  Everything else is proved. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace NlsGge.Signed.Periodic.SonnetA2
open NlsGge.Signed.Periodic.GaussianJacobianProbe (compressionAt)
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.Probability NlsGge.Birkhoff NlsGge.Sobolev38
open NlsGge.GKDefinitionDesign NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe NlsGge.Signed.Periodic.FP06HC
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe

/-! ### d1 for a rescaled coefficient map -/

/-- generic: every finitely supported sequence lies in a weighted Hilbert space -/
theorem exists_finsupp (w : ℤ → ℝ) [Fact (∀ n, 0 < w n)] (N : ℕ) (z : ℤ → ℂ)
    (hz : ∀ n, n ∉ symmetricModes N → z n = 0) :
    ∃ x : WeightedRealHilbert w, (show WeightedHilbert w from x : ℤ → ℂ) = z := by
  have hmem : Summable (fun n : ℤ => w n * ‖z n‖ ^ 2) :=
    summable_of_ne_finset_zero (s := symmetricModes N) (fun n hn => by simp [hz n hn])
  exact ⟨(show WeightedRealHilbert w from
    (⟨z, (weightedCoordinates_mem_l2_iff w (fun n => ((Fact.out : ∀ n, 0 < w n) n).le) z).2 hmem⟩ :
      weightedSubmodule w)), rfl⟩

theorem carrierCoe38_comparison (w : ℤ → ℝ) [Fact (∀ n, 0 < w n)] (r : ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcmp : ∀ n, sobolevModeWeight r n ≤ M * w n) (x : WeightedRealHilbert w) :
    carrierCoe38 r ((idToCarrier38 r) (weightedRealComparisonContinuous w (sobolevModeWeight r) M hM hcmp x)) =
      (show WeightedHilbert w from x : ℤ → ℂ) :=
  funext (weightedRealComparison_apply w (sobolevModeWeight r) M hM hcmp x)

/-- **(d1) at the rescaled coefficient map `κ · coeff`**: `|det L_N| → 1` for `T` with the clause
`κ coeff(T x) = Φ(u)`, `𝓕 u = κ coeff x`, on a weighted space with `1 + n² ≤ M w_n`. -/
theorem weighted_scaled_det (w : ℤ → ℝ) [Fact (∀ n, 0 < w n)] (M : ℝ) (hM : 0 ≤ M)
    (hMw : ∀ n : ℤ, 1 + (n : ℝ) ^ 2 ≤ M * w n) (κ : ℝ) (hκ : κ ≠ 0)
    (T : WeightedRealHilbert w → WeightedRealHilbert w)
    (hT : ∀ x, ∃ u : PhysicalL2,
      fourierSeq38 u = (fun n => (κ : ℂ) * (show WeightedHilbert w from x : ℤ → ℂ) n) ∧
      (fun n => (κ : ℂ) * (show WeightedHilbert w from T x : ℤ → ℂ) n) = (physicalBirkhoff u : ℤ → ℂ))
    (hTd : ∀ x, DifferentiableAt ℝ T x) (x : WeightedRealHilbert w) :
    Tendsto (fun N : ℕ => |LinearMap.det (compressionAt T
      (weightedRealProjectionContinuous w (symmetricModes N)) x)|) atTop (𝓝 1) := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ
  have h0 : ∀ n, sobolevModeWeight ((0 : ℕ) : ℝ) n ≤ M * w n := by
    intro n
    rw [sobolevModeWeight_natCast_zero]
    have := hMw n
    nlinarith [sq_nonneg (n : ℝ)]
  have h1 : ∀ n, sobolevModeWeight ((1 : ℕ) : ℝ) n ≤ M * w n := by
    intro n
    rw [sobolevModeWeight_natCast38]
    simpa using hMw n
  let sc : WeightedRealHilbert w →L[ℝ] WeightedRealHilbert w := κ • ContinuousLinearMap.id ℝ _
  have hsc : ∀ y, sc y = κ • y := fun y => rfl
  let ι : WeightedRealHilbert w →L[ℝ] H0_38 :=
    ((idToCarrier38 _).comp (weightedRealComparisonContinuous w (sobolevModeWeight ((0 : ℕ) : ℝ)) M hM h0)).comp sc
  let ι1 : WeightedRealHilbert w →L[ℝ] H1_38 :=
    ((idToCarrier38 _).comp (weightedRealComparisonContinuous w (sobolevModeWeight ((1 : ℕ) : ℝ)) M hM h1)).comp sc
  have hι : ∀ y, carrierCoe38 ((0 : ℕ) : ℝ) (ι y) =
      (fun n => (κ : ℂ) * (show WeightedHilbert w from y : ℤ → ℂ) n) := by
    intro y
    show carrierCoe38 ((0 : ℕ) : ℝ) ((idToCarrier38 _) (weightedRealComparisonContinuous w
      (sobolevModeWeight ((0 : ℕ) : ℝ)) M hM h0 (sc y))) = _
    rw [carrierCoe38_comparison w _ M hM h0 (sc y), hsc, coeffw_smul]
  have hι1 : ∀ y, carrierCoe38 ((1 : ℕ) : ℝ) (ι1 y) =
      (fun n => (κ : ℂ) * (show WeightedHilbert w from y : ℤ → ℂ) n) := by
    intro y
    show carrierCoe38 ((1 : ℕ) : ℝ) ((idToCarrier38 _) (weightedRealComparisonContinuous w
      (sobolevModeWeight ((1 : ℕ) : ℝ)) M hM h1 (sc y))) = _
    rw [carrierCoe38_comparison w _ M hM h1 (sc y), hsc, coeffw_smul]
  refine abs_det_compression_tendsto_one
    (fun (y : WeightedRealHilbert w) n => (κ : ℂ) * (show WeightedHilbert w from y : ℤ → ℂ) n) ι
    hι (fun y => (hι1 y) ▸ carrierCoe38_mem ((1 : ℕ) : ℝ) (ι1 y)) ?_ ?_
    (fun N => weightedRealProjectionContinuous w (symmetricModes N)) ?_ T hT hTd x
  · intro y y' h
    refine Subtype.ext (funext fun n => ?_)
    exact mul_left_cancel₀ hκc (congrFun h n)
  · intro N z hz
    obtain ⟨x', hx'⟩ := exists_finsupp w N (fun n => (κ : ℂ)⁻¹ * z n)
      (fun n hn => by simp [hz n hn])
    refine ⟨x', funext fun n => ?_⟩
    show (κ : ℂ) * (show WeightedHilbert w from x' : ℤ → ℂ) n = z n
    rw [hx']
    exact mul_inv_cancel_left₀ hκc (z n)
  · intro N y n
    show (κ : ℂ) * (show WeightedHilbert w from
        weightedRealProjectionContinuous w (symmetricModes N) y : ℤ → ℂ) n = _
    rw [weightedRealProjection_apply]
    split_ifs <;> simp

/-! ### conjugacy `Ψ = ρ ∘ T⁻¹` at period `L` -/

section Conj
variable {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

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
      cmPhysicalCoefficients (evenSeries σ) L s (Tinv x) = fun n => (Real.sqrt L : ℂ)⁻¹ *
        fourierSeq38 (physicalInverseBirkhoff (reflectedFourierL2 u)) n)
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

end Conj

end NlsGge.Signed.Periodic.SonnetA2

end Chunk_sonnetA2_asm_new2_lean

section Chunk_sonnetA2_asm_main_lean
/-! FP-06 prop 2, main assembly: `PhysicalJacobianBridgeL → FP06LikelihoodInProbability`. -/
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace NlsGge.Signed.Periodic.SonnetA2
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.Probability NlsGge.Birkhoff NlsGge.Sobolev38
open NlsGge.GKDefinitionDesign NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe NlsGge.Signed.Periodic.FP06HC
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe

section Main
variable {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

/-- the Fourier cut-off `P_N` of the Fourier-Gaussian ambient space -/
abbrev PN (σ : ℕ → ℝ) [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] (L s : ℝ) (N : ℕ) :
    GaussianHilbert (evenSeries σ) L s →L[ℝ] GaussianHilbert (evenSeries σ) L s :=
  weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N)

theorem tsum_split_sym (F : ℤ → ℝ) (hF : Summable F) (N : ℕ) :
    ∑' n, F n = ∑ n ∈ symmetricModes N, F n + ∑' n, (if n ∈ symmetricModes N then 0 else F n) := by
  have h1 : HasSum F (∑' n, F n) := hF.hasSum
  have h2 : HasSum (fun n => if n ∈ symmetricModes N then F n else 0)
      (∑ n ∈ symmetricModes N, F n) := by
    have h2' : HasSum (fun n => if n ∈ symmetricModes N then F n else 0)
        (∑ n ∈ symmetricModes N, if n ∈ symmetricModes N then F n else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hn])
    rwa [Finset.sum_congr rfl (fun n hn => if_pos hn)] at h2'
  have h3 := h1.sub h2
  have e : (fun n => F n - if n ∈ symmetricModes N then F n else 0) =
      fun n => if n ∈ symmetricModes N then 0 else F n := by
    funext n; split_ifs <;> simp
  rw [e] at h3
  have := h3.tsum_eq
  linarith

theorem mem_symmetricModes_neg (N : ℕ) (m : ℤ) : -m ∈ symmetricModes N ↔ m ∈ symmetricModes N := by
  simp only [symmetricModes, Finset.mem_Icc]
  omega

/-- the tail `(I − P_N) T(P_N y)` of the Birkhoff image, for `T = I + ιK` -/
theorem tailCut_T (L s : ℝ) (T ιK : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hT : ∀ z, T z = z + ιK z) (N : ℕ) (y : GaussianHilbert (evenSeries σ) L s) :
    tailCut N (cmPhysicalCoefficients (evenSeries σ) L s (T (PN σ L s N y))) =
      cmPhysicalCoefficients (evenSeries σ) L s (ιK (PN σ L s N y) - PN σ L s N (ιK (PN σ L s N y))) := by
  funext n
  have h1 := weightedRealProjection_apply (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N)
    (ιK (PN σ L s N y)) n
  have h2 := weightedRealProjection_apply (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) y n
  unfold tailCut
  rw [hT]
  show (if n ∈ symmetricModes N then 0 else _) = cmPhysicalCoefficients (evenSeries σ) L s (ιK (PN σ L s N y)) n -
    cmPhysicalCoefficients (evenSeries σ) L s (PN σ L s N (ιK (PN σ L s N y))) n
  have h1' : cmPhysicalCoefficients (evenSeries σ) L s (PN σ L s N (ιK (PN σ L s N y))) n =
      if n ∈ symmetricModes N then cmPhysicalCoefficients (evenSeries σ) L s (ιK (PN σ L s N y)) n else 0 := h1
  have h2' : cmPhysicalCoefficients (evenSeries σ) L s (PN σ L s N y) n =
      if n ∈ symmetricModes N then cmPhysicalCoefficients (evenSeries σ) L s y n else 0 := h2
  rw [h1']
  by_cases hn : n ∈ symmetricModes N
  · simp [hn]
  · rw [if_neg hn, if_neg hn]
    show cmPhysicalCoefficients (evenSeries σ) L s (PN σ L s N y) n +
      cmPhysicalCoefficients (evenSeries σ) L s (ιK (PN σ L s N y)) n = _
    rw [h2', if_neg hn]
    simp

/-- **factorization of the lifted Fourier likelihood** (source 02c:463-469, via the plane energy identity): with
`y = ρ x` and `T` the (rescaled) Birkhoff map, `f_N(x) = e^{-R̃(P_N x)} e^{-A_S((I−P_N)T(P_N y))} · D_N(y)` where
`D_N = finiteDensity/|det L_N|`. -/
theorem likelihood_factorization (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) {s : ℝ}
    (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) (L : ℝ) (hL : 0 < L)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (ρ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hρ : ∀ y, cmPhysicalCoefficients (evenSeries σ) L s (ρ y) =
      reflectSeq (cmPhysicalCoefficients (evenSeries σ) L s y))
    (T : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hT : ∀ x, ∃ u : PhysicalL2,
      fourierSeq38 u = (fun n => (Real.sqrt L : ℂ) * cmPhysicalCoefficients (evenSeries σ) L s x n) ∧
      (fun n => (Real.sqrt L : ℂ) * cmPhysicalCoefficients (evenSeries σ) L s (T x) n) =
        (physicalBirkhoff u : ℤ → ℂ))
    (x : GaussianHilbert (evenSeries σ) L s) (N : ℕ) :
    fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x) =
      Real.exp (-remTilde L s ℓ (PN σ L s N x)) *
      Real.exp (-weightedA (fun n => evenSeries σ (cmPhysicalFrequency L n))
        (tailCut N (cmPhysicalCoefficients (evenSeries σ) L s (T (PN σ L s N (ρ x)))))) *
      Real.exp (-(∑ n ∈ symmetricModes N, evenSeries σ (cmPhysicalFrequency L n) *
          ‖cmPhysicalCoefficients (evenSeries σ) L s (PN σ L s N (T (PN σ L s N (ρ x)))) n‖ ^ 2) +
        ∑ n ∈ symmetricModes N, evenSeries σ (cmPhysicalFrequency L n) *
          ‖cmPhysicalCoefficients (evenSeries σ) L s (PN σ L s N (ρ x)) n‖ ^ 2) := by
  set coeff := cmPhysicalCoefficients (evenSeries σ) L s with hcoeff
  set u := smoothPartial L hL N (coeff x) with hu
  obtain ⟨-, hsum, hE⟩ := plane_energy_identity hp hb hσ hs1 hs2 L hL N (coeff x)
  rw [fourierLikelihood_eq hp hb hσ hs1 hs2 L hL N (coeff x)]
  have hcP : ∀ (z : GaussianHilbert (evenSeries σ) L s) (n : ℤ),
      coeff (PN σ L s N z) n = if n ∈ symmetricModes N then coeff z n else 0 :=
    fun z n => weightedRealProjection_apply _ _ z n
  have hcoeffρP : ∀ m : ℤ, coeff (PN σ L s N (ρ x)) m =
      -(if -m ∈ symmetricModes N then coeff x (-m) else 0) := by
    intro m
    rw [hcP, hρ]
    by_cases h : m ∈ symmetricModes N
    · simp [reflectSeq, h, (mem_symmetricModes_neg N m).2 h]
    · have h' : -m ∉ symmetricModes N := fun h2 => h ((mem_symmetricModes_neg N m).1 h2)
      simp [h, h']
  have hwfun : unitL2 L u = fieldOf L s ℓ (PN σ L s N x) := by
    apply fourierSeq38_injective
    funext m
    rw [fourierSeq38_unitL2_plane, fourierSeq38_fieldOf L s ℓ hℓ]
    have h := hcP x (-m)
    show -((Real.sqrt L : ℂ) * _) = -((Real.sqrt L : ℂ) * coeff (PN σ L s N x) (-m))
    rw [h]
  have hR : remainderLFP (evenSeries σ) L (unitL2 L u) = remTilde L s ℓ (PN σ L s N x) := by
    unfold remTilde
    rw [hwfun]
  obtain ⟨u', hu', hTu'⟩ := hT (PN σ L s N (ρ x))
  have hu'eq : u' = unitL2 L u := by
    apply fourierSeq38_injective
    funext m
    rw [congrFun hu' m, fourierSeq38_unitL2_plane]
    show (Real.sqrt L : ℂ) * coeff (PN σ L s N (ρ x)) m = _
    rw [hcoeffρP]
    ring
  have hsqrt : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hL).ne'
  have hact : ∀ n, physicalAction L u n = ‖coeff (T (PN σ L s N (ρ x))) n‖ ^ 2 := by
    intro n
    unfold physicalAction physicalPhi
    rw [← hu'eq]
    have h1 := congrFun hTu' n
    have h2 : (Real.sqrt L : ℂ)⁻¹ * (physicalBirkhoff u' : ℤ → ℂ) n = coeff (T (PN σ L s N (ρ x))) n := by
      rw [← h1]
      exact inv_mul_cancel_left₀ hsqrt _
    rw [h2]
  have hsumT : Summable (fun n : ℤ => evenSeries σ (cmPhysicalFrequency L n) *
      ‖coeff (T (PN σ L s N (ρ x))) n‖ ^ 2) := by
    refine hsum.congr (fun n => ?_)
    rw [hact n]
    rfl
  have hsplit : ∑' n : ℤ, evenSeries σ (cmPhysicalFrequency L n) * ‖coeff (T (PN σ L s N (ρ x))) n‖ ^ 2 =
      ∑ n ∈ symmetricModes N, evenSeries σ (cmPhysicalFrequency L n) * ‖coeff (T (PN σ L s N (ρ x))) n‖ ^ 2 +
      ∑' n : ℤ, (if n ∈ symmetricModes N then 0 else evenSeries σ (cmPhysicalFrequency L n) *
        ‖coeff (T (PN σ L s N (ρ x))) n‖ ^ 2) := tsum_split_sym _ hsumT N
  have e1 : ∑' n : ℤ, evenSeries σ (2 * Real.pi * n / L) * physicalAction L u n =
      ∑' n : ℤ, evenSeries σ (cmPhysicalFrequency L n) * ‖coeff (T (PN σ L s N (ρ x))) n‖ ^ 2 :=
    tsum_congr fun n => by rw [hact n]; rfl
  have e2 : ∑ n ∈ symmetricModes N, evenSeries σ (cmPhysicalFrequency L n) *
        ‖coeff (T (PN σ L s N (ρ x))) n‖ ^ 2 =
      ∑ n ∈ symmetricModes N, evenSeries σ (cmPhysicalFrequency L n) *
        ‖coeff (PN σ L s N (T (PN σ L s N (ρ x)))) n‖ ^ 2 :=
    Finset.sum_congr rfl fun n hn => by rw [hcP, if_pos hn]
  have e3 : ∑' n : ℤ, (if n ∈ symmetricModes N then 0 else evenSeries σ (cmPhysicalFrequency L n) *
        ‖coeff (T (PN σ L s N (ρ x))) n‖ ^ 2) =
      weightedA (fun n => evenSeries σ (cmPhysicalFrequency L n))
        (tailCut N (coeff (T (PN σ L s N (ρ x))))) := by
    unfold weightedA
    exact tsum_congr fun n => (a_tailCut_eq (fun n => evenSeries σ (cmPhysicalFrequency L n)) N
      (coeff (T (PN σ L s N (ρ x)))) n).symm
  have e4 : ∑ n ∈ symmetricModes N, evenSeries σ (2 * Real.pi * n / L) * ‖coeff x n‖ ^ 2 =
      ∑ n ∈ symmetricModes N, evenSeries σ (cmPhysicalFrequency L n) *
        ‖coeff (PN σ L s N (ρ x)) n‖ ^ 2 := by
    refine Finset.sum_equiv (Equiv.neg ℤ) (fun n => ?_) (fun n hn => ?_)
    · exact (mem_symmetricModes_neg N n).symm
    · have hc := hcoeffρP (-n)
      rw [neg_neg] at hc
      have hev : evenSeries σ (cmPhysicalFrequency L (-n)) = evenSeries σ (2 * Real.pi * n / L) := by
        have : cmPhysicalFrequency L (-n) = -(2 * Real.pi * n / L) := by
          unfold cmPhysicalFrequency; push_cast; ring
        rw [this]
        exact evenSeries_even σ _
      show evenSeries σ (2 * Real.pi * n / L) * ‖coeff x n‖ ^ 2 =
        evenSeries σ (cmPhysicalFrequency L (-n)) * ‖coeff (PN σ L s N (ρ x)) (-n)‖ ^ 2
      rw [hev, hc, if_pos hn, norm_neg]
  rw [hR, e1, hsplit, e2, e3, e4, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end Main

end NlsGge.Signed.Periodic.SonnetA2

end Chunk_sonnetA2_asm_main_lean

section Chunk_sonnetA2_bridgeOne_lean
/-! FP-06 prop 2 from the BUILT period-one bridge Prop `PhysicalJacobianBridgeOne` (module `PhysicalJacobianBridgeL`).
* `PhysicalJacobianBridgeLTail`: the built `PhysicalJacobianBridgeL` conclusions (verbatim) PLUS the two extra consequences
  of the period-one bridge that the d1/d2 steps need and that the built `PhysicalJacobianBridgeL` does not record:
  differentiability of `T`, and the Cameron--Martin tail `A_S((I−P_N)T(P_N y)) → 0`.
* `physicalJacobianBridgeLTail_of_one : PhysicalJacobianBridgeOne → PhysicalJacobianBridgeLTail` (transport as in
  `physicalJacobianBridgeL_of_one`, keeping `K` at period one).
* `fp06LikelihoodInProbability_of_LTail`, `fp06LikelihoodInProbability_of_bridgeOne`. -/
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace NlsGge.Signed.Periodic.SonnetA2
open NlsGge.Signed.Periodic.GaussianJacobianProbe (compressionAt)
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.Probability NlsGge.Birkhoff NlsGge.Sobolev38
open NlsGge.GKDefinitionDesign NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe NlsGge.Signed.Periodic.FP06HC
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.Signed.Periodic.FiniteGap
open NlsGge.Signed.Periodic.GaussianJacobianProbe (finiteDensity)

/-- The built `PhysicalJacobianBridgeL` (verbatim conclusions) with `T` differentiable and the tail convergence added. -/
def PhysicalJacobianBridgeLTail : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : NlsGge.Signed.IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hsUpper : s < 1 - 1 / p),
    letI : Fact (∀ ξ, 0 < NlsGge.Signed.evenSeries σ ξ) :=
      ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    ∀ (Γ : Measure (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) L s))
      [IsProbabilityMeasure Γ]
      (hΓ : Γ.map (cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s) =
        NlsGge.Measure.countableComplexGaussian
          (fun n => NlsGge.Signed.evenSeries σ (cmPhysicalFrequency L n))),
    ∃ (T : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) L s ≃ₜ
        CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) L s)
      (J : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) L s → ℝ),
      (∀ x, ∃ u : NlsGge.Pilot.PhysicalL2,
        NlsGge.Birkhoff.fourierSeq38 u =
          (fun n => (Real.sqrt L : ℂ) * cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s x n) ∧
        cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (T x) =
          (fun n => (Real.sqrt L : ℂ)⁻¹ * (physicalBirkhoff u : ℤ → ℂ) n) ∧
        cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (T.symm x) =
          (fun n => (Real.sqrt L : ℂ)⁻¹ * NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff
            (NlsGge.Pilot.reflectedFourierL2 u)) n)) ∧
      Measurable J ∧
      Γ.map T.symm = Γ.withDensity (fun x => ENNReal.ofReal (J x)) ∧
      (∀ᵐ x ∂Γ, 0 < J x) ∧ Integrable J Γ ∧ (∫ x, J x ∂Γ) = 1 ∧
      TendstoInMeasure Γ
        (finiteDensity (fun n => NlsGge.Signed.evenSeries σ (cmPhysicalFrequency L n))
          (cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s) T
          (fun N => NlsGge.Pilot.weightedRealProjectionContinuous
            (cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) L s)
            (NlsGge.Pilot.symmetricModes N))) atTop J ∧
      (∀ x, DifferentiableAt ℝ T x) ∧
      (∀ y, Tendsto (fun N : ℕ => weightedA (fun n => NlsGge.Signed.evenSeries σ (cmPhysicalFrequency L n))
        (tailCut N (cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (T (PN σ L s N y)))))
        atTop (𝓝 0))

/-- the tail version implies the built period-`L` bridge Prop (drop the two extra clauses) -/
theorem physicalJacobianBridgeL_of_LTail (h : PhysicalJacobianBridgeLTail) : PhysicalJacobianBridgeL := by
  intro p b hp hb σ hσ L hL s hs hsU Γ hΓp hΓ
  obtain ⟨T, J, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := h p b hp hb σ hσ L hL s hs hsU Γ hΓ
  exact ⟨T, J, h1, h2, h3, h4, h5, h6, h7⟩

/-! ### the consumer -/

theorem fp06LikelihoodInProbability_of_LTail (hB : PhysicalJacobianBridgeLTail) :
    FP06LikelihoodInProbability := by
  intro p b hp hb σ hσ L hL s hs1 hs2
  dsimp only
  intro Γ ℓ Ψ hΓp hΓm hℓ hΨm hΨ
  intro f hfm hfpos hfid
  have hF : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
    ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
  haveI := hΓp
  have hb' := hB p b hp hb σ hσ L hL s hs1 hs2 Γ hΓm
  obtain ⟨T, J, hcl, hJm0, hJac, hJpos, -, -, hJconv, hTd, htail⟩ := hb'
  have hsqrt : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hL).ne'
  have hTc : ∀ x, ∃ u : PhysicalL2,
      fourierSeq38 u = (fun n => (Real.sqrt L : ℂ) * cmPhysicalCoefficients (evenSeries σ) L s x n) ∧
      (fun n => (Real.sqrt L : ℂ) * cmPhysicalCoefficients (evenSeries σ) L s (T x) n) =
        (physicalBirkhoff u : ℤ → ℂ) := by
    intro x
    obtain ⟨u, hu, hTu, -⟩ := hcl x
    refine ⟨u, hu, funext fun n => ?_⟩
    rw [congrFun hTu n]
    exact mul_inv_cancel_left₀ hsqrt _
  have hTinvc : ∀ x, ∃ u : PhysicalL2,
      fourierSeq38 u = (fun n => (Real.sqrt L : ℂ) * cmPhysicalCoefficients (evenSeries σ) L s x n) ∧
      cmPhysicalCoefficients (evenSeries σ) L s (T.symm x) = fun n => (Real.sqrt L : ℂ)⁻¹ *
        fourierSeq38 (physicalInverseBirkhoff (reflectedFourierL2 u)) n := by
    intro x
    obtain ⟨u, hu, -, hTs⟩ := hcl x
    exact ⟨u, hu, hTs⟩
  have hTinvm : Measurable (⇑T.symm) := T.symm.continuous.measurable
  have hJm : AEMeasurable J Γ := hJm0.aemeasurable
  obtain ⟨ρ, hρ⟩ := rho_exists (σ := σ) L s
  have hρm := measurable_rho ρ hρ
  have hρρ := rho_rho ρ hρ
  have hΓρ := map_rho ρ hρ Γ hΓm
  have hRc := continuous_remTilde hp hb hσ L hL s hs1 hs2 ℓ hℓ
  obtain ⟨M, hM, hMw⟩ := weight_lower_L p b hp hb σ hσ L hL s hs1 hs2
  have hdet : ∀ y, Tendsto (fun N : ℕ => |LinearMap.det (compressionAt (⇑T) (PN σ L s N) y)|) atTop (𝓝 1) :=
    fun y => weighted_scaled_det (cmPhysicalAmbientWeight (evenSeries σ) L s) M hM hMw (Real.sqrt L)
      (Real.sqrt_pos.2 hL).ne' (⇑T) hTc hTd y
  have hB' : ∀ y, Tendsto (fun N : ℕ => Real.exp (-weightedA (fun n => evenSeries σ (cmPhysicalFrequency L n))
      (tailCut N (cmPhysicalCoefficients (evenSeries σ) L s (T (PN σ L s N y)))))) atTop (𝓝 1) := by
    intro y
    have h3 := (Real.continuous_exp.tendsto (-0 : ℝ)).comp (htail y).neg
    rw [neg_zero, Real.exp_zero] at h3
    exact h3
  have hPx : ∀ x, Tendsto (fun N : ℕ => PN σ L s N x) atTop (𝓝 x) :=
    fun x => weightedProjection_tendsto (cmPhysicalAmbientWeight (evenSeries σ) L s) x
  have hA : ∀ x, Tendsto (fun N : ℕ => Real.exp (-remTilde L s ℓ (PN σ L s N x))) atTop
      (𝓝 (Real.exp (-remTilde L s ℓ x))) :=
    fun x => ((Real.continuous_exp.comp hRc.neg).tendsto x).comp (hPx x)
  have hfmeas : ∀ N, AEStronglyMeasurable
      (fun x => fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x)) Γ := by
    intro N
    have : (fun x => fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x)) =
        fun x => planeLik σ L N (activeCoords L s (symmetricModes N) x) :=
      funext fun x => likelihood_coords L s N x
    rw [this]
    exact ((measurable_planeLik L hL N).comp (measurable_activeCoords L s _)).aestronglyMeasurable
  have hconv := tendstoInMeasure_factorization Γ ρ hρm hΓρ
    (fun N x => fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x))
    (fun N y => finiteDensity (fun n => evenSeries σ (cmPhysicalFrequency L n))
      (cmPhysicalCoefficients (evenSeries σ) L s) (⇑T) (fun N => PN σ L s N) N y)
    (fun N x => Real.exp (-remTilde L s ℓ (PN σ L s N x)))
    (fun N y => Real.exp (-weightedA (fun n => evenSeries σ (cmPhysicalFrequency L n))
      (tailCut N (cmPhysicalCoefficients (evenSeries σ) L s (T (PN σ L s N y))))))
    (fun N y => Real.exp (-(∑ n ∈ symmetricModes N, evenSeries σ (cmPhysicalFrequency L n) *
          ‖cmPhysicalCoefficients (evenSeries σ) L s (PN σ L s N (T (PN σ L s N y))) n‖ ^ 2) +
        ∑ n ∈ symmetricModes N, evenSeries σ (cmPhysicalFrequency L n) *
          ‖cmPhysicalCoefficients (evenSeries σ) L s (PN σ L s N y) n‖ ^ 2))
    (fun N y => |LinearMap.det (compressionAt (⇑T) (PN σ L s N) y)|)
    (fun x => Real.exp (-remTilde L s ℓ x)) J hfmeas
    (fun N x => likelihood_factorization hp hb hσ hs1 hs2 L hL ℓ hℓ ρ hρ (⇑T) hTc x N)
    (fun N y => rfl) hA hB' hdet hJconv
  set J' := hJm.mk J with hJ'
  have hJ'm : Measurable J' := hJm.measurable_mk
  have hJJ' : J =ᵐ[Γ] J' := hJm.ae_eq_mk
  have hJ'pos : ∀ᵐ x ∂Γ, 0 < J' x := by
    filter_upwards [hJpos, hJJ'] with x h1 h2
    rwa [← h2]
  have hJ'ρ : ∀ᵐ y ∂Γ, 0 < J' (ρ y) := by
    have : ∀ᵐ x ∂(Γ.map ρ), 0 < J' x := by rw [hΓρ]; exact hJ'pos
    exact ae_of_ae_map hρm.aemeasurable this
  have hJρ : ∀ᵐ y ∂Γ, J (ρ y) = J' (ρ y) := by
    have : ∀ᵐ x ∂(Γ.map ρ), J x = J' x := by rw [hΓρ]; exact hJJ'
    exact ae_of_ae_map hρm.aemeasurable this
  have hΨeq : Ψ = ρ ∘ ⇑T.symm :=
    funext fun x => psi_eq_rho_comp_L L s ℓ hℓ Ψ hΨ ρ hρ (⇑T.symm) hTinvc x
  have hmapΨ : Γ.map Ψ = Γ.withDensity (fun y => ENNReal.ofReal (J' (ρ y))) := by
    rw [hΨeq, ← Measure.map_map hρm hTinvm, hJac,
      withDensity_congr_ae (hJJ'.mono fun x hx => by rw [hx]),
      map_withDensity_invol Γ ρ hρm hρρ hΓρ _ hJ'm.ennreal_ofReal]
  have hhm : Measurable (fun y => ENNReal.ofReal (Real.exp (-remTilde L s ℓ y))) :=
    (Real.measurable_exp.comp hRc.measurable.neg).ennreal_ofReal
  have hR : (fun z => ENNReal.ofReal (Real.exp (-remainderLFP (evenSeries σ) L
        (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))))) =
      fun z => (fun y => ENNReal.ofReal (Real.exp (-remTilde L s ℓ y))) (Ψ z) := by
    funext z
    rw [remTilde_psi L hL s ℓ hℓ Ψ hΨ z]
  rw [hR, map_withDensity_comp Γ Ψ hΨm _ hhm, hmapΨ,
    ← withDensity_mul Γ (f := fun y => ENNReal.ofReal (J' (ρ y)))
      (g := fun y => ENNReal.ofReal (Real.exp (-remTilde L s ℓ y))) (hJ'm.comp hρm).ennreal_ofReal hhm] at hfid
  have hae := (withDensity_eq_iff_of_sigmaFinite
    ((hJ'm.comp hρm).ennreal_ofReal.mul hhm).aemeasurable hfm.ennreal_ofReal.aemeasurable).1 hfid
  have hfae : ∀ᵐ x ∂Γ, f x = J' (ρ x) * Real.exp (-remTilde L s ℓ x) := by
    filter_upwards [hae, hfpos, hJ'ρ] with x h1 h2 h3
    change ENNReal.ofReal (J' (ρ x)) * ENNReal.ofReal (Real.exp (-remTilde L s ℓ x)) = ENNReal.ofReal (f x) at h1
    rw [← ENNReal.ofReal_mul h3.le] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff (by positivity) h2.le).1 h1).symm
  refine hconv.congr (fun N => Filter.EventuallyEq.rfl) ?_
  filter_upwards [hfae, hJρ] with x h1 h2
  show Real.exp (-remTilde L s ℓ x) * J (ρ x) = f x
  rw [h1, ← h2]
  ring

/-- `T = id + ι ∘ K` with `K` differentiable is differentiable -/
theorem differentiableAt_of_add {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : E → E) (ι : V →L[ℝ] E) (K : E → V)
    (hT : ∀ x, T x = x + ι (K x)) (hK : ∀ x, DifferentiableAt ℝ K x) (x : E) :
    DifferentiableAt ℝ T x := by
  have : T = fun y => y + ι (K y) := funext hT
  rw [this]
  exact differentiableAt_id.add (ι.differentiableAt.comp x (hK x))

/-! ### transport from period one (as `physicalJacobianBridgeL_of_one`, keeping `K`) -/

open NlsGge.Signed.Periodic.PeriodTransport in
theorem physicalJacobianBridgeLTail_of_one (h1 : PhysicalJacobianBridgeOne) :
    PhysicalJacobianBridgeLTail := by
  intro p b hp hb σ hσ L hL s hs hsU
  intro Γ hΓp hΓ
  have hp0 : 0 < p := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hσc := hσ
  obtain ⟨B, η, hσW⟩ := hσc
  obtain ⟨-, hσ'W, hfreq⟩ := convexReference_physical_period L hL p b hp hb σ B η hσW
  have hσ'c : NlsGge.Signed.IsConvexReference p (b / L) (CP7PhysicalPeriodProbe.scaledCoefficients L σ) :=
    ⟨B / L, η / L, hσ'W⟩
  have hb' : 0 < b / L := div_pos hb hL
  have F : Fact (∀ ξ, 0 < NlsGge.Signed.evenSeries σ ξ) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos (by linarith) hσ⟩
  have F' : Fact (∀ ξ, 0 < NlsGge.Signed.evenSeries (CP7PhysicalPeriodProbe.scaledCoefficients L σ) ξ) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos (by linarith) hσ'c⟩
  set S := NlsGge.Signed.evenSeries σ with hSdef
  set S' := NlsGge.Signed.evenSeries (CP7PhysicalPeriodProbe.scaledCoefficients L σ) with hS'def
  have hSpos : ∀ ξ, 0 < S ξ := F.out
  have hq : ∀ n : ℤ, L * S' (cmPhysicalFrequency 1 n) = S (cmPhysicalFrequency L n) := hfreq
  have hc : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hC1 : 0 ≤ L⁻¹ * (max 1 ((L⁻¹) ^ 2)) ^ s := by positivity
  have hC2 : 0 ≤ L * (max 1 (L ^ 2)) ^ s := by positivity
  have hw1 := weight_cmp_one S S' L s hL hs0 hSpos hq
  have hw2 := weight_cmp_two S S' L s hL hs0 hSpos hq
  let Θ : NlsGge.Pilot.WeightedRealHilbert (cmPhysicalAmbientWeight S L s) ≃L[ℝ]
      NlsGge.Pilot.WeightedRealHilbert (cmPhysicalAmbientWeight S' 1 s) :=
    scaleEquiv (cmPhysicalAmbientWeight S L s) (cmPhysicalAmbientWeight S' 1 s) (Real.sqrt L)
      (L⁻¹ * (max 1 ((L⁻¹) ^ 2)) ^ s) (L * (max 1 (L ^ 2)) ^ s) hc hC1 hC2 hw1 hw2
  have hΘc : ∀ (x : NlsGge.Pilot.WeightedRealHilbert (cmPhysicalAmbientWeight S L s)) (n : ℤ),
      cmPhysicalCoefficients S' 1 s (Θ x) n = (Real.sqrt L : ℂ) * cmPhysicalCoefficients S L s x n := fun x n => rfl
  have hΘsc : ∀ (y : NlsGge.Pilot.WeightedRealHilbert (cmPhysicalAmbientWeight S' 1 s)) (n : ℤ),
      cmPhysicalCoefficients S L s (Θ.symm y) n = (Real.sqrt L : ℂ)⁻¹ * cmPhysicalCoefficients S' 1 s y n :=
    fun y n => by
      have : cmPhysicalCoefficients S L s (Θ.symm y) n =
          (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * cmPhysicalCoefficients S' 1 s y n := rfl
      rw [this]; push_cast; rfl
  have hΘm : Measurable Θ := Θ.continuous.measurable
  have hmc : Measurable (cmPhysicalCoefficients S L s) :=
    (measurableEmbedding_cmPhysicalCoefficients S L s).measurable
  have hmc1 : Measurable (cmPhysicalCoefficients S' 1 s) :=
    (measurableEmbedding_cmPhysicalCoefficients S' 1 s).measurable
  have hΓ1 : (Γ.map Θ).map (cmPhysicalCoefficients S' 1 s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S' (cmPhysicalFrequency 1 n)) := by
    rw [Measure.map_map hmc1 hΘm]
    have hcomp : (cmPhysicalCoefficients S' 1 s ∘ Θ) =
        scaleSeq (fun _ => Real.sqrt L) ∘ cmPhysicalCoefficients S L s := rfl
    rw [hcomp, ← Measure.map_map (measurable_scaleSeq _) hmc, hΓ]
    refine map_scaleSeq_countableComplexGaussian _ _ _ (fun n => hSpos _) (fun _ => hc.ne') (fun n => ?_)
    have h := hq n
    change L * S' (cmPhysicalFrequency 1 n) = evenSeries σ (cmPhysicalFrequency L n) at h
    rw [Real.sq_sqrt hL.le, eq_div_iff hL.ne']
    linarith
  haveI : IsProbabilityMeasure (Γ.map Θ) := inferInstance
  haveI hG1 : IsGaussian (Γ.map Θ) :=
    (physicalFourierGaussian_isGaussian_centered S' 1 s (Γ.map Θ) hΓ1 one_pos hs).1
  obtain ⟨T1, hφ1, K, Kinv, hT, hTinv, hKa, hKia, D, hD1, hD2, hD3, hD4, d, hLGD, hrest⟩ :=
    h1 p (b / L) hp hb' _ hσ'c s hs hsU (Γ.map Θ) hΓ1
  obtain ⟨hmap, hpos, hint, hI, hconv⟩ := hrest
  obtain ⟨J', hJm, hmapL, hposL, hintL, hIL, hconvL⟩ := transport_density Θ Γ T1 _ _ hmap hpos hint hI hconv
  have hP : ∀ N (x : NlsGge.Pilot.WeightedRealHilbert (cmPhysicalAmbientWeight S L s)),
      Θ (NlsGge.Pilot.weightedRealProjectionContinuous (cmPhysicalAmbientWeight S L s)
        (NlsGge.Pilot.symmetricModes N) x) =
      NlsGge.Pilot.weightedRealProjectionContinuous (cmPhysicalAmbientWeight S' 1 s)
        (NlsGge.Pilot.symmetricModes N) (Θ x) :=
    fun N x => scaleFwd_proj _ _ _ _ _ hw1 _ x
  refine ⟨conj Θ T1, J', ?_, hJm, hmapL, hposL, hintL, hIL, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨u, hu1, hu2, hu3⟩ := hφ1 (Θ x)
    refine ⟨u, ?_, ?_, ?_⟩
    · rw [hu1]; rfl
    · funext n
      change cmPhysicalCoefficients S L s (Θ.symm (T1 (Θ x))) n = _
      rw [hΘsc, hu2]
    · funext n
      change cmPhysicalCoefficients S L s (Θ.symm (T1.symm (Θ x))) n = _
      rw [hΘsc, hu3]
  · refine TendstoInMeasure.congr' (Eventually.of_forall fun N => Eventually.of_forall fun x => ?_)
      EventuallyEq.rfl hconvL
    exact (finiteDensity_conj Θ T1 _ _ hP _ _ L (fun n => (hq n).symm) hL _ _ hΘc N x).symm
  · -- differentiability of `T_L = Θ⁻¹ ∘ T₁ ∘ Θ`
    intro x
    have hT1d : DifferentiableAt ℝ (⇑T1) (Θ x) :=
      differentiableAt_of_add (⇑T1) _ K hT (fun z => (hKa z (Set.mem_univ _)).differentiableAt) (Θ x)
    exact (Θ.symm.differentiableAt).comp x (hT1d.comp x Θ.differentiableAt)
  · -- the Cameron--Martin tail, from period one
    intro y
    have hKc : Continuous K := continuousOn_univ.1 hKa.continuousOn
    have hd2 := physical_tail_tendsto_zero S' 1 s one_pos hs (Γ.map Θ) hΓ1
    dsimp only at hd2
    have h3 := (hd2 K hKc (Θ y)).2.1
    have hTL : ∀ (z : NlsGge.Pilot.WeightedRealHilbert (cmPhysicalAmbientWeight S L s)) (n : ℤ),
        cmPhysicalCoefficients S L s (conj Θ T1 z) n =
          (Real.sqrt L : ℂ)⁻¹ * cmPhysicalCoefficients S' 1 s (T1 (Θ z)) n := fun z n => hΘsc _ n
    have htail : ∀ N, weightedA (fun n => S (cmPhysicalFrequency L n))
        (tailCut N (cmPhysicalCoefficients S L s (conj Θ T1 (PN σ L s N y)))) =
        weightedA (fun n => S' (cmPhysicalFrequency 1 n))
          (tailCut N (cmPhysicalCoefficients S' 1 s (T1 (PN (CP7PhysicalPeriodProbe.scaledCoefficients L σ) 1 s N (Θ y))))) := by
      intro N
      unfold weightedA
      refine tsum_congr fun n => ?_
      have e1 := a_tailCut_eq (fun n => S (cmPhysicalFrequency L n)) N
        (cmPhysicalCoefficients S L s (conj Θ T1 (PN σ L s N y))) n
      have e2 := a_tailCut_eq (fun n => S' (cmPhysicalFrequency 1 n)) N
        (cmPhysicalCoefficients S' 1 s (T1 (PN (CP7PhysicalPeriodProbe.scaledCoefficients L σ) 1 s N (Θ y)))) n
      refine e1.trans (Eq.trans ?_ e2.symm)
      by_cases hn : n ∈ symmetricModes N
      · simp only [hn, if_true]
      · simp only [hn, if_false]
        have hPy : Θ (PN σ L s N y) = PN (CP7PhysicalPeriodProbe.scaledCoefficients L σ) 1 s N (Θ y) := hP N y
        have e3 := hTL (PN σ L s N y) n
        rw [hPy] at e3
        show S (cmPhysicalFrequency L n) * ‖cmPhysicalCoefficients S L s (conj Θ T1 (PN σ L s N y)) n‖ ^ 2 = _
        rw [e3, ← hq n, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.le, mul_pow,
          inv_pow, Real.sq_sqrt hL.le]
        field_simp
    have htl := fun N => tailCut_T (σ := CP7PhysicalPeriodProbe.scaledCoefficients L σ) 1 s T1 _ hT N (Θ y)
    refine h3.congr (fun N => ?_)
    rw [htail N, htl N]

theorem fp06LikelihoodInProbability_of_bridgeOne (h1 : PhysicalJacobianBridgeOne) :
    FP06LikelihoodInProbability :=
  fp06LikelihoodInProbability_of_LTail (physicalJacobianBridgeLTail_of_one h1)

end NlsGge.Signed.Periodic.SonnetA2


end Chunk_sonnetA2_bridgeOne_lean
