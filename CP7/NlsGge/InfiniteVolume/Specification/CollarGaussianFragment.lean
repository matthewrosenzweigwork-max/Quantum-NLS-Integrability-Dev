import NlsGge.InfiniteVolume.Specification.CollarMarkovDecomposition
import NlsGge.InfiniteVolume.Specification.CollarResidualPackage
import NlsGge.InfiniteVolume.Specification.CollarEnergyLocality
import NlsGge.InfiniteVolume.Specification.CollarLocality
import NlsGge.InfiniteVolume.Specification.GaussianClass
import NlsGge.InfiniteVolume.Specification.Exterior
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Specification.HSACarrierEqualities
import NlsGge.InfiniteVolume.Fields.LocalizationSymbols
import NlsGge.Signed.PeriodicGaussian

/-!
SP-03 (author `signed2`): consequences of the collar Markov decomposition: component residual independence,
covariance identity and the `collar_gaussian_fragment` statement.  Only the new declarations of the former part 3e.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal
noncomputable section

namespace NlsGge.Specification.SP03

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability
open NlsGge.Probability.Residual
open NlsGge.Thermodynamic.GaussianLocalization

/-! ### Part 3e: consequences of the collar Markov decomposition -/

section Markov

open NlsGge.Thermodynamic.HSACarrierProbe NlsGge.Specification

theorem hf0_of_collars {L : ℝ} (r : CollaredRegion) {c : RationalCollaredInterval}
    (hc : c ∈ r.components) (f : SmoothPeriodic L)
    (hcoll : ∀ x ∈ r.collars, f.val.toFun x = 0) :
    ∀ y, y ∈ periodized L c.padded →
      y ∈ (periodized L (Set.Icc (c.left : ℝ) c.right))ᶜ → f.val.toFun y = 0 := by
  intro y hy1 hy2
  obtain ⟨k, hk⟩ := hy1
  have hk' : y - (k : ℝ) * L ∈ c.collars := by
    apply padded_diff_Icc_subset_collars
    refine ⟨hk, fun hI => hy2 ⟨k, hI⟩⟩
  have hv := hcoll _ (Set.mem_iUnion₂.mpr ⟨c, hc, hk'⟩)
  rw [← f.property.sub_int_mul_eq k]
  exact hv

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
  {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
  [hS : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ)]
  {L : ℝ} (hL : 0 < L)
  (Γ : Measure (GaussianHilbert (evenSeries sc) L 1))
  [hG : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
    (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ]
  (hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L 1) = fourierCoordinateLaw (evenSeries sc) L)
  (hCM : ∀ h : CameronMartinSpace Γ,
    Summable (fun n : ℤ => evenSeries sc (physicalFrequency L n) *
      ‖cmPhysicalCoefficients (evenSeries sc) L 1 (cameronMartinInclusion Γ h) n‖ ^ 2))
  (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
    physicalSobolevWeight L m n / evenSeries sc (physicalFrequency L n)))

include hsum in
/-- The piece of a vector of `Vᗮ` carried by one component. -/
theorem piece_decomp
    (hcenter : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
    (hd : CMData (evenSeries sc) L Γ)
    (r : CollaredRegion) (hcell : PatchInCell r.paddedPatch L)
    (D : Set ↥((r.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ)) (hDd : Dense D)
    {c : RationalCollaredInterval} (hc : c ∈ r.components)
    (h : CameronMartinSpace Γ) (hh : h ∈ (collarSpan hL Γ hsum r.collarPatch D)ᗮ) :
    ∃ q : CameronMartinSpace Γ,
      q ∈ intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior ∧
      (∀ y ∈ periodized L c.padded,
        (fld (lt_trans (by norm_num) hp) hb hsc hL Γ (h - q)).val.toFun y = 0) ∧
      (∀ y ∈ (periodized L (Set.Icc (c.left : ℝ) c.right))ᶜ,
        (fld (lt_trans (by norm_num) hp) hb hsc hL Γ q).val.toFun y = 0) ∧
      (∀ y ∈ periodized L c.padded,
        (fld (lt_trans (by norm_num) hp) hb hsc hL Γ q).val.toFun y =
          (fld (lt_trans (by norm_num) hp) hb hsc hL Γ h).val.toFun y) ∧
      inner ℝ (h - q) q = 0 := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hA0 := mem_collarSpan_orth_iff hp hb hsc hL Γ hsum hcenter r.collarPatch D hDd h
  have hcoll := hA0.1 hh
  have hmemH := fun (c : RationalCollaredInterval) (h : CameronMartinSpace Γ) =>
    mem_H_iff hp hb hsc hL Γ hΓ hCM hsum c h
  have hO1 : IsOpen (periodized L c.padded) := isOpen_periodized L isOpen_Ioo
  have hO2 : IsOpen (periodized L (Set.Icc (c.left : ℝ) c.right))ᶜ :=
    (isClosed_periodized_Icc hL _ _).isOpen_compl
  have hcover : ∀ x, x ∈ periodized L c.padded ∨
      x ∈ (periodized L (Set.Icc (c.left : ℝ) c.right))ᶜ := by
    intro x
    by_cases hx : x ∈ periodized L (Set.Icc (c.left : ℝ) c.right)
    · exact Or.inl (periodized_mono L (Icc_subset_padded c) hx)
    · exact Or.inr hx
  have hper := periodized_add L c.padded
  have hf0 := hf0_of_collars r hc (fld hp0 hb hsc hL Γ h) hcoll
  obtain ⟨q, hq⟩ := exists_piece_vector hp0 hb hsc hL hd h hO1 hO2 hcover hper hf0
  have hqv : ∀ y ∈ (periodized L (Set.Icc (c.left : ℝ) c.right))ᶜ,
      (fld hp0 hb hsc hL Γ q).val.toFun y = 0 := by
    intro y hy
    rw [hq y]
    by_cases hy1 : y ∈ periodized L c.padded
    · rw [Set.indicator_of_mem hy1]; exact hf0 y hy1 hy
    · rw [Set.indicator_of_notMem hy1]
  have hqH : q ∈ intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior := by
    rw [hmemH]; exact hqv
  have hrest : ∀ y ∈ periodized L c.padded,
      (fld hp0 hb hsc hL Γ (h - q)).val.toFun y = 0 := by
    intro y hy
    rw [fld_sub hp0 hb hsc hL h q y, hq y, Set.indicator_of_mem hy, sub_self]
  refine ⟨q, hqH, hrest, hqv, fun y hy => by rw [hq y, Set.indicator_of_mem hy], ?_⟩
  exact inner_eq_zero_of_cover hp0 hb hsc hL hd (h - q) q hO2 hO1
    (fun y => (hcover y).symm) hqv hrest

include hsum in
/-- Key locality fact: the residual representer of a functional that only sees the field on
the padded neighbourhood of one component is supported on that component. -/
theorem residual_mem_H_of_local
    (hcenter : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
    (hd : CMData (evenSeries sc) L Γ)
    (r : CollaredRegion) (hcell : PatchInCell r.paddedPatch L)
    (D : Set ↥((r.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ)) (hDd : Dense D)
    {c : RationalCollaredInterval} (hc : c ∈ r.components)
    (ℓ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ)
    (hℓ : ∀ w : CameronMartinSpace Γ,
      (∀ y ∈ periodized L c.padded,
        (fld (lt_trans (by norm_num) hp) hb hsc hL Γ w).val.toFun y = 0) →
        ℓ (cameronMartinInclusion Γ w) = 0) :
    residualElem Γ (collarFamily hL hsum r.collarPatch D) ℓ ∈
      intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hA1 := (collar_markov_decomposition_generic hp hb hsc hL Γ hΓ hCM hsum hcenter hd r hcell
    D hDd).2.1
  haveI := cmProj Γ (Set.range fun d => gaussianDualInFirstChaos Γ
    (collarFamily hL hsum r.collarPatch D d))
  haveI hVproj : (collarSpan hL Γ hsum r.collarPatch D).HasOrthogonalProjection :=
    cmProj Γ (Set.range fun d => gaussianDualInFirstChaos Γ
    (collarFamily hL hsum r.collarPatch D d))
  have hV : (Submodule.span ℝ (Set.range fun d => gaussianDualInFirstChaos Γ
      (collarFamily hL hsum r.collarPatch D d))).topologicalClosure =
      collarSpan hL Γ hsum r.collarPatch D := rfl
  set e := residualElem Γ (collarFamily hL hsum r.collarPatch D) ℓ with he_def
  have heV : e ∈ (collarSpan hL Γ hsum r.collarPatch D)ᗮ := by
    rw [← hV]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have hinner : ∀ w ∈ (collarSpan hL Γ hsum r.collarPatch D)ᗮ,
      inner ℝ e w = ℓ (cameronMartinInclusion Γ w) := by
    intro w hw
    have h1 : inner ℝ (gaussianDualInFirstChaos Γ ℓ) w = ℓ (cameronMartinInclusion Γ w) := by
      have := cameronMartinInclusion_dual Γ (by exact hcenter) w (by exact ℓ)
      exact this.symm
    have h2 : inner ℝ ((collarSpan hL Γ hsum r.collarPatch D).starProjection
        (gaussianDualInFirstChaos Γ ℓ)) w = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _) hw
    have hexp : e = gaussianDualInFirstChaos Γ ℓ - (collarSpan hL Γ hsum r.collarPatch D).starProjection
        (gaussianDualInFirstChaos Γ ℓ) := rfl
    calc inner ℝ e w = inner ℝ (gaussianDualInFirstChaos Γ ℓ -
          (collarSpan hL Γ hsum r.collarPatch D).starProjection (gaussianDualInFirstChaos Γ ℓ)) w := by
          rw [hexp]
      _ = inner ℝ (gaussianDualInFirstChaos Γ ℓ) w - inner ℝ ((collarSpan hL Γ hsum r.collarPatch D).starProjection
          (gaussianDualInFirstChaos Γ ℓ)) w := inner_sub_left _ _ _
      _ = ℓ (cameronMartinInclusion Γ w) := by rw [h1, h2, sub_zero]
  obtain ⟨q, hqH, hrest, hqv, hqf, horth⟩ :=
    piece_decomp hp hb hsc hL Γ hΓ hCM hsum hcenter hd r hcell D hDd hc e heV
  have hw : e - q ∈ (collarSpan hL Γ hsum r.collarPatch D)ᗮ :=
    Submodule.sub_mem _ heV (hA1 c hc hqH)
  have h1 : inner ℝ e (e - q) = 0 := by
    rw [hinner _ hw]; exact hℓ _ hrest
  have h2 : inner ℝ (e - q) (e - q) = 0 := by
    have h3 : inner ℝ (e - q) (e - q) = inner ℝ (e - q) e - inner ℝ (e - q) q :=
      inner_sub_right _ _ _
    rw [h3, horth, real_inner_comm, h1, sub_zero]
  have : e - q = 0 := inner_self_eq_zero.mp h2
  have heq : e = q := sub_eq_zero.mp this
  rw [heq]; exact hqH


include hp hb hsc hΓ hCM hsum in
/-- Cross-covariances of residual evaluations on distinct components vanish. -/
theorem residual_cross_inner_zero
    (hcenter : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
    (hd : CMData (evenSeries sc) L Γ)
    (r : CollaredRegion) (hcell : PatchInCell r.paddedPatch L)
    (D : Set ↥((r.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ)) (hDd : Dense D)
    {c d : RationalCollaredInterval} (hc : c ∈ r.components) (hd' : d ∈ r.components)
    (hcd : c ≠ d) {x y : ℝ} (hx : x ∈ c.interior) (hy : y ∈ d.interior) (bx by' : Bool) :
    inner ℝ (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum bx x))
      (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum by' y)) = 0 := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hloc : ∀ {e : RationalCollaredInterval} {z : ℝ}, z ∈ e.interior → ∀ (bz : Bool),
      ∀ w : CameronMartinSpace Γ,
        (∀ y ∈ periodized L e.padded,
          (fld hp0 hb hsc hL Γ w).val.toFun y = 0) →
          evRe hL hsum bz z (cameronMartinInclusion Γ w) = 0 := by
    intro e z hz bz w hw
    have hzp : z ∈ periodized L e.padded :=
      subset_periodized L _ (Icc_subset_padded e (by
        simp only [RationalCollaredInterval.interior, Set.mem_Ioo] at hz
        exact ⟨hz.1.le, hz.2.le⟩))
    have hfz := hw z hzp
    have hev : (fld hp0 hb hsc hL Γ w).val.toFun z =
        Lift.pointEvalC (evenSeries sc) L 1 hL hsum z (cameronMartinInclusion Γ w) :=
      hilbertSmooth_eval hp0 hb hsc 1 hL hsum z _
    rw [hev] at hfz
    cases bz
    · simp [evRe, hfz]
    · simp [evRe, hfz]
  have h1 := residual_mem_H_of_local hp hb hsc hL Γ hΓ hCM hsum hcenter hd r hcell D hDd hc
    (evRe hL hsum bx x) (hloc hx bx)
  have h2 := residual_mem_H_of_local hp hb hsc hL Γ hΓ hCM hsum hcenter hd r hcell D hDd hd'
    (evRe hL hsum by' y) (hloc hy by')
  have hA2 := (collar_markov_decomposition_generic hp hb hsc hL Γ hΓ hCM hsum hcenter hd r hcell
    D hDd).2.2.1 c hc d hd' hcd
  have h3 := hA2 h1
  have h4 := (Submodule.mem_orthogonal _ _).1 h3 _ h2
  rw [real_inner_comm]
  exact h4


include hp hb hsc hΓ hCM hsum in
/-- Independence of the component residual fluctuations (statement fragment `iIndepFun`). -/
theorem component_residuals_iIndepFun
    (hcenter : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
    (hd : CMData (evenSeries sc) L Γ)
    (r : CollaredRegion) (hcell : PatchInCell r.paddedPatch L)
    (D : Set ↥((r.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ)) (hDd : Dense D)
    (γ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure γ]
    (M : SmoothPeriodic L → SmoothPeriodic L)
    (hGP : IsGaussianProcess (fun (j : ℝ × Bool) (u : SmoothPeriodic L) => resEval L M j u) γ)
    (hcov : ∀ j j' : ℝ × Bool, (∫ u, resEval L M j u * resEval L M j' u ∂γ) =
      inner ℝ (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum j.2 j.1))
        (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum j'.2 j'.1)))
    (hmean : ∀ j : ℝ × Bool, (∫ u, resEval L M j u ∂γ) = 0) :
    iIndepFun (fun (c : {c : RationalCollaredInterval // c ∈ r.components})
        (u : SmoothPeriodic L) =>
      SmoothField.restrict
        (show (⟨c.val.interior, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ ⊤ from le_top)
        (SmoothField.ofContDiff (fun x => u.val.toFun x - (M u).val.toFun x)
          ((smoothPeriodic_contDiff L u).sub (smoothPeriodic_contDiff L (M u))))) γ := by
  classical
  let T := {c : RationalCollaredInterval // c ∈ r.components}
  let S : T → Type := fun c => {x : ℝ // x ∈ c.val.interior} × Bool
  let Xp : (c : T) → S c → SmoothPeriodic L → ℝ := fun c s u => resEval L M (s.1.1, s.2) u
  have hGPp : IsGaussianProcess (fun (p : Σ c : T, S c) (u : SmoothPeriodic L) => Xp p.1 p.2 u) γ :=
    hGP.comp_right (fun p : (Σ c : T, S c) => ((p.2.1.1 : ℝ), p.2.2))
  have hmeasX : ∀ c s, AEMeasurable (Xp c s) γ := fun c s => hGPp.aemeasurable ⟨c, s⟩
  have hcovX : ∀ c d : T, c ≠ d → ∀ (s₁ : S c) (s₂ : S d),
      cov[Xp c s₁, Xp d s₂; γ] = 0 := by
    intro c d hcd s₁ s₂
    have hm1 : MemLp (Xp c s₁) 2 γ := (hGPp.hasGaussianLaw_eval ⟨c, s₁⟩).memLp_two
    have hm2 : MemLp (Xp d s₂) 2 γ := (hGPp.hasGaussianLaw_eval ⟨d, s₂⟩).memLp_two
    rw [covariance_eq_sub hm1 hm2]
    have h1 : γ[Xp c s₁] = 0 := hmean _
    have h2 : γ[Xp d s₂] = 0 := hmean _
    have h3 : γ[Xp c s₁ * Xp d s₂] = 0 := by
      have := hcov (s₁.1.1, s₁.2) (s₂.1.1, s₂.2)
      refine this.trans ?_
      exact residual_cross_inner_zero hp hb hsc hL Γ hΓ hCM hsum hcenter hd r hcell D hDd
        c.2 d.2 (fun h => hcd (Subtype.ext h)) s₁.1.2 s₂.1.2 s₁.2 s₂.2
    rw [h1, h2, h3]; ring
  have hind := hGPp.iIndepFun_of_covariance_eq_zero hmeasX hcovX
  rw [iIndepFun_iff_iIndep] at hind ⊢
  refine iIndep_of_iIndep_of_le hind (fun c => ?_)
  -- measurability of the component field with respect to the component process
  let Yc : SmoothPeriodic L → (S c → ℝ) := fun u s => Xp c s u
  let mY : MeasurableSpace (SmoothPeriodic L) := MeasurableSpace.comap Yc inferInstance
  have hcoord : ∀ s : S c, Measurable[mY] (fun u => Xp c s u) := fun s =>
    (measurable_pi_apply s).comp (comap_measurable Yc)
  refine Measurable.comap_le (m₁ := mY) ?_
  refine (@measurable_into_smoothPatch_iff
    (⟨c.val.interior, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) (SmoothPeriodic L) mY _).2 ?_
  intro x hx
  have hre : Measurable[mY] (fun u : SmoothPeriodic L =>
      (u.val.toFun x - (M u).val.toFun x).re) := hcoord (⟨x, hx⟩, true)
  have him : Measurable[mY] (fun u : SmoothPeriodic L =>
      (u.val.toFun x - (M u).val.toFun x).im) := hcoord (⟨x, hx⟩, false)
  have heq : (fun u : SmoothPeriodic L =>
      (SmoothField.restrict
        (show (⟨c.val.interior, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ ⊤ from le_top)
        (SmoothField.ofContDiff (fun x => u.val.toFun x - (M u).val.toFun x)
          ((smoothPeriodic_contDiff L u).sub (smoothPeriodic_contDiff L (M u))))).toFun x) =
      fun u => (((u.val.toFun x - (M u).val.toFun x).re : ℝ) : ℂ) +
        ((u.val.toFun x - (M u).val.toFun x).im : ℝ) * Complex.I := by
    funext u
    have hxU : x ∈ ((⟨c.val.interior, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ) := hx
    simp only [SmoothField.restrict, SmoothField.ofContDiff]
    rw [Set.indicator_of_mem hxU]
    exact (Complex.re_add_im _).symm
  rw [heq]
  exact (Complex.measurable_ofReal.comp hre).add ((Complex.measurable_ofReal.comp him).mul_const _)

end Markov

end NlsGge.Specification.SP03

/-! Verbatim copies of `residualPeriodicField`, `sourceLocalObservable`,
`sourcePhysicalCMHasSummableEnergy` and `sourceIntrinsicCovarianceIdentity` from
-/
namespace NlsGge.Specification

open NlsGge.InfiniteVolume NlsGge.Probability NlsGge.Signed NlsGge.Signed.Periodic

def residualPeriodicField (L : ℝ) (M : SmoothPeriodic L → SmoothPeriodic L)
    (u : SmoothPeriodic L) : SmoothPeriodic L :=
  ⟨SmoothField.ofContDiff (fun x => u.val.toFun x - (M u).val.toFun x)
      ((smoothPeriodic_contDiff L u).sub (smoothPeriodic_contDiff L (M u))),
    u.property.sub (M u).property⟩

def sourceLocalObservable {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    [hS : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ)]
    {L : ℝ} (hL : 0 < L)
    (Γ : Measure (GaussianHilbert (evenSeries sc) L 1))
    [hG : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
      (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L 1) = fourierCoordinateLaw (evenSeries sc) L)
    (hCM : ∀ h : CameronMartinSpace Γ,
      Summable (fun n : ℤ => evenSeries sc (physicalFrequency L n) *
        ‖cmPhysicalCoefficients (evenSeries sc) L 1
          (cameronMartinInclusion Γ h) n‖ ^ 2))
    (A : Set ℝ) (F : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ) : Prop :=
  ∀ h : CameronMartinSpace Γ,
    (∀ x ∈ A, NlsGge.Thermodynamic.HSACarrierProbe.cmPhysicalField
      hp hb hsc hL Γ hΓ hCM h x = 0) →
      F (cameronMartinInclusion Γ h) = 0

def sourcePhysicalCMHasSummableEnergy {S : ℝ → ℝ}
    [hS : Fact (∀ ξ : ℝ, 0 < S ξ)] {L : ℝ}
    (Γ : Measure (GaussianHilbert S L 1))
    [hG : @IsGaussian (GaussianHilbert S L 1) _ _
      (inferInstance : NormedSpace ℝ (GaussianHilbert S L 1)).toModule _ Γ] : Prop :=
  ∀ h : CameronMartinSpace Γ,
    Summable (fun n : ℤ => S (physicalFrequency L n) *
      ‖cmPhysicalCoefficients S L 1 (cameronMartinInclusion Γ h) n‖ ^ 2)

def sourceIntrinsicCovarianceIdentity {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    [hS : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ)]
    {L : ℝ} (hL : 0 < L)
    (Γ : Measure (GaussianHilbert (evenSeries sc) L 1))
    [hG : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
      (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L 1) = fourierCoordinateLaw (evenSeries sc) L)
    (hCM : ∀ h : CameronMartinSpace Γ,
      Summable (fun n : ℤ => evenSeries sc (physicalFrequency L n) *
        ‖cmPhysicalCoefficients (evenSeries sc) L 1
          (cameronMartinInclusion Γ h) n‖ ^ 2))
    (A : Set ℝ) (γ : Measure (SmoothPeriodic L))
    (M : SmoothPeriodic L → SmoothPeriodic L)
    (K : SmoothPeriodic L → GaussianHilbert (evenSeries sc) L 1) : Prop :=
  ∀ F G : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ,
    sourceLocalObservable hp hb hsc hL Γ hΓ hCM A F →
    sourceLocalObservable hp hb hsc hL Γ hΓ hCM A G →
    let f : SmoothPeriodic L → ℝ := fun u => F (K (residualPeriodicField L M u))
    let g : SmoothPeriodic L → ℝ := fun u => G (K (residualPeriodicField L M u))
    Integrable f γ ∧ Integrable g γ ∧
      (∫ u, (f u - ∫ v, f v ∂γ) * (g u - ∫ v, g v ∂γ) ∂γ) =
        @NlsGge.Thermodynamic.HSACarrierProbe.intrinsicCenteredConditionalCovariance
          p b hp hb sc hsc hS L hL Γ hG hΓ hCM A F G


end NlsGge.Specification

namespace NlsGge.Specification.SP03

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability
open NlsGge.Probability.Residual
open NlsGge.Thermodynamic.GaussianLocalization


section Covariance

open NlsGge.Thermodynamic.HSACarrierProbe NlsGge.Specification

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
  {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
  [hS : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ)]
  {L : ℝ} (hL : 0 < L)
  (Γ : Measure (GaussianHilbert (evenSeries sc) L 1))
  [hG : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
    (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ]
  (hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L 1) = fourierCoordinateLaw (evenSeries sc) L)
  (hCM : ∀ h : CameronMartinSpace Γ,
    Summable (fun n : ℤ => evenSeries sc (physicalFrequency L n) *
      ‖cmPhysicalCoefficients (evenSeries sc) L 1 (cameronMartinInclusion Γ h) n‖ ^ 2))
  (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
    physicalSobolevWeight L m n / evenSeries sc (physicalFrequency L n)))

include hsum in
theorem residual_mem_orth
    (O : TopologicalSpace.Opens ℝ) (D : Set ↥(O : Set ℝ))
    (ℓ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ) :
    residualElem Γ (collarFamily hL hsum O D) ℓ ∈ (collarSpan hL Γ hsum O D)ᗮ := by
  haveI := cmProj Γ (Set.range fun d => gaussianDualInFirstChaos Γ (collarFamily hL hsum O D d))
  haveI hVproj : (collarSpan hL Γ hsum O D).HasOrthogonalProjection :=
    cmProj Γ (Set.range fun d => gaussianDualInFirstChaos Γ (collarFamily hL hsum O D d))
  exact Submodule.sub_starProjection_mem_orthogonal (K := collarSpan hL Γ hsum O D) _

include hsum in
theorem residual_inner_apply
    (hcenter : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
    (O : TopologicalSpace.Opens ℝ) (D : Set ↥(O : Set ℝ))
    (ℓ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ)
    (w : CameronMartinSpace Γ) (hw : w ∈ (collarSpan hL Γ hsum O D)ᗮ) :
    inner ℝ (residualElem Γ (collarFamily hL hsum O D) ℓ) w =
      ℓ (cameronMartinInclusion Γ w) := by
  haveI := cmProj Γ (Set.range fun d => gaussianDualInFirstChaos Γ (collarFamily hL hsum O D d))
  haveI hVproj : (collarSpan hL Γ hsum O D).HasOrthogonalProjection :=
    cmProj Γ (Set.range fun d => gaussianDualInFirstChaos Γ (collarFamily hL hsum O D d))
  have h1 : inner ℝ (gaussianDualInFirstChaos Γ ℓ) w = ℓ (cameronMartinInclusion Γ w) := by
    have := cameronMartinInclusion_dual Γ (by exact hcenter) w (by exact ℓ)
    exact this.symm
  have h2 : inner ℝ ((collarSpan hL Γ hsum O D).starProjection
      (gaussianDualInFirstChaos Γ ℓ)) w = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _) hw
  have hexp : residualElem Γ (collarFamily hL hsum O D) ℓ =
      gaussianDualInFirstChaos Γ ℓ - (collarSpan hL Γ hsum O D).starProjection
        (gaussianDualInFirstChaos Γ ℓ) := rfl
  calc inner ℝ (residualElem Γ (collarFamily hL hsum O D) ℓ) w
      = inner ℝ (gaussianDualInFirstChaos Γ ℓ -
          (collarSpan hL Γ hsum O D).starProjection (gaussianDualInFirstChaos Γ ℓ)) w := by
          rw [hexp]
    _ = inner ℝ (gaussianDualInFirstChaos Γ ℓ) w - inner ℝ ((collarSpan hL Γ hsum O D).starProjection
          (gaussianDualInFirstChaos Γ ℓ)) w := inner_sub_left _ _ _
    _ = ℓ (cameronMartinInclusion Γ w) := by rw [h1, h2, sub_zero]

include hp hb hsc hΓ hCM hsum in
/-- Evaluation functionals see only the field on the padded neighbourhood. -/
theorem evRe_incl_zero {e : RationalCollaredInterval} {z : ℝ} (hz : z ∈ e.interior) (bz : Bool)
    (w : CameronMartinSpace Γ)
    (hw : ∀ y ∈ periodized L e.padded,
      (fld (lt_trans (by norm_num) hp) hb hsc hL Γ w).val.toFun y = 0) :
    evRe hL hsum bz z (cameronMartinInclusion Γ w) = 0 := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hzp : z ∈ periodized L e.padded :=
    subset_periodized L _ (Icc_subset_padded e (by
      simp only [RationalCollaredInterval.interior, Set.mem_Ioo] at hz
      exact ⟨hz.1.le, hz.2.le⟩))
  have hfz := hw z hzp
  have hev : (fld hp0 hb hsc hL Γ w).val.toFun z =
      Lift.pointEvalC (evenSeries sc) L 1 hL hsum z (cameronMartinInclusion Γ w) :=
    hilbertSmooth_eval hp0 hb hsc 1 hL hsum z _
  rw [hev] at hfz
  cases bz
  · simp [evRe, hfz]
  · simp [evRe, hfz]

include hp hb hsc hΓ hCM hsum in
/-- The field coordinate as an evaluation functional. -/
theorem evRe_incl_eq (bz : Bool) (z : ℝ) (w : CameronMartinSpace Γ) :
    evRe hL hsum bz z (cameronMartinInclusion Γ w) =
      if bz then ((fld (lt_trans (by norm_num) hp) hb hsc hL Γ w).val.toFun z).re
      else ((fld (lt_trans (by norm_num) hp) hb hsc hL Γ w).val.toFun z).im := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hev : (fld hp0 hb hsc hL Γ w).val.toFun z =
      Lift.pointEvalC (evenSeries sc) L 1 hL hsum z (cameronMartinInclusion Γ w) :=
    hilbertSmooth_eval hp0 hb hsc 1 hL hsum z _
  rw [hev]
  cases bz <;> simp [evRe]


include hp hb hsc hΓ hCM hsum in
/-- A local observable's residual representer vanishes away from the region. -/
theorem residual_vanish_of_local
    (hcenter : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
    (hd : CMData (evenSeries sc) L Γ)
    (r : CollaredRegion) (hcell : PatchInCell r.paddedPatch L)
    (D : Set ↥((r.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ)) (hDd : Dense D)
    (F : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ)
    (hF : sourceLocalObservable hp hb hsc hL Γ hΓ hCM r.interior F)
    (y : ℝ) (hy : ∀ c ∈ r.components, y ∉ periodized L (Set.Icc (c.left : ℝ) c.right)) :
    (fld (lt_trans (by norm_num) hp) hb hsc hL Γ
      (residualElem Γ (collarFamily hL hsum r.collarPatch D) F)).val.toFun y = 0 := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hmemH := fun (c : RationalCollaredInterval) (h : CameronMartinSpace Γ) =>
    mem_H_iff hp hb hsc hL Γ hΓ hCM hsum c h
  have hresV : ∀ ℓ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ,
      residualElem Γ (collarFamily hL hsum r.collarPatch D) ℓ ∈
        (collarSpan hL Γ hsum r.collarPatch D)ᗮ := fun ℓ =>
    residual_mem_orth hL Γ hsum r.collarPatch D ℓ
  have key : ∀ (ℓ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ) (w : CameronMartinSpace Γ),
      w ∈ (collarSpan hL Γ hsum r.collarPatch D)ᗮ →
      inner ℝ (residualElem Γ (collarFamily hL hsum r.collarPatch D) ℓ) w =
        ℓ (cameronMartinInclusion Γ w) := fun ℓ w hw =>
    residual_inner_apply hL Γ hsum hcenter r.collarPatch D ℓ w hw
  have hεA : ∀ (b : Bool), ∀ x ∈ r.interior,
      (fld hp0 hb hsc hL Γ
        (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum b y))).val.toFun x
        = 0 := by
    intro b x hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
    have hu : ∀ b' : Bool, residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum b' x) ∈
        intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior := fun b' =>
      residual_mem_H_of_local hp hb hsc hL Γ hΓ hCM hsum hcenter hd r hcell D hDd hc _
        (fun w hw => evRe_incl_zero hp hb hsc hL Γ hΓ hCM hsum hxc b' w hw)
    have hpart : ∀ b' : Bool, evRe hL hsum b' x (cameronMartinInclusion Γ
        (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum b y))) = 0 := by
      intro b'
      have e1 := key (evRe hL hsum b' x)
        (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum b y))
        (hresV _)
      have e2 := key (evRe hL hsum b y)
        (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum b' x))
        (hresV _)
      have e3 := real_inner_comm
        (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum b y))
        (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum b' x))
      have e4 := (hmemH c _).1 (hu b') y (hy c hc)
      have e5 := evRe_incl_eq hp hb hsc hL Γ hΓ hCM hsum b y
        (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum b' x))
      have e6 : evRe hL hsum b y (cameronMartinInclusion Γ
          (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum b' x))) = 0 := by
        rw [e5]; cases b <;> simp [e4]
      rw [← e1, e3, e2, e6]
    apply Complex.ext
    · have := hpart true
      rw [evRe_incl_eq hp hb hsc hL Γ hΓ hCM hsum] at this
      simpa using this
    · have := hpart false
      rw [evRe_incl_eq hp hb hsc hL Γ hΓ hCM hsum] at this
      simpa using this
  have hcmfld : ∀ (h : CameronMartinSpace Γ) (x : ℝ),
      cmPhysicalField hp hb hsc hL Γ hΓ hCM h x = (fld hp0 hb hsc hL Γ h).val.toFun x := by
    intro h x
    unfold cmPhysicalField fld hilbertSmooth smoothFromCoefficients convexFieldOfCoeffs
    rfl
  have hFeps : ∀ b : Bool, F (cameronMartinInclusion Γ
      (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum b y))) = 0 := by
    intro b
    refine hF _ (fun x hx => ?_)
    rw [hcmfld]
    exact hεA b x hx
  have hpart : ∀ b : Bool, evRe hL hsum b y (cameronMartinInclusion Γ
      (residualElem Γ (collarFamily hL hsum r.collarPatch D) F)) = 0 := by
    intro b
    have e1 := key (evRe hL hsum b y)
      (residualElem Γ (collarFamily hL hsum r.collarPatch D) F) (hresV _)
    have e2 := key F
      (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum b y)) (hresV _)
    have e3 := real_inner_comm
      (residualElem Γ (collarFamily hL hsum r.collarPatch D) F)
      (residualElem Γ (collarFamily hL hsum r.collarPatch D) (evRe hL hsum b y))
    rw [← e1, e3, e2, hFeps b]
  apply Complex.ext
  · have := hpart true
    rw [evRe_incl_eq hp hb hsc hL Γ hΓ hCM hsum] at this
    simpa using this
  · have := hpart false
    rw [evRe_incl_eq hp hb hsc hL Γ hΓ hCM hsum] at this
    simpa using this


include hp hb hsc hΓ hCM hsum in
/-- The intrinsic space of the whole region lies in the orthogonal complement of the collar
evaluation representers. -/
theorem H_interior_le_orth
    (hcenter : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
    (r : CollaredRegion) (hcell : PatchInCell r.paddedPatch L)
    (D : Set ↥((r.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ)) (hDd : Dense D) :
    intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM r.interior ≤
      (collarSpan hL Γ hsum r.collarPatch D)ᗮ := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  intro h hh
  rw [mem_collarSpan_orth_iff hp hb hsc hL Γ hsum hcenter r.collarPatch D hDd h]
  have hc := hsa_carrier_eq hp hb hsc hL Γ hΓ hCM hsum r.interior
  have hmem := Set.ext_iff.mp hc h
  have hsupp : Function.support (fld hp0 hb hsc hL Γ h).val.toFun ⊆
      {x : ℝ | ∃ k : ℤ, ∃ y : ℝ, y ∈ closure r.interior ∧ x = y + (k : ℝ) * L} := hmem.1 hh
  rw [Function.support_subset_iff'] at hsupp
  intro x hx
  apply hsupp
  rintro ⟨k, y, hy, hxy⟩
  rw [r.closure_interior_eq] at hy
  obtain ⟨c, hc', hyI⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨d, hd', hxd⟩ := Set.mem_iUnion₂.mp hx
  exact collar_not_mem_periodized_Icc hL r hcell hc' hd' hxd ⟨k, by rw [hxy]; simpa using hyI⟩

include hp hb hsc hΓ hCM hsum in
theorem residual_mem_H_interior
    (hcenter : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
    (hd : CMData (evenSeries sc) L Γ)
    (r : CollaredRegion) (hcell : PatchInCell r.paddedPatch L)
    (D : Set ↥((r.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ)) (hDd : Dense D)
    (F : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ)
    (hF : sourceLocalObservable hp hb hsc hL Γ hΓ hCM r.interior F) :
    residualElem Γ (collarFamily hL hsum r.collarPatch D) F ∈
      intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM r.interior := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hc := hsa_carrier_eq hp hb hsc hL Γ hΓ hCM hsum r.interior
  have hmem := Set.ext_iff.mp hc (residualElem Γ (collarFamily hL hsum r.collarPatch D) F)
  refine hmem.2 ?_
  rw [Set.mem_setOf_eq, Function.support_subset_iff']
  intro y hy
  refine residual_vanish_of_local hp hb hsc hL Γ hΓ hCM hsum hcenter hd r hcell D hDd F hF y ?_
  intro c hc' hyc
  obtain ⟨k, hk⟩ := hyc
  apply hy
  refine ⟨k, y - (k : ℝ) * L, ?_, by ring⟩
  rw [r.closure_interior_eq]
  exact Set.mem_iUnion₂.mpr ⟨c, hc', hk⟩

include hp hb hsc hΓ hCM hsum in
/-- The intrinsic covariance of local observables is the inner product of their residual
representers. -/
theorem residual_cov_eq_intrinsic
    (hcenter : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
    (hd : CMData (evenSeries sc) L Γ)
    (r : CollaredRegion) (hcell : PatchInCell r.paddedPatch L)
    (D : Set ↥((r.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ)) (hDd : Dense D)
    (F G : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ)
    (hF : sourceLocalObservable hp hb hsc hL Γ hΓ hCM r.interior F)
    (hG' : sourceLocalObservable hp hb hsc hL Γ hΓ hCM r.interior G) :
    inner ℝ (residualElem Γ (collarFamily hL hsum r.collarPatch D) F)
        (residualElem Γ (collarFamily hL hsum r.collarPatch D) G) =
      intrinsicCenteredConditionalCovariance hp hb hsc hL Γ hΓ hCM r.interior F G := by
  letI : CompleteSpace (CameronMartinSpace Γ) := cmComplete Γ
  haveI := cmProj Γ (Set.range fun d => gaussianDualInFirstChaos Γ (collarFamily hL hsum r.collarPatch D d))
  haveI hVproj : (collarSpan hL Γ hsum r.collarPatch D).HasOrthogonalProjection :=
    cmProj Γ (Set.range fun d => gaussianDualInFirstChaos Γ (collarFamily hL hsum r.collarPatch D d))
  let HA := intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM r.interior
  haveI hAproj : HA.HasOrthogonalProjection :=
    cmProj Γ (sourceSupportedVectors hp hb hsc hL Γ hΓ hCM r.interior)
  have hproj : ∀ E : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ,
      sourceLocalObservable hp hb hsc hL Γ hΓ hCM r.interior E →
      HA.starProjection (gaussianDualInFirstChaos Γ E) =
        residualElem Γ (collarFamily hL hsum r.collarPatch D) E := by
    intro E hE
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (residual_mem_H_interior hp hb hsc hL Γ hΓ hCM hsum hcenter hd r hcell D hDd E hE) ?_
    intro w hw
    have hwV := H_interior_le_orth hp hb hsc hL Γ hΓ hCM hsum hcenter r hcell D hDd hw
    have hexp : gaussianDualInFirstChaos Γ E -
        residualElem Γ (collarFamily hL hsum r.collarPatch D) E =
        (collarSpan hL Γ hsum r.collarPatch D).starProjection (gaussianDualInFirstChaos Γ E) := by
      have : residualElem Γ (collarFamily hL hsum r.collarPatch D) E =
          gaussianDualInFirstChaos Γ E - (collarSpan hL Γ hsum r.collarPatch D).starProjection
            (gaussianDualInFirstChaos Γ E) := rfl
      rw [this]; abel
    rw [hexp]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _) hwV
  have hcoe : ∀ E : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ,
      sourceLocalObservable hp hb hsc hL Γ hΓ hCM r.interior E →
      ((HA.orthogonalProjectionOnto (gaussianDualInFirstChaos Γ E) : HA) : CameronMartinSpace Γ) =
        residualElem Γ (collarFamily hL hsum r.collarPatch D) E := fun E hE => hproj E hE
  calc inner ℝ (residualElem Γ (collarFamily hL hsum r.collarPatch D) F)
        (residualElem Γ (collarFamily hL hsum r.collarPatch D) G)
      = inner ℝ ((HA.orthogonalProjectionOnto (gaussianDualInFirstChaos Γ F) : HA) : CameronMartinSpace Γ)
          ((HA.orthogonalProjectionOnto (gaussianDualInFirstChaos Γ G) : HA) : CameronMartinSpace Γ) := by
        rw [hcoe F hF, hcoe G hG']
    _ = inner ℝ (HA.orthogonalProjectionOnto (gaussianDualInFirstChaos Γ F))
          (HA.orthogonalProjectionOnto (gaussianDualInFirstChaos Γ G)) := Submodule.coe_inner _ _ _
    _ = intrinsicCenteredConditionalCovariance hp hb hsc hL Γ hΓ hCM r.interior F G := by
        unfold intrinsicCenteredConditionalCovariance
        rfl

end Covariance

section Fragment

open NlsGge.Thermodynamic.HSACarrierProbe NlsGge.Specification

/-- The M / independence / covariance fragment of `common_gaussian_collar_kernels` (everything
that does not involve the kernel `q`, the cross-circle comparison or the translated-target
modulus), for one region and one circle containing its padded patch. -/
theorem collar_gaussian_fragment
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (r : CollaredRegion) (L : ℝ) (hL : 0 < L) (hcell : PatchInCell r.paddedPatch L) :
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) :=
      ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    ∃ M : SmoothPeriodic L → SmoothPeriodic L,
      Measurable[
        MeasurableSpace.comap
          (fun u : SmoothPeriodic L =>
            SmoothField.restrict (show r.collarPatch ≤ ⊤ from le_top) u.val)
          (borel (SmoothField r.collarPatch)),
        borel (SmoothPeriodic L)] M ∧
      (∀ x : ℝ,
        Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ ∧
        (fun u : SmoothPeriodic L => (M u).val.toFun x) =ᵐ[γ]
          γ[fun u : SmoothPeriodic L => u.val.toFun x |
            MeasurableSpace.comap
              (fun u : SmoothPeriodic L =>
                SmoothField.restrict (show r.collarPatch ≤ ⊤ from le_top) u.val)
              (borel (SmoothField r.collarPatch))]) ∧
      iIndepFun
        (fun (c : {c : RationalCollaredInterval // c ∈ r.components}) (u : SmoothPeriodic L) =>
          SmoothField.restrict
            (show (⟨c.val.interior, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ ⊤ from le_top)
            (SmoothField.ofContDiff
              (fun x => u.val.toFun x - (M u).val.toFun x)
              ((smoothPeriodic_contDiff L u).sub (smoothPeriodic_contDiff L (M u)))))
        γ ∧
      ∃ Γ : Measure (GaussianHilbert (evenSeries sc) L 1),
        ∃ K : SmoothPeriodic L → GaussianHilbert (evenSeries sc) L 1,
          IsProbabilityMeasure Γ ∧ Measurable K ∧
          Measure.map K γ = Γ ∧
          (∀ᵐ u ∂γ,
            cmPhysicalCoefficients (evenSeries sc) L 1 (K u) =
              smoothFourierCoefficients L u) ∧
          ∃ hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L 1) =
              fourierCoordinateLaw (evenSeries sc) L,
            ∃ hG : IsGaussian Γ,
              (letI : IsGaussian Γ := hG
               ∃ hCM : @sourcePhysicalCMHasSummableEnergy
                    (evenSeries sc)
                    (show Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) from
                      ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩)
                    L Γ hG,
                (∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ,
                  ∫ x, Λ x ∂Γ = 0) ∧
                @sourceIntrinsicCovarianceIdentity p b hp hb sc hsc
                  (show Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) from
                    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩)
                  L hL Γ hG hΓ hCM r.interior γ M K) := by
  intro γ
  obtain ⟨hS, Γ, K, hprob, hKmeas, hmapK, hKcoef, hΓ, hG, hCM, h0, hd, hsum, D, hDc, hDd, M,
    hMmeas, hMcond, hMind, hGP, hcov, hmean, hres⟩ :=
    residual_package p b hp hb sc hsc L hL r.collarPatch
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := hS
  letI : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
    (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ := hG
  haveI : IsProbabilityMeasure γ := (physicalGaussianLaw_characterization p b hp hb sc hsc L hL).1
  refine ⟨M, hMmeas, hMcond, ?_, Γ, K, hprob, hKmeas, hmapK, hKcoef, hΓ, hG, hCM, h0, ?_⟩
  · exact component_residuals_iIndepFun hp hb hsc hL Γ hΓ hCM hsum h0 hd r hcell D hDd γ M
      hGP hcov hmean
  · intro F G hF hG'
    obtain ⟨hFi, hF0, hFG⟩ := hres F G
    obtain ⟨hGi, hG0, -⟩ := hres G F
    refine ⟨hFi, hGi, ?_⟩
    have hcovFG := residual_cov_eq_intrinsic hp hb hsc hL Γ hΓ hCM hsum h0 hd r hcell D hDd F G hF hG'
    have e1 : (∫ v, F (K (residualPeriodicField L M v)) ∂γ) = 0 := hF0
    have e2 : (∫ v, G (K (residualPeriodicField L M v)) ∂γ) = 0 := hG0
    simp only [e1, e2, sub_zero]
    exact hFG.trans hcovFG

end Fragment

end NlsGge.Specification.SP03

