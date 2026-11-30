import NlsGge.InfiniteVolume.Specification.GaussianClass
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.Probability.CameronMartin
import NlsGge.Probability.FourierCameronMartin
import NlsGge.Signed.PeriodicGaussian
import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationMean
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationResidualPhysical
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Specification.ExteriorEvaluationSigma

/-! DEF-HSA-CARRIER equalities, PROOFS (proposed production module `NlsGge.Specification.HSACarrierEqualities`).
The definitions `cmPhysicalField`, `sourceSupportedVectors`, `intrinsicSupportedHilbert`,
`intrinsicCenteredConditionalCovariance` and the theorem statements `closed_span_eq_source_supported_cm` and
`projected_form_eq_actual_exterior_conditional_covariance` are byte-identical to the Terra-r67-approved

Inputs: the proved physical Gaussian realization (`physicalGaussianLaw_cameronMartin`), the Gaussian conditioning
and residual development (`GaussianLocalizationMean/ResidualMain/ResidualPhysical`), and `evalSigma_eq_smoothRestriction_of_dense`.
No sorry, no new hypothesis, no certified-input assumption beyond those imported theorems. -/
/-!
CP7 definition probe for source H_{S,A} and the centered covariance it

-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open NlsGge.Probability NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic
open scoped ENNReal
noncomputable section

namespace NlsGge.Thermodynamic.HSACarrierProbe

/-- The physical circle support of a patch, viewed on its periodic lift. -/
def periodicizedClosure (L : ℝ) (A : Set ℝ) : Set ℝ :=
  {x | ∃ k : ℤ, ∃ y : ℝ, y ∈ closure A ∧ x = y + (k : ℝ) * L}

/-- Source reconstruction of an actual physical Cameron--Martin vector.
`hCM` is the finite precision-energy conclusion of the admitted Fourier CM
characterization, used to construct the genuine finite-norm Fourier carrier. -/
def cmPhysicalField {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    [hS : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ)]
    {L : ℝ} (hL : 0 < L)
    (Γ : Measure (GaussianHilbert (evenSeries sc) L 1))
    [hG : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
      (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ]
    (_hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L 1) = fourierCoordinateLaw (evenSeries sc) L)
    (hCM : ∀ h : CameronMartinSpace Γ,
      Summable (fun n : ℤ => evenSeries sc (physicalFrequency L n) *
        ‖cmPhysicalCoefficients (evenSeries sc) L 1
          (cameronMartinInclusion Γ h) n‖ ^ 2))
    (h : CameronMartinSpace Γ) : ℝ → ℂ := by
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let z : ℤ → ℂ := cmPhysicalCoefficients (evenSeries sc) L 1
    (cameronMartinInclusion Γ h)
  have hsum : Summable (fun n : ℤ =>
      (convexSobolevWeight hp₀ hsc 0).toFun (freq L n) * ‖z n‖ ^ 2) := by
    simpa [convexSobolevWeight, sobolevWeight, freq, physicalFrequency] using hCM h
  have hmem : z ∈ NlsGge.Pilot.weightedSubmodule
      (fun n : ℤ => (convexSobolevWeight hp₀ hsc 0).toFun (freq L n)) :=
    (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _
      (fun n => (convexSobolevWeight hp₀ hsc 0).nonneg _) _).2 hsum
  let c : WeightedCircle (convexSobolevWeight hp₀ hsc 0) L := ⟨z, hmem⟩
  exact convexFieldOfCoeffs hp₀ hb hsc 0 hL c

/-- Actual CM vectors whose physical field vanishes on the circle outside A. -/
def sourceSupportedVectors {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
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
    (A : Set ℝ) : Set (CameronMartinSpace Γ) :=
  {h | Function.support (cmPhysicalField hp hb hsc hL Γ hΓ hCM h) ⊆ periodicizedClosure L A}

/-- Intrinsic supported Hilbert space H_{S,A}: the closed CM subspace generated
by all actual CM vectors supported in the periodic copy of closure A. It
inherits the source real CM norm, including its factor two. -/
def intrinsicSupportedHilbert {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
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
    (A : Set ℝ) : Submodule ℝ (CameronMartinSpace Γ) :=
  (Submodule.span ℝ (sourceSupportedVectors hp hb hsc hL Γ hΓ hCM A)).topologicalClosure

/-- Centered conditional covariance determined by H_{S,A}: project each
physical covariance representer onto the intrinsic supported CM space and
take the induced CM inner product on real linear observables. -/
def intrinsicCenteredConditionalCovariance {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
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
    (A : Set ℝ)
    (F G : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ) : ℝ := by
  letI : CompleteSpace (CameronMartinSpace Γ) :=
    (Submodule.isClosed_topologicalClosure
      (Submodule.span ℝ (Set.range (gaussianDualToL2 Γ)))).completeSpace_coe
  let H := intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM A
  letI : CompleteSpace H :=
    (Submodule.isClosed_topologicalClosure
      (Submodule.span ℝ (sourceSupportedVectors hp hb hsc hL Γ hΓ hCM A))).completeSpace_coe
  exact inner ℝ
    (H.orthogonalProjectionOnto (gaussianDualInFirstChaos Γ F))
    (H.orthogonalProjectionOnto (gaussianDualInFirstChaos Γ G))

end NlsGge.Thermodynamic.HSACarrierProbe

namespace NlsGge.Thermodynamic.HSACarrierProbe

open NlsGge.Specification
open NlsGge.Thermodynamic.GaussianLocalization

/-- Core of (a): the closed span of the supported vectors, for the concrete Gaussian data, as a set. -/
theorem hsa_carrier_eq
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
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
    (A : Set ℝ) :
    (intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM A).carrier =
      {h : CameronMartinSpace Γ |
        Function.support
          (hilbertSmooth (lt_trans (by norm_num) hp) hb hsc 1 hL
            (cameronMartinInclusion Γ h)).val.toFun ⊆
          {x : ℝ | ∃ k : ℤ, ∃ y : ℝ, y ∈ closure A ∧ x = y + (k : ℝ) * L}} := by
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let P : Set ℝ := {x : ℝ | ∃ k : ℤ, ∃ y : ℝ, y ∈ closure A ∧ x = y + (k : ℝ) * L}
  let f : ℝ → (CameronMartinSpace Γ →L[ℝ] ℂ) := fun x =>
    (Lift.pointEvalC (evenSeries sc) L 1 hL hsum x).comp (cameronMartinInclusion Γ)
  have hfield : ∀ (h : CameronMartinSpace Γ) (x : ℝ),
      (hilbertSmooth hp₀ hb hsc 1 hL (cameronMartinInclusion Γ h)).val.toFun x = f x h :=
    fun h x => hilbertSmooth_eval hp₀ hb hsc 1 hL hsum x _
  let Vsub : Submodule ℝ (CameronMartinSpace Γ) :=
    ⨅ x : {x : ℝ // x ∉ P}, LinearMap.ker (f x.1 : CameronMartinSpace Γ →ₗ[ℝ] ℂ)
  have hV : (Vsub : Set (CameronMartinSpace Γ)) =
      {h : CameronMartinSpace Γ |
        Function.support (hilbertSmooth hp₀ hb hsc 1 hL (cameronMartinInclusion Γ h)).val.toFun ⊆ P} := by
    ext h
    simp only [Vsub, Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, LinearMap.mem_ker,
      Set.mem_setOf_eq, Function.support_subset_iff', Subtype.forall]
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    rw [hfield]; rfl
  have hclosed : IsClosed (Vsub : Set (CameronMartinSpace Γ)) := by
    simp only [Vsub, Submodule.coe_iInf]
    refine isClosed_iInter fun x => ?_
    exact (isClosed_singleton.preimage (f x.1).continuous)
  have hcm : ∀ h : CameronMartinSpace Γ,
      cmPhysicalField hp hb hsc hL Γ hΓ hCM h =
        (hilbertSmooth hp₀ hb hsc 1 hL (cameronMartinInclusion Γ h)).val.toFun := fun h => by
        unfold cmPhysicalField hilbertSmooth smoothFromCoefficients convexFieldOfCoeffs
        rfl
  have hsrc : sourceSupportedVectors hp hb hsc hL Γ hΓ hCM A = (Vsub : Set (CameronMartinSpace Γ)) := by
    rw [hV]
    ext h
    simp only [sourceSupportedVectors, Set.mem_setOf_eq, hcm]
    rfl
  have hspan : Submodule.span ℝ (sourceSupportedVectors hp hb hsc hL Γ hΓ hCM A) = Vsub := by
    rw [hsrc]; exact Submodule.span_eq Vsub
  change ((Submodule.span ℝ (sourceSupportedVectors hp hb hsc hL Γ hΓ hCM A)).topologicalClosure :
    Set (CameronMartinSpace Γ)) = _
  rw [hspan, hclosed.submodule_topologicalClosure_eq]
  exact hV

/-- The actual source-supported CM carrier, stated through the admitted
same-period smooth synthesis of the CM inclusion, independently of
cmPhysicalField and sourceSupportedVectors. -/
theorem closed_span_eq_source_supported_cm
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    {L : ℝ} (hL : 0 < L)
    (r : CollaredRegion)
    (hcell : PatchInCell r.paddedPatch L) :
    ∃ hS : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ),
      letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := hS
      ∃ Γ : Measure (GaussianHilbert (evenSeries sc) L 1),
      ∃ K : SmoothPeriodic L → GaussianHilbert (evenSeries sc) L 1,
        IsProbabilityMeasure Γ ∧
        Measurable K ∧
        (physicalGaussianLaw p b hp hb sc hsc L hL).map K = Γ ∧
        (∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
          cmPhysicalCoefficients (evenSeries sc) L 1 (K u) =
            smoothFourierCoefficients L u) ∧
        ∃ hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L 1) =
          fourierCoordinateLaw (evenSeries sc) L,
        ∃ hG : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
          (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ,
        letI : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
          (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ := hG
        ∃ hCM : ∀ h : CameronMartinSpace Γ,
          Summable (fun n : ℤ => evenSeries sc (physicalFrequency L n) *
            ‖cmPhysicalCoefficients (evenSeries sc) L 1
              (cameronMartinInclusion Γ h) n‖ ^ 2),
          (intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM r.interior).carrier =
            {h : CameronMartinSpace Γ |
              Function.support
                (hilbertSmooth
                  (lt_trans (by norm_num) hp) hb hsc 1 hL
                  (cameronMartinInclusion Γ h)).val.toFun ⊆
                {x : ℝ | ∃ k : ℤ, ∃ y : ℝ,
                  y ∈ closure r.interior ∧ x = y + (k : ℝ) * L}}  := by
  obtain ⟨hS, Γ, K, hprob, hK, hmap, hsample, hΓ, hG, h0, h1, h2, h3⟩ :=
    physicalGaussianLaw_cameronMartin p b hp hb sc hsc L hL 1 (by norm_num)
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := hS
  letI : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
    (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ := hG
  have hCM : ∀ h : CameronMartinSpace Γ,
      Summable (fun n : ℤ => evenSeries sc (physicalFrequency L n) *
        ‖cmPhysicalCoefficients (evenSeries sc) L 1 (cameronMartinInclusion Γ h) n‖ ^ 2) :=
    fun h => (h2 h).1
  refine ⟨hS, Γ, K, hprob, hK, hmap, hsample, hΓ, hG, hCM, ?_⟩
  obtain ⟨-, hsum, -⟩ := gaussian_support p b hp hb sc hsc L hL 1 (by norm_num)
  exact hsa_carrier_eq hp hb hsc hL Γ hΓ hCM hsum r.interior

end NlsGge.Thermodynamic.HSACarrierProbe

namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.Specification

def extOpen (r : CollaredRegion) (L : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo (-(L / 2)) (L / 2) ∩ (closure r.interior)ᶜ,
    isOpen_Ioo.inter isClosed_closure.isOpen_compl⟩

theorem extOpen_subset (r : CollaredRegion) (L : ℝ) :
    ((extOpen r L : TopologicalSpace.Opens ℝ) : Set ℝ) ⊆
      {x : ℝ | x ∈ Set.Icc (-(L / 2)) (L / 2) ∧ x ∉ r.interior} := by
  intro x hx
  exact ⟨Set.Ioo_subset_Icc_self hx.1, fun h => hx.2 (subset_closure h)⟩

theorem closure_interior_subset_cell (r : CollaredRegion) (L : ℝ) (hcell : PatchInCell r.paddedPatch L) :
    closure r.interior ⊆ Set.Ioo (-(L / 2)) (L / 2) :=
  fun x hx => hcell (subset_closure (r.closure_interior_subset_padded hx))

theorem exterior_subset_closure_extOpen (r : CollaredRegion) (L : ℝ) (hL : 0 < L)
    (hcell : PatchInCell r.paddedPatch L) :
    {x : ℝ | x ∈ Set.Icc (-(L / 2)) (L / 2) ∧ x ∉ r.interior} ⊆ closure (extOpen r L : Set ℝ) := by
  intro x ⟨hxI, hxA⟩
  by_cases hcl : x ∈ closure r.interior
  · -- boundary point of a component
    have hxc := closure_interior_subset_cell r L hcell hcl
    rw [r.closure_interior_eq] at hcl
    obtain ⟨c, hc, hxc'⟩ := Set.mem_iUnion₂.mp hcl
    have hnot : ¬ ((c.left : ℝ) < x ∧ x < c.right) := fun h =>
      hxA (Set.mem_iUnion₂.mpr ⟨c, hc, h⟩)
    have hends : x = c.left ∨ x = c.right := by
      by_contra hne
      push_neg at hne
      exact hnot ⟨lt_of_le_of_ne hxc'.1 (Ne.symm hne.1), lt_of_le_of_ne hxc'.2 hne.2⟩
    have hwl : (0 : ℝ) < c.leftWidth := by exact_mod_cast c.leftWidth_pos
    have hwr : (0 : ℝ) < c.rightWidth := by exact_mod_cast c.rightWidth_pos
    have hout : ∀ y : ℝ, y ∈ Set.Ioo (-(L / 2)) (L / 2) →
        (y ∈ c.padded) → ¬ (c.left ≤ y ∧ y ≤ c.right) → y ∈ (extOpen r L : Set ℝ) := by
      intro y hy hyp hyc
      refine ⟨hy, fun hycl => ?_⟩
      rw [r.closure_interior_eq] at hycl
      obtain ⟨d, hd, hyd⟩ := Set.mem_iUnion₂.mp hycl
      by_cases hdc : d = c
      · subst hdc; exact hyc hyd
      · have hpd : y ∈ d.padded := by
          have hl : (0 : ℝ) < d.leftWidth := by exact_mod_cast d.leftWidth_pos
          have hr : (0 : ℝ) < d.rightWidth := by exact_mod_cast d.rightWidth_pos
          simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add]
          constructor <;> linarith [hyd.1, hyd.2]
        exact Set.disjoint_left.mp (r.disjoint_padded c hc d hd (Ne.symm hdc)) hyp hpd
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases hends with rfl | rfl
    · -- left end
      set t : ℝ := min (ε / 2) (min ((c.leftWidth : ℝ) / 2) ((c.left + L / 2) / 2)) with ht
      have htpos : 0 < t := lt_min (by linarith) (lt_min (by linarith) (by linarith [hxc.1]))
      have ht1 : t ≤ ε / 2 := min_le_left _ _
      have ht2 : t ≤ (c.leftWidth : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have ht3 : t ≤ ((c.left : ℝ) + L / 2) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨(c.left : ℝ) - t, hout _ ⟨by linarith [hxc.1], by linarith [hxc.2]⟩ ?_ ?_, ?_⟩
      · simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add]
        have hr : (0 : ℝ) < c.rightWidth := by exact_mod_cast c.rightWidth_pos
        have hlr : (c.left : ℝ) < c.right := by exact_mod_cast c.left_lt_right
        constructor <;> linarith
      · intro h; linarith [h.1]
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · -- right end
      set t : ℝ := min (ε / 2) (min ((c.rightWidth : ℝ) / 2) ((L / 2 - c.right) / 2)) with ht
      have htpos : 0 < t := lt_min (by linarith) (lt_min (by linarith) (by linarith [hxc.2]))
      have ht1 : t ≤ ε / 2 := min_le_left _ _
      have ht2 : t ≤ (c.rightWidth : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have ht3 : t ≤ (L / 2 - (c.right : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨(c.right : ℝ) + t, hout _ ⟨by linarith [hxc.1], by linarith [hxc.2]⟩ ?_ ?_, ?_⟩
      · simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add]
        have hl : (0 : ℝ) < c.leftWidth := by exact_mod_cast c.leftWidth_pos
        have hlr : (c.left : ℝ) < c.right := by exact_mod_cast c.left_lt_right
        constructor <;> linarith
      · intro h; linarith [h.2]
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · -- x outside closure A: cell edge or interior point
    have hxo : x ∈ (closure r.interior)ᶜ := hcl
    have hxIoo : x ∈ closure (Set.Ioo (-(L / 2)) (L / 2)) := by
      rw [closure_Ioo (by intro heq; linarith)]
      exact hxI
    have := (isClosed_closure.isOpen_compl).inter_closure (s := (closure r.interior)ᶜ) (t := Set.Ioo (-(L / 2)) (L / 2))
    have hx2 : x ∈ (closure r.interior)ᶜ ∩ closure (Set.Ioo (-(L / 2)) (L / 2)) := ⟨hxo, hxIoo⟩
    have := this hx2
    rw [Set.inter_comm] at this
    exact this

end NlsGge.Thermodynamic.GaussianLocalization

namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.Specification NlsGge.Signed.Periodic

theorem extOpen_not_mem_periodic (r : CollaredRegion) (L : ℝ) (hL : 0 < L)
    (hcell : PatchInCell r.paddedPatch L) (x : ℝ) (hx : x ∈ (extOpen r L : Set ℝ)) :
    x ∉ {x : ℝ | ∃ k : ℤ, ∃ y : ℝ, y ∈ closure r.interior ∧ x = y + (k : ℝ) * L} := by
  rintro ⟨k, y, hy, hxy⟩
  have hyc := closure_interior_subset_cell r L hcell hy
  have hxc := hx.1
  have hk0 : k = 0 := by
    by_contra hk
    have : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast this
    have hlt : |(k : ℝ) * L| < L := by
      have : |x - y| < L := by rw [abs_lt]; constructor <;> linarith [hxc.1, hxc.2, hyc.1, hyc.2]
      rw [show (k : ℝ) * L = x - y by linarith]; exact this
    rw [abs_mul, abs_of_pos hL] at hlt
    nlinarith
  subst hk0
  exact hx.2 (by simpa [hxy] using hy)

/-- A continuous `L`-periodic function vanishing on the exterior open set vanishes outside the periodic copy of
`closure A`, and conversely. -/
theorem vanish_extOpen_iff (r : CollaredRegion) (L : ℝ) (hL : 0 < L)
    (hcell : PatchInCell r.paddedPatch L) (f : ℝ → ℂ) (hf : Continuous f)
    (hper : Function.Periodic f L) :
    (∀ x ∈ (extOpen r L : Set ℝ), f x = 0) ↔
      ∀ x : ℝ, x ∉ {x : ℝ | ∃ k : ℤ, ∃ y : ℝ, y ∈ closure r.interior ∧ x = y + (k : ℝ) * L} → f x = 0 := by
  constructor
  · intro h x hx
    let k : ℤ := ⌊(x + L / 2) / L⌋
    have hk1 : (k : ℝ) ≤ (x + L / 2) / L := Int.floor_le _
    have hk2 : (x + L / 2) / L < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hx1 : (k : ℝ) * L ≤ x + L / 2 := by
      have := mul_le_mul_of_nonneg_right hk1 hL.le
      rwa [div_mul_cancel₀ _ hL.ne'] at this
    have hx2 : x + L / 2 < ((k : ℝ) + 1) * L := by
      have := mul_lt_mul_of_pos_right hk2 hL
      rwa [div_mul_cancel₀ _ hL.ne'] at this
    set x' : ℝ := x - (k : ℝ) * L with hx'
    have hfx : f x' = f x := hper.sub_int_mul_eq k
    have hx'I : x' ∈ Set.Icc (-(L / 2)) (L / 2) := ⟨by linarith, by linarith⟩
    have hx'A : x' ∉ r.interior := by
      intro hA
      apply hx
      exact ⟨k, x', subset_closure hA, by rw [hx']; ring⟩
    have hx'cl : x' ∈ closure (extOpen r L : Set ℝ) := by
      refine exterior_subset_closure_extOpen r L hL hcell ⟨hx'I, hx'A⟩
    have hzero : IsClosed {y : ℝ | f y = 0} := isClosed_eq hf continuous_const
    have hsub : (extOpen r L : Set ℝ) ⊆ {y : ℝ | f y = 0} := fun y hy => h y hy
    rw [← hfx]
    exact (closure_minimal hsub hzero) hx'cl
  · intro h x hx
    exact h x (extOpen_not_mem_periodic r L hL hcell x hx)

theorem circleEvalSigma_eq_smoothRestriction (r : CollaredRegion) (L : ℝ) (hL : 0 < L)
    (hcell : PatchInCell r.paddedPatch L) :
    (⨆ x : {x : ℝ // x ∈ Set.Icc (-(L / 2)) (L / 2) ∧ x ∉ r.interior},
      MeasurableSpace.comap (fun u : SmoothPeriodic L => u.val.toFun x) (borel ℂ)) =
      smoothRestrictionSigma L (extOpen r L) :=
  evalSigma_eq_smoothRestriction_of_dense L
    {x : ℝ | x ∈ Set.Icc (-(L / 2)) (L / 2) ∧ x ∉ r.interior} (extOpen r L)
    (extOpen_subset r L) (exterior_subset_closure_extOpen r L hL hcell)

end NlsGge.Thermodynamic.GaussianLocalization

namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.Signed.Periodic NlsGge.Probability NlsGge.Signed

/-- The coefficient element of a sequence when it lies in the weighted Hilbert space, and `0` otherwise. -/
def coeffLift (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) (z : ℤ → ℂ) : GaussianHilbert S L s :=
  open Classical in
  if h : z ∈ Set.range (cmPhysicalCoefficients S L s) then h.choose else 0

theorem cmPhysicalCoefficients_coeffLift_of_mem (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    {z : ℤ → ℂ} (h : z ∈ Set.range (cmPhysicalCoefficients S L s)) :
    cmPhysicalCoefficients S L s (coeffLift S L s z) = z := by
  classical
  unfold coeffLift
  rw [dif_pos h]
  exact h.choose_spec

theorem cmPhysicalCoefficients_coeffLift_of_not_mem (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    {z : ℤ → ℂ} (h : z ∉ Set.range (cmPhysicalCoefficients S L s)) :
    cmPhysicalCoefficients S L s (coeffLift S L s z) = 0 := by
  classical
  unfold coeffLift
  rw [dif_neg h]
  rfl

theorem measurable_coeffLift_comp (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (c : Ω → ℤ → ℂ) (hc : Measurable c) :
    Measurable (fun ω => coeffLift S L s (c ω)) := by
  classical
  have hemb := measurableEmbedding_cmPhysicalCoefficients S L s
  rw [← hemb.measurable_comp_iff]
  have hset : MeasurableSet (Set.range (cmPhysicalCoefficients S L s)) := hemb.measurableSet_range
  have heq : (cmPhysicalCoefficients S L s ∘ fun ω => coeffLift S L s (c ω)) =
      fun ω => if c ω ∈ Set.range (cmPhysicalCoefficients S L s) then c ω else 0 := by
    funext ω
    by_cases h : c ω ∈ Set.range (cmPhysicalCoefficients S L s)
    · simp only [Function.comp, if_pos h]
      exact cmPhysicalCoefficients_coeffLift_of_mem S L s h
    · simp only [Function.comp, if_neg h]
      exact cmPhysicalCoefficients_coeffLift_of_not_mem S L s h
  rw [heq]
  exact Measurable.ite (hc hset) hc measurable_const

theorem smoothFourierCoefficients_sub (L : ℝ) (u v w : SmoothPeriodic L)
    (hw : ∀ x, w.val.toFun x = u.val.toFun x - v.val.toFun x) :
    smoothFourierCoefficients L w = smoothFourierCoefficients L u - smoothFourierCoefficients L v := by
  funext n
  unfold smoothFourierCoefficients
  have hcu := (smoothPeriodic_contDiff L u).continuous
  have hcv := (smoothPeriodic_contDiff L v).continuous
  have hint : ∀ f : ℝ → ℂ, Continuous f → IntervalIntegrable (fun x : ℝ =>
      f x * Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)) MeasureTheory.volume 0 L :=
    fun f hf => (hf.mul (by fun_prop)).intervalIntegrable _ _
  have e : (fun x : ℝ => w.val.toFun x * Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)) =
      fun x => u.val.toFun x * Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I) -
        v.val.toFun x * Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I) := by
    funext x; rw [hw x]; ring
  rw [e, intervalIntegral.integral_sub (hint _ hcu) (hint _ hcv)]
  simp only [Pi.sub_apply]
  ring

end NlsGge.Thermodynamic.GaussianLocalization

namespace NlsGge.Thermodynamic.HSACarrierProbe

open NlsGge.Specification
open NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.Probability.Residual

theorem score_prod_integral_eq_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (Γ : Measure E) [IsGaussian Γ] (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂Γ) = 0)
    (a b : CameronMartinSpace Γ) :
    ∫ x, cameronMartinScore Γ a x * cameronMartinScore Γ b x ∂Γ = inner ℝ a b := by
  have h3 := cameronMartinScore_covariance_eq_inner Γ hcenter a b
  rw [covariance_eq_sub (cameronMartinScore_memLp Γ a) (cameronMartinScore_memLp Γ b),
    cameronMartinScore_integral_eq_zero Γ hcenter a, cameronMartinScore_integral_eq_zero Γ hcenter b,
    zero_mul, sub_zero] at h3
  exact h3

theorem orthProj_eq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H K : Submodule ℝ E) [H.HasOrthogonalProjection] [K.HasOrthogonalProjection] (h : H = Kᗮ)
    (x : E) : (H.orthogonalProjectionOnto x : E) = x - K.starProjection x := by
  subst h
  exact Submodule.starProjection_orthogonal_val x

theorem intrinsic_cov_eq_inner_residual
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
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
    (A : Set ℝ) {ι : Type*} (ℓd : ι → GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ)
    (hHeq : intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM A =
      (Submodule.span ℝ (Set.range fun q => gaussianDualInFirstChaos Γ (ℓd q))).topologicalClosureᗮ)
    (F G : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ) :
    intrinsicCenteredConditionalCovariance hp hb hsc hL Γ hΓ hCM A F G =
      inner ℝ (residualElem Γ ℓd F) (residualElem Γ ℓd G) := by
  letI : CompleteSpace (CameronMartinSpace Γ) :=
    (Submodule.isClosed_topologicalClosure
      (Submodule.span ℝ (Set.range (gaussianDualToL2 Γ)))).completeSpace_coe
  haveI := cmProj Γ (Set.range fun q => gaussianDualInFirstChaos Γ (ℓd q))
  letI : CompleteSpace (intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM A) :=
    (Submodule.isClosed_topologicalClosure
      (Submodule.span ℝ (sourceSupportedVectors hp hb hsc hL Γ hΓ hCM A))).completeSpace_coe
  haveI : (intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM A).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  unfold intrinsicCenteredConditionalCovariance residualElem
  have h1 := orthProj_eq_sub (intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM A)
    (Submodule.span ℝ (Set.range fun q => gaussianDualInFirstChaos Γ (ℓd q))).topologicalClosure hHeq
    (gaussianDualInFirstChaos Γ F)
  have h2 := orthProj_eq_sub (intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM A)
    (Submodule.span ℝ (Set.range fun q => gaussianDualInFirstChaos Γ (ℓd q))).topologicalClosure hHeq
    (gaussianDualInFirstChaos Γ G)
  change inner ℝ
    (((intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM A).orthogonalProjectionOnto
      (gaussianDualInFirstChaos Γ F) : CameronMartinSpace Γ))
    (((intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM A).orthogonalProjectionOnto
      (gaussianDualInFirstChaos Γ G) : CameronMartinSpace Γ)) = _
  rw [h1, h2]


theorem hsa_orth_eq
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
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
    (hcenter : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
    (r : CollaredRegion) (hcell : PatchInCell r.paddedPatch L)
    (D : Set ↥((extOpen r L : TopologicalSpace.Opens ℝ) : Set ℝ)) (hDd : Dense D) :
    intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM r.interior =
      (Submodule.span ℝ (Set.range fun q : D × Bool => gaussianDualInFirstChaos Γ
        (if q.2 then Complex.reCLM.comp (Lift.pointEvalC (evenSeries sc) L 1 hL hsum q.1.1.1)
          else Complex.imCLM.comp (Lift.pointEvalC (evenSeries sc) L 1 hL hsum q.1.1.1)))).topologicalClosureᗮ := by
  classical
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let ev : ℝ → GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℂ :=
    fun x => Lift.pointEvalC (evenSeries sc) L 1 hL hsum x
  let ℓd : D × Bool → GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ := fun q =>
    if q.2 then Complex.reCLM.comp (ev q.1.1.1) else Complex.imCLM.comp (ev q.1.1.1)
  show intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM r.interior =
    (Submodule.span ℝ (Set.range fun q : D × Bool => gaussianDualInFirstChaos Γ (ℓd q))).topologicalClosureᗮ
  apply Submodule.ext
  intro h
  have hc := hsa_carrier_eq hp hb hsc hL Γ hΓ hCM hsum r.interior
  let f : ℝ → ℂ := (hilbertSmooth hp₀ hb hsc 1 hL (cameronMartinInclusion Γ h)).val.toFun
  have hfield : ∀ x : ℝ, f x = ev x (cameronMartinInclusion Γ h) :=
    fun x => hilbertSmooth_eval hp₀ hb hsc 1 hL hsum x _
  have hfc : Continuous f := (smoothPeriodic_contDiff L _).continuous
  have hfp : Function.Periodic f L := (hilbertSmooth hp₀ hb hsc 1 hL (cameronMartinInclusion Γ h)).property
  have hmemL : h ∈ intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM r.interior ↔
      Function.support f ⊆ {x : ℝ | ∃ k : ℤ, ∃ y : ℝ, y ∈ closure r.interior ∧ x = y + (k : ℝ) * L} :=
    Set.ext_iff.mp hc h
  rw [hmemL, Function.support_subset_iff', ← vanish_extOpen_iff r L hL hcell f hfc hfp]
  have hD : (∀ x ∈ ((extOpen r L : TopologicalSpace.Opens ℝ) : Set ℝ), f x = 0) ↔
      ∀ d : D, f d.1.1 = 0 := by
    constructor
    · intro hx d; exact hx d.1.1 d.1.2
    · intro hd x hx
      let g : ↥((extOpen r L : TopologicalSpace.Opens ℝ) : Set ℝ) → ℂ := fun y => f y.1
      have hgc : Continuous g := hfc.comp continuous_subtype_val
      have hsub : D ⊆ {y | g y = 0} := fun d hd' => hd ⟨d, hd'⟩
      have hcl : closure D ⊆ {y | g y = 0} := closure_minimal hsub (isClosed_eq hgc continuous_const)
      rw [hDd.closure_eq] at hcl
      exact hcl (Set.mem_univ ⟨x, hx⟩)
  rw [hD]
  have hq : ∀ q : D × Bool, ℓd q (cameronMartinInclusion Γ h) = 0 ↔
      (if q.2 then (f q.1.1.1).re else (f q.1.1.1).im) = 0 := by
    rintro ⟨d, b⟩
    cases b <;> simp [ℓd, hfield]
  have hinner : ∀ q : D × Bool, inner ℝ (gaussianDualInFirstChaos Γ (ℓd q)) h =
      ℓd q (cameronMartinInclusion Γ h) := by
    intro q
    have := cameronMartinInclusion_dual Γ (by exact hcenter) h (by exact ℓd q)
    exact this.symm
  have hRHS : h ∈ (Submodule.span ℝ (Set.range fun q : D × Bool => gaussianDualInFirstChaos Γ (ℓd q))).topologicalClosureᗮ ↔
      ∀ q : D × Bool, inner ℝ (gaussianDualInFirstChaos Γ (ℓd q)) h = 0 := by
    rw [Submodule.orthogonal_closure]
    constructor
    · intro hh q
      exact (Submodule.mem_orthogonal _ _).mp hh _ (Submodule.subset_span ⟨q, rfl⟩)
    · intro hh
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (p := fun u _ => inner ℝ u h = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨q, rfl⟩; exact hh q
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]
  rw [hRHS]
  constructor
  · intro hd q
    rw [hinner, hq]
    obtain ⟨d, b⟩ := q
    have := hd d
    cases b
    · simp [this]
    · simp [this]
  · intro hq' d
    have h1 := hq' (d, true)
    have h2 := hq' (d, false)
    rw [hinner, hq] at h1 h2
    exact Complex.ext (by simpa using h1) (by simpa using h2)


/-- The exterior observations are all evaluations in the canonical physical
period cell outside the source interior, including its circle-exterior
boundary points. -/
@[instance_reducible] def circleExteriorEvalSigma (L : ℝ) (A : Set ℝ) :
    MeasurableSpace (SmoothPeriodic L) :=
  ⨆ x : {x : ℝ // x ∈ Set.Icc (-(L / 2)) (L / 2) ∧ x ∉ A},
    MeasurableSpace.comap
      (fun u : SmoothPeriodic L => u.val.toFun x)
      (borel ℂ)

/-- The literal centered residual of an actual periodic sample and its
exterior conditional mean. -/
def actualExteriorResidual (L : ℝ) (M : SmoothPeriodic L → SmoothPeriodic L)
    (u : SmoothPeriodic L) : SmoothPeriodic L :=
  ⟨SmoothField.ofContDiff (fun x => u.val.toFun x - (M u).val.toFun x)
      ((smoothPeriodic_contDiff L u).sub (smoothPeriodic_contDiff L (M u))),
    u.property.sub (M u).property⟩

/-- On the actual physical Fourier realization, the covariance of the
conditional residual Gaussian equals the intrinsic projected CM covariance. -/
theorem projected_form_eq_actual_exterior_conditional_covariance
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (r : CollaredRegion)
    (L : ℝ) (hL : 0 < L)
    (hcell : PatchInCell r.paddedPatch L) :
    ∃ hS : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ),
      letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := hS
      ∃ Γ : Measure (GaussianHilbert (evenSeries sc) L 1),
      ∃ K : SmoothPeriodic L → GaussianHilbert (evenSeries sc) L 1,
        IsProbabilityMeasure Γ ∧
        Measurable K ∧
        (physicalGaussianLaw p b hp hb sc hsc L hL).map K = Γ ∧
        (∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
          cmPhysicalCoefficients (evenSeries sc) L 1 (K u) =
            smoothFourierCoefficients L u) ∧
        ∃ hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L 1) =
          fourierCoordinateLaw (evenSeries sc) L,
        ∃ hG : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
          (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ,
        letI : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
          (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ := hG
        ∃ hCM : ∀ h : CameronMartinSpace Γ,
          Summable (fun n : ℤ => evenSeries sc (physicalFrequency L n) *
            ‖cmPhysicalCoefficients (evenSeries sc) L 1
              (cameronMartinInclusion Γ h) n‖ ^ 2),
        ∃ M : SmoothPeriodic L → SmoothPeriodic L,
          Measurable[circleExteriorEvalSigma L r.interior,
            borel (SmoothPeriodic L)] M ∧
          (∀ x : ℝ,
            Integrable (fun u : SmoothPeriodic L => u.val.toFun x)
                (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
            (fun u : SmoothPeriodic L => (M u).val.toFun x) =ᵐ[
              physicalGaussianLaw p b hp hb sc hsc L hL]
              (physicalGaussianLaw p b hp hb sc hsc L hL)[
                fun u : SmoothPeriodic L => u.val.toFun x |
                  circleExteriorEvalSigma L r.interior]) ∧
          (∀ (n : ℕ) (x : Fin n → ℝ),
            IsGaussian ((physicalGaussianLaw p b hp hb sc hsc L hL).map
              (fun u : SmoothPeriodic L =>
                (WithLp.toLp 2 (fun i : Fin n × Bool =>
                  if i.2 then
                    (u.val.toFun (x i.1) -
                      (M u).val.toFun (x i.1)).re
                  else
                    (u.val.toFun (x i.1) -
                      (M u).val.toFun (x i.1)).im) :
                  EuclideanSpace ℝ (Fin n × Bool)))) ∧
            ∀ i : Fin n × Bool,
              (∫ u, (WithLp.toLp 2 (fun i : Fin n × Bool =>
                if i.2 then
                  (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).re
                else
                  (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).im) :
                EuclideanSpace ℝ (Fin n × Bool)) i ∂
                  physicalGaussianLaw p b hp hb sc hsc L hL) = 0) ∧
          Indep
            (MeasurableSpace.comap
              (fun u : SmoothPeriodic L => fun x : ℝ =>
                u.val.toFun x - (M u).val.toFun x)
              (inferInstance : MeasurableSpace (ℝ → ℂ)))
            (circleExteriorEvalSigma L r.interior)
            (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
          let R : SmoothPeriodic L → GaussianHilbert (evenSeries sc) L 1 :=
            fun u => K (actualExteriorResidual L M u)
          Measurable R ∧
          (∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
            cmPhysicalCoefficients (evenSeries sc) L 1 (R u) =
              smoothFourierCoefficients L (actualExteriorResidual L M u)) ∧
          let ρ : Measure (GaussianHilbert (evenSeries sc) L 1) :=
            (physicalGaussianLaw p b hp hb sc hsc L hL).map R
          IsGaussian ρ ∧
          (∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ,
            (∫ z, Λ z ∂ρ) = 0) ∧
          Indep
            (MeasurableSpace.comap R
              (inferInstance :
                MeasurableSpace (GaussianHilbert (evenSeries sc) L 1)))
            (circleExteriorEvalSigma L r.interior)
            (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
          ∀ F G : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ,
            Integrable F ρ ∧
            Integrable G ρ ∧
            Integrable (fun z => (F z) * (G z)) ρ ∧
            (∫ z,
              (F z - ∫ w, F w ∂ρ) *
                (G z - ∫ w, G w ∂ρ) ∂ρ) =
              intrinsicCenteredConditionalCovariance hp hb hsc hL Γ
                hΓ
                hCM r.interior F G
  := by
  classical
  obtain ⟨hS, Γ, K0, hprob, hK0, hmap0, hsample0, hΓ, hG, h0, h1, h2, h3⟩ :=
    physicalGaussianLaw_cameronMartin p b hp hb sc hsc L hL 1 (by norm_num)
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := hS
  letI : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
    (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ := hG
  have hCM : ∀ h : CameronMartinSpace Γ,
      Summable (fun n : ℤ => evenSeries sc (physicalFrequency L n) *
        ‖cmPhysicalCoefficients (evenSeries sc) L 1 (cameronMartinInclusion Γ h) n‖ ^ 2) :=
    fun h => (h2 h).1
  obtain ⟨-, hsum, -, hγprob, -, -, -, -, -⟩ := gaussian_support p b hp hb sc hsc L hL 1 (by norm_num)
  have hp₀ : 0 < p := lt_trans (by norm_num) hp
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  haveI : IsProbabilityMeasure γ := hγprob
  -- everywhere-defined Fourier realization
  let K : SmoothPeriodic L → GaussianHilbert (evenSeries sc) L 1 :=
    fun u => coeffLift (evenSeries sc) L 1 (smoothFourierCoefficients L u)
  have hKmeas : Measurable K :=
    measurable_coeffLift_comp (evenSeries sc) L 1 _ (measurable_smoothFourierCoefficients L)
  have hKcoef : ∀ᵐ u ∂γ, cmPhysicalCoefficients (evenSeries sc) L 1 (K u) =
      smoothFourierCoefficients L u := by
    filter_upwards [hsample0] with u hu
    exact cmPhysicalCoefficients_coeffLift_of_mem (evenSeries sc) L 1 ⟨K0 u, hu⟩
  have hKae : K =ᵐ[γ] K0 := by
    filter_upwards [hsample0, hKcoef] with u hu hu'
    exact cmPhysicalCoefficients_injective (evenSeries sc) L 1 (hu'.trans hu.symm)
  have hmapK : γ.map K = Γ := (Measure.map_congr hKae).trans hmap0
  have hKI : Integrable K γ := by
    have hI : Integrable id (γ.map K) := by
      rw [hmapK]
      exact (IsGaussian.memLp_two_id (μ := Γ)).integrable (by norm_num)
    exact hI.comp_measurable hKmeas
  refine ⟨hS, Γ, K, hprob, hKmeas, hmapK, hKcoef, hΓ, hG, hCM, ?_⟩
  -- exterior open set and sigma algebra
  let O : TopologicalSpace.Opens ℝ := extOpen r L
  have hσ : circleExteriorEvalSigma L r.interior = smoothRestrictionSigma L O :=
    circleEvalSigma_eq_smoothRestriction r L hL hcell
  let M : SmoothPeriodic L → SmoothPeriodic L := smoothConditionalMean hp₀ hb hsc 1 hL γ K O
  let ev : ℝ → GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℂ :=
    fun x => Lift.pointEvalC (evenSeries sc) L 1 hL hsum x
  have heval : ∀ x, (fun u => ev x (K u)) =ᵐ[γ] (fun u : SmoothPeriodic L => u.val.toFun x) :=
    fun x => Lift.pointEvalC_physical_ae p b hp hb sc hsc L hL 1 hsum K hKcoef x
  have hint : ∀ x, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ := fun x =>
    ((ev x).integrable_comp hKI).congr (heval x)
  have hcond : ∀ x : ℝ, (fun u => (M u).val.toFun x) =ᵐ[γ]
      γ[fun u : SmoothPeriodic L => u.val.toFun x | smoothRestrictionSigma L O] := by
    intro x
    let H : SmoothPeriodic L → GaussianHilbert (evenSeries sc) L 1 := γ[K | smoothRestrictionSigma L O]
    have heq : (fun u => (M u).val.toFun x) = fun u => ev x (H u) := by
      funext u
      exact hilbertSmooth_eval hp₀ hb hsc 1 hL hsum x (H u)
    rw [heq]
    exact ((ev x).comp_condExp_comm hKI).trans (condExp_congr_ae (heval x))
  -- observations: real and imaginary parts at a countable dense subset of `O`
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (O : Set ℝ)
  have : Countable D := hDc.to_subtype
  let fD : D → SmoothPeriodic L → ℂ := fun d u => u.val.toFun d.1.1
  let part : Bool → ℂ → ℝ := fun b z => if b then z.re else z.im
  let evR : Bool → ℝ → GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ :=
    fun b x => if b then Complex.reCLM.comp (ev x) else Complex.imCLM.comp (ev x)
  let X : D × Bool → SmoothPeriodic L → ℝ := fun p u => part p.2 (fD p.1 u)
  let ℓd : D × Bool → GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ := fun p => evR p.2 p.1.1.1
  have hevcont : ∀ x : ℝ, Measurable fun u : SmoothPeriodic L => u.val.toFun x := fun x =>
    ((smoothPeriodic_continuous_eval L).comp (continuous_id.prodMk continuous_const)).measurable
  have hpart : ∀ b, Measurable (part b) := fun b => by
    cases b
    · exact Complex.measurable_im
    · exact Complex.measurable_re
  have hX : ∀ q, Measurable (X q) := fun q => (hpart q.2).comp (hevcont _)
  have hpartev : ∀ (b : Bool) (x : ℝ) (u : SmoothPeriodic L),
      part b (ev x (K u)) = evR b x (K u) := by
    intro b x u; cases b <;> rfl
  have hXY : ∀ q, X q =ᵐ[γ] fun u => ℓd q (K u) := by
    intro q
    filter_upwards [heval q.1.1.1] with u hu
    change part q.2 (u.val.toFun q.1.1.1) = evR q.2 q.1.1.1 (K u)
    rw [← hu, hpartev]
  have hobs : smoothRestrictionSigma L O = obsSigma X := by
    unfold smoothRestrictionSigma
    rw [NlsGge.Probability.Lift.observedSigma_eq_iSup_eval_dense L O D hDc hDd]
    exact (obsSigma_re_im fD).symm
  -- finite-dimensional residuals
  let J : Type := ℝ × Bool
  let V : J → SmoothPeriodic L → ℝ := fun q u => part q.2 (u.val.toFun q.1)
  have hV : ∀ j, Measurable (V j) := fun j => (hpart j.2).comp (hevcont _)
  have hVY : ∀ j, V j =ᵐ[γ] fun u => evR j.2 j.1 (K u) := by
    intro j
    filter_upwards [heval j.1] with u hu
    change part j.2 (u.val.toFun j.1) = evR j.2 j.1 (K u)
    rw [← hu, hpartev]
  obtain ⟨hGP, hmean, hInd⟩ := residual_gaussian_indep_of Γ γ hG h0 hKmeas hmapK ℓd X hX hXY
    (fun j => evR j.2 j.1) V hV hVY
  let Rr : J → SmoothPeriodic L → ℝ := fun j u =>
    part j.2 (u.val.toFun j.1 - (M u).val.toFun j.1)
  have hle := smoothRestrictionSigma_le L O
  have hZR : ∀ j : J, (fun u => V j u - (γ[V j | obsSigma X]) u) =ᵐ[γ] Rr j := by
    intro j
    obtain ⟨x, b⟩ := j
    have hm : γ[V (x, b) | obsSigma X] = γ[V (x, b) | smoothRestrictionSigma L O] := by
      rw [hobs]
    have hcb : (fun u => part b ((γ[fun u : SmoothPeriodic L => u.val.toFun x |
        smoothRestrictionSigma L O]) u)) =ᵐ[γ] γ[V (x, b) | smoothRestrictionSigma L O] := by
      cases b
      · exact condExp_im_ae γ hle _ (hint x)
      · exact condExp_re_ae γ hle _ (hint x)
    rw [hm]
    filter_upwards [hcb, hcond x] with u h1 h2
    rw [← h1]
    show part b (u.val.toFun x) - part b ((γ[fun u : SmoothPeriodic L => u.val.toFun x |
      smoothRestrictionSigma L O]) u) = part b (u.val.toFun x - (M u).val.toFun x)
    rw [← h2]
    cases b <;> simp [part]
  have hGP' : IsGaussianProcess Rr γ := hGP.congr hZR
  refine ⟨M, ?_, fun x => ⟨hint x, ?_⟩, ?_, ?_, ?_⟩
  · rw [hσ]; exact measurable_smoothConditionalMean hp₀ hb hsc 1 hL γ K O
  · rw [hσ]; exact hcond x
  · intro n x
    let t : Fin n × Bool → J := fun i => (x i.1, i.2)
    have hv := (hasGaussianLaw_fintuple hGP' t).toLp_pi 2
    refine ⟨hv.isGaussian_map, fun i => ?_⟩
    have h1 : (∫ u, (WithLp.toLp 2 (fun i : Fin n × Bool =>
            if i.2 then (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).re
            else (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).im) :
            EuclideanSpace ℝ (Fin n × Bool)) i ∂γ) = ∫ u, Rr (t i) u ∂γ := rfl
    rw [h1, ← integral_congr_ae (hZR (t i))]
    exact hmean (t i)
  · rw [hσ]
    let Xf : SmoothPeriodic L → (D × Bool → ℝ) := fun ω d => X d ω
    let Zf : SmoothPeriodic L → (J → ℝ) := fun ω j => V j ω - (γ[V j | obsSigma X]) ω
    let Zq : SmoothPeriodic L → (ℚ × Bool → ℝ) := fun ω qb => Zf ω ((qb.1 : ℝ), qb.2)
    let Rq : SmoothPeriodic L → (ℚ × Bool → ℝ) := fun ω qb => Rr ((qb.1 : ℝ), qb.2) ω
    have hq : IndepFun Zq Xf γ :=
      hInd.comp (φ := fun g : J → ℝ => fun qb : ℚ × Bool => g ((qb.1 : ℝ), qb.2)) (ψ := id)
        (measurable_pi_iff.mpr fun qb => measurable_pi_apply _) measurable_id
    have hae : Zq =ᵐ[γ] Rq := by
      have : ∀ qb : ℚ × Bool, ∀ᵐ ω ∂γ, Zq ω qb = Rq ω qb := fun qb => hZR ((qb.1 : ℝ), qb.2)
      filter_upwards [ae_all_iff.mpr this] with ω hω using funext hω
    have hq2 : IndepFun Rq Xf γ := hq.congr hae (Filter.EventuallyEq.refl _ _)
    rw [IndepFun_iff_Indep] at hq2
    have hA : MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ)) ≤
        MeasurableSpace.comap Rq (inferInstance : MeasurableSpace (ℚ × Bool → ℝ)) := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun x => ?_
      rw [MeasurableSpace.comap_comp]
      refine Measurable.comap_le (m₁ := MeasurableSpace.comap Rq inferInstance) ?_
      refine measurable_of_rational (m := MeasurableSpace.comap Rq inferInstance)
        (fun u x => u.val.toFun x - (M u).val.toFun x) (fun u => ?_) (fun q => ?_) x
      · exact (smoothPeriodic_contDiff L u).continuous.sub (smoothPeriodic_contDiff L (M u)).continuous
      · have hc : ∀ b : Bool, Measurable[MeasurableSpace.comap Rq inferInstance]
            (fun u => Rq u (q, b)) := fun b =>
          (measurable_pi_apply (q, b)).comp (comap_measurable Rq)
        have hre : Measurable[MeasurableSpace.comap Rq inferInstance] (fun u =>
            (u.val.toFun (q : ℝ) - (M u).val.toFun (q : ℝ)).re) := hc true
        have him : Measurable[MeasurableSpace.comap Rq inferInstance] (fun u =>
            (u.val.toFun (q : ℝ) - (M u).val.toFun (q : ℝ)).im) := hc false
        have : (fun u : SmoothPeriodic L => u.val.toFun (q : ℝ) - (M u).val.toFun (q : ℝ)) =
            fun u => (((u.val.toFun (q : ℝ) - (M u).val.toFun (q : ℝ)).re : ℝ) : ℂ) +
              ((u.val.toFun (q : ℝ) - (M u).val.toFun (q : ℝ)).im : ℝ) * Complex.I := by
          funext u; exact (Complex.re_add_im _).symm
        rw [this]
        exact (Complex.measurable_ofReal.comp hre).add
          ((Complex.measurable_ofReal.comp him).mul_const _)
    have hB : smoothRestrictionSigma L O ≤
        MeasurableSpace.comap Xf (inferInstance : MeasurableSpace (D × Bool → ℝ)) := by
      rw [hobs]
      refine iSup_le fun d => ?_
      have : Measurable[MeasurableSpace.comap Xf inferInstance] (X d) :=
        (measurable_pi_apply d).comp (comap_measurable Xf)
      exact this.comap_le
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hq2 hA) hB
  · intro R
    let H : SmoothPeriodic L → GaussianHilbert (evenSeries sc) L 1 := γ[K | smoothRestrictionSigma L O]
    have hMH : ∀ u, smoothFourierCoefficients L (M u) =
        cmPhysicalCoefficients (evenSeries sc) L 1 (H u) :=
      fun u => smoothConditionalMean_fourier hp₀ hb hsc 1 hL γ K O u
    have hres : ∀ u, smoothFourierCoefficients L (actualExteriorResidual L M u) =
        smoothFourierCoefficients L u - cmPhysicalCoefficients (evenSeries sc) L 1 (H u) := by
      intro u
      rw [smoothFourierCoefficients_sub L u (M u) (actualExteriorResidual L M u) (fun x => rfl), hMH]
    have hHmeas : Measurable H :=
      Measurable.mono (stronglyMeasurable_condExp (μ := γ) (m := smoothRestrictionSigma L O)
        (f := K)).measurable hle le_rfl
    have hRfun : R = fun u => coeffLift (evenSeries sc) L 1
        (smoothFourierCoefficients L u - cmPhysicalCoefficients (evenSeries sc) L 1 (H u)) := by
      funext u
      show coeffLift (evenSeries sc) L 1
        (smoothFourierCoefficients L (actualExteriorResidual L M u)) = _
      rw [hres]
    have hRmeas : Measurable R := by
      rw [hRfun]
      exact measurable_coeffLift_comp (evenSeries sc) L 1 _ ((measurable_smoothFourierCoefficients L).sub
        ((continuous_cmPhysicalCoefficients (evenSeries sc) L 1).measurable.comp hHmeas))
    have hmemae : ∀ᵐ u ∂γ,
        (smoothFourierCoefficients L u - cmPhysicalCoefficients (evenSeries sc) L 1 (H u)) ∈
          Set.range (cmPhysicalCoefficients (evenSeries sc) L 1) ∧
        cmPhysicalCoefficients (evenSeries sc) L 1 (K u - H u) =
          smoothFourierCoefficients L u - cmPhysicalCoefficients (evenSeries sc) L 1 (H u) := by
      filter_upwards [hKcoef] with u hu
      have hsub : cmPhysicalCoefficients (evenSeries sc) L 1 (K u - H u) =
          cmPhysicalCoefficients (evenSeries sc) L 1 (K u) -
            cmPhysicalCoefficients (evenSeries sc) L 1 (H u) := rfl
      refine ⟨⟨K u - H u, ?_⟩, ?_⟩ <;> rw [hsub, hu]
    have hRcoef : ∀ u, (smoothFourierCoefficients L u -
        cmPhysicalCoefficients (evenSeries sc) L 1 (H u)) ∈
          Set.range (cmPhysicalCoefficients (evenSeries sc) L 1) →
        cmPhysicalCoefficients (evenSeries sc) L 1 (R u) =
          smoothFourierCoefficients L u - cmPhysicalCoefficients (evenSeries sc) L 1 (H u) := by
      intro u hm
      rw [congrFun hRfun u]
      exact cmPhysicalCoefficients_coeffLift_of_mem (evenSeries sc) L 1 hm
    have hRae : R =ᵐ[γ] fun u => K u - H u := by
      filter_upwards [hmemae] with u hu
      apply cmPhysicalCoefficients_injective (evenSeries sc) L 1
      rw [hRcoef u hu.1, hu.2]
    refine ⟨hRmeas, ?_, ?_⟩
    · filter_upwards [hmemae] with u hu
      rw [hres u]
      exact hRcoef u hu.1
    · intro ρ
      have hRF : ∀ F : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ,
          (fun u => F (R u)) =ᵐ[γ] fun u => F (K u) - (γ[fun u => F (K u) | obsSigma X]) u := by
        intro F
        rw [← hobs]
        filter_upwards [hRae, F.comp_condExp_comm hKI] with u h1 h2
        have h1' : R u = K u - H u := h1
        show F (R u) = F (K u) - (γ[fun u => F (K u) | smoothRestrictionSigma L O]) u
        rw [h1', map_sub]
        exact congrArg (fun t => F (K u) - t) h2
      obtain ⟨hGPF, hmeanF, hIndF⟩ := residual_gaussian_indep_of Γ γ hG h0 hKmeas hmapK ℓd X hX hXY
        (fun F : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ => F) (fun F u => F (K u))
        (fun F => F.continuous.measurable.comp hKmeas) (fun F => Filter.EventuallyEq.rfl)
      have hFlaw : ∀ F : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ,
          HasGaussianLaw (fun u => F (R u)) γ := fun F =>
        (hGPF.hasGaussianLaw_eval F).congr (hRF F).symm
      have hρG : IsGaussian ρ := by
        refine isGaussian_of_isGaussian_map fun F => ?_
        have : ρ.map F = γ.map (fun u => F (R u)) := by
          rw [show ρ = γ.map R from rfl, Measure.map_map F.continuous.measurable hRmeas]; rfl
        rw [this]
        exact (hFlaw F).isGaussian_map
      have hcent : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, ∫ z, Λ z ∂ρ = 0 := by
        intro Λ
        rw [show ρ = γ.map R from rfl,
          integral_map hRmeas.aemeasurable Λ.continuous.aestronglyMeasurable,
          integral_congr_ae (hRF Λ)]
        exact hmeanF Λ
      have hIndR : Indep (MeasurableSpace.comap R
          (inferInstance : MeasurableSpace (GaussianHilbert (evenSeries sc) L 1)))
          (circleExteriorEvalSigma L r.interior) γ := by
        rw [hσ]
        let c : ℤ × Bool → (GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ) := fun q =>
          if q.2 then Complex.reCLM.comp
            (NlsGge.Pilot.rawCoordinateCLM (cmPhysicalAmbientWeight (evenSeries sc) L 1) q.1)
          else Complex.imCLM.comp
            (NlsGge.Pilot.rawCoordinateCLM (cmPhysicalAmbientWeight (evenSeries sc) L 1) q.1)
        let Xf : SmoothPeriodic L → (D × Bool → ℝ) := fun ω d => X d ω
        have hq := hIndF.comp
          (φ := fun g : (GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ) → ℝ => fun q : ℤ × Bool => g (c q))
          (ψ := id) (measurable_pi_iff.mpr fun q => measurable_pi_apply _) measurable_id
        let Rc : SmoothPeriodic L → (ℤ × Bool → ℝ) := fun ω q => c q (R ω)
        have hae : (fun ω (q : ℤ × Bool) => ((fun (F : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ)
            (ω : SmoothPeriodic L) => F (K ω) - (γ[fun u => F (K u) | obsSigma X]) ω) (c q)) ω) =ᵐ[γ] Rc := by
          filter_upwards [ae_all_iff.mpr (fun q : ℤ × Bool => hRF (c q))] with ω hω
          funext q; exact (hω q).symm
        have hq2 : IndepFun Rc Xf γ := hq.congr hae (Filter.EventuallyEq.refl _ _)
        rw [IndepFun_iff_Indep] at hq2
        have hA : MeasurableSpace.comap R
            (inferInstance : MeasurableSpace (GaussianHilbert (evenSeries sc) L 1)) ≤
            MeasurableSpace.comap Rc (inferInstance : MeasurableSpace (ℤ × Bool → ℝ)) := by
          have hemb := measurableEmbedding_cmPhysicalCoefficients (evenSeries sc) L 1
          rw [← hemb.comap_eq, MeasurableSpace.comap_comp]
          refine Measurable.comap_le (m₁ := MeasurableSpace.comap Rc inferInstance) ?_
          letI m0 : MeasurableSpace (SmoothPeriodic L) := MeasurableSpace.comap Rc inferInstance
          refine measurable_pi_iff.mpr fun n => ?_
          have hre : Measurable (fun u => c (n, true) (R u)) :=
            (measurable_pi_apply (n, true)).comp (comap_measurable Rc)
          have him : Measurable (fun u => c (n, false) (R u)) :=
            (measurable_pi_apply (n, false)).comp (comap_measurable Rc)
          have heq : (fun u => (cmPhysicalCoefficients (evenSeries sc) L 1 ∘ R) u n) =
              fun u => ((c (n, true) (R u) : ℝ) : ℂ) + ((c (n, false) (R u) : ℝ) : ℂ) * Complex.I := by
            funext u
            simp only [c, Function.comp, ite_true, Bool.false_eq_true, ite_false,
              ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
              NlsGge.Pilot.rawCoordinateCLM_apply]
            exact (Complex.re_add_im _).symm
          show Measurable (fun u => (cmPhysicalCoefficients (evenSeries sc) L 1 ∘ R) u n)
          rw [heq]
          exact (Complex.measurable_ofReal.comp hre).add ((Complex.measurable_ofReal.comp him).mul_const _)
        have hB : smoothRestrictionSigma L O ≤
            MeasurableSpace.comap Xf (inferInstance : MeasurableSpace (D × Bool → ℝ)) := by
          rw [hobs]
          refine iSup_le fun d => ?_
          have : Measurable[MeasurableSpace.comap Xf inferInstance] (X d) :=
            (measurable_pi_apply d).comp (comap_measurable Xf)
          exact this.comap_le
        exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hq2 hA) hB
      have hscore : ∀ F : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ,
          (fun u => F (R u)) =ᵐ[γ] fun u => cameronMartinScore Γ (residualElem Γ ℓd F) (K u) := fun F =>
        (hRF F).trans (residual_ae_score Γ γ h0 hKmeas hmapK ℓd X hX hXY F (fun u => F (K u))
          Filter.EventuallyEq.rfl)
      have hHeq := hsa_orth_eq hp hb hsc hL Γ hΓ hCM hsum h0 r hcell D hDd
      refine ⟨hρG, hcent, hIndR, fun F G => ?_⟩
      letI hρG' : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
        (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ ρ := hρG
      have hmem : ∀ F : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, MemLp F 2 ρ :=
        fun F => IsGaussian.memLp_dual ρ F 2 (by simp)
      refine ⟨(hmem F).integrable (by norm_num), (hmem G).integrable (by norm_num),
        (hmem F).integrable_mul (hmem G), ?_⟩
      rw [hcent F, hcent G]
      simp only [sub_zero]
      rw [show ρ = γ.map R from rfl,
        integral_map (f := fun z => F z * G z) hRmeas.aemeasurable (F.continuous.mul G.continuous).aestronglyMeasurable]
      have hint1 : (∫ x, F (R x) * G (R x) ∂γ) = ∫ x, cameronMartinScore Γ (residualElem Γ ℓd F) (K x) *
          cameronMartinScore Γ (residualElem Γ ℓd G) (K x) ∂γ := by
        refine integral_congr_ae ?_
        filter_upwards [hscore F, hscore G] with u h1 h2
        rw [h1, h2]
      rw [hint1]
      have hsF := cameronMartinScore_measurable Γ (residualElem Γ ℓd F)
      have hsG := cameronMartinScore_measurable Γ (residualElem Γ ℓd G)
      have hmapint := integral_map (μ := γ) (φ := K)
        (f := fun x => cameronMartinScore Γ (residualElem Γ ℓd F) x *
          cameronMartinScore Γ (residualElem Γ ℓd G) x) hKmeas.aemeasurable
        (hsF.mul hsG).aestronglyMeasurable
      rw [hmapK] at hmapint
      refine hmapint.symm.trans ?_
      rw [intrinsic_cov_eq_inner_residual hp hb hsc hL Γ hΓ hCM r.interior ℓd hHeq F G]
      exact score_prod_integral_eq_inner Γ h0 (residualElem Γ ℓd F) (residualElem Γ ℓd G)

end NlsGge.Thermodynamic.HSACarrierProbe
