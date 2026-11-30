import NlsGge.InfiniteVolume.Specification.CollarEnergyLocality
import NlsGge.InfiniteVolume.Specification.CollarLocality
import NlsGge.InfiniteVolume.Specification.GaussianClass
import NlsGge.InfiniteVolume.Specification.Exterior
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Specification.HSACarrierEqualities
import NlsGge.InfiniteVolume.Fields.LocalizationSymbols
import NlsGge.Signed.PeriodicGaussian

/-!
SP-03 collar Markov decomposition (author `signed2`): the Hilbert-space decomposition (A0)-(A3) of the orthogonal complement
of the collar-evaluation span, generic and concrete.  Only the new declarations of the former part 3c.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal
noncomputable section

namespace NlsGge.Specification.SP03

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability
open NlsGge.Thermodynamic.GaussianLocalization

/-! ### Continuation of the Cameron--Martin section (former part 3c) -/

section CM

variable {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
  {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
  [hS : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ)]
  {L : ℝ} (hL : 0 < L)
  (Γ : Measure (GaussianHilbert (evenSeries sc) L 1))
  [hG : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
    (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ]

variable {Γ}

theorem fld_add (a c : CameronMartinSpace Γ) (z : ℝ) :
    (fld hp hb hsc hL Γ (a + c)).val.toFun z =
      (fld hp hb hsc hL Γ a).val.toFun z + (fld hp hb hsc hL Γ c).val.toFun z := by
  unfold fld
  rw [map_add]
  exact hilbertSmooth_add_apply hp hb hsc hL _ _ z

theorem fld_zero (z : ℝ) : (fld hp hb hsc hL Γ (0 : CameronMartinSpace Γ)).val.toFun z = 0 := by
  have h := fld_add hp hb hsc hL (0 : CameronMartinSpace Γ) 0 z
  rw [add_zero] at h
  have : (fld hp hb hsc hL Γ (0 : CameronMartinSpace Γ)).val.toFun z +
      (fld hp hb hsc hL Γ (0 : CameronMartinSpace Γ)).val.toFun z =
      (fld hp hb hsc hL Γ (0 : CameronMartinSpace Γ)).val.toFun z := h.symm
  linear_combination this

theorem fld_sub (a c : CameronMartinSpace Γ) (z : ℝ) :
    (fld hp hb hsc hL Γ (a - c)).val.toFun z =
      (fld hp hb hsc hL Γ a).val.toFun z - (fld hp hb hsc hL Γ c).val.toFun z := by
  have h := fld_add hp hb hsc hL (a - c) c z
  rw [sub_add_cancel] at h
  linear_combination -h

/-- Membership in the orthogonal complement of the closed span of collar-evaluation representers
is vanishing of the field on the open observation set. -/
theorem mem_orth_iff
    (hcenter : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / evenSeries sc (physicalFrequency L n)))
    (O : TopologicalSpace.Opens ℝ) (D : Set ↥(O : Set ℝ)) (hDd : Dense D)
    (h : CameronMartinSpace Γ) :
    h ∈ (Submodule.span ℝ (Set.range fun q : D × Bool => gaussianDualInFirstChaos Γ
        (if q.2 then Complex.reCLM.comp
            (Lift.pointEvalC (evenSeries sc) L 1 hL hsum q.1.1.1)
          else Complex.imCLM.comp
            (Lift.pointEvalC (evenSeries sc) L 1 hL hsum q.1.1.1)))).topologicalClosureᗮ ↔
      ∀ x ∈ (O : Set ℝ), (fld hp hb hsc hL Γ h).val.toFun x = 0 := by
  classical
  let ev : ℝ → GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℂ :=
    fun x => Lift.pointEvalC (evenSeries sc) L 1 hL hsum x
  let ℓd : D × Bool → GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ := fun q =>
    if q.2 then Complex.reCLM.comp (ev q.1.1.1) else Complex.imCLM.comp (ev q.1.1.1)
  show h ∈ (Submodule.span ℝ (Set.range fun q : D × Bool =>
    gaussianDualInFirstChaos Γ (ℓd q))).topologicalClosureᗮ ↔ _
  let f : ℝ → ℂ := (fld hp hb hsc hL Γ h).val.toFun
  have hfield : ∀ x : ℝ, f x = ev x (cameronMartinInclusion Γ h) :=
    fun x => hilbertSmooth_eval hp hb hsc 1 hL hsum x _
  have hfc : Continuous f := (smoothPeriodic_contDiff L _).continuous
  have hD : (∀ x ∈ (O : Set ℝ), f x = 0) ↔ ∀ d : D, f d.1.1 = 0 := by
    constructor
    · intro hx d; exact hx d.1.1 d.1.2
    · intro hd x hx
      let g : ↥(O : Set ℝ) → ℂ := fun y => f y.1
      have hgc : Continuous g := hfc.comp continuous_subtype_val
      have hsub : D ⊆ {y | g y = 0} := fun d hd' => hd ⟨d, hd'⟩
      have hcl : closure D ⊆ {y | g y = 0} := closure_minimal hsub (isClosed_eq hgc continuous_const)
      rw [hDd.closure_eq] at hcl
      exact hcl (Set.mem_univ ⟨x, hx⟩)
  have hq : ∀ q : D × Bool, ℓd q (cameronMartinInclusion Γ h) = 0 ↔
      (if q.2 then (f q.1.1.1).re else (f q.1.1.1).im) = 0 := by
    rintro ⟨d, b'⟩
    cases b' <;> simp [ℓd, hfield]
  have hinner : ∀ q : D × Bool, inner ℝ (gaussianDualInFirstChaos Γ (ℓd q)) h =
      ℓd q (cameronMartinInclusion Γ h) := by
    intro q
    have := cameronMartinInclusion_dual Γ (by exact hcenter) h (by exact ℓd q)
    exact this.symm
  have hRHS : h ∈ (Submodule.span ℝ (Set.range fun q : D × Bool =>
      gaussianDualInFirstChaos Γ (ℓd q))).topologicalClosureᗮ ↔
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
  rw [hRHS, hD]
  constructor
  · intro hq' d
    have h1 := hq' (d, true)
    have h2 := hq' (d, false)
    rw [hinner, hq] at h1 h2
    exact Complex.ext (by simpa using h1) (by simpa using h2)
  · intro hd q
    rw [hinner, hq]
    obtain ⟨d, b'⟩ := q
    have := hd d
    cases b'
    · simp [this]
    · simp [this]

end CM

/-! ### Periodization and the circle cell -/

theorem mem_of_mem_periodized_of_cell {L : ℝ} (hL : 0 < L) {P : Set ℝ}
    (hP : P ⊆ Set.Ioo (-(L / 2)) (L / 2)) {x : ℝ} (hx : x ∈ Set.Ioo (-(L / 2)) (L / 2))
    (h : x ∈ periodized L P) : x ∈ P := by
  obtain ⟨k, hk⟩ := h
  have hkc := hP hk
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      exact_mod_cast this
    have hlt : |(k : ℝ) * L| < L := by
      have : |x - (x - (k : ℝ) * L)| < L := by
        rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hkc.1, hkc.2]
      simpa using this
    rw [abs_mul, abs_of_pos hL] at hlt
    nlinarith
  subst hk0
  simpa using hk


theorem not_mem_both_periodized {L : ℝ} (hL : 0 < L) {P Q : Set ℝ}
    (hP : P ⊆ Set.Ioo (-(L / 2)) (L / 2)) (hQ : Q ⊆ Set.Ioo (-(L / 2)) (L / 2))
    (hd : Disjoint P Q) (x : ℝ) (h1 : x ∈ periodized L P) (h2 : x ∈ periodized L Q) : False := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨m, hm⟩ := h2
  have hy : (x - (k : ℝ) * L) ∈ periodized L Q := by
    refine ⟨m - k, ?_⟩
    have : x - (k : ℝ) * L - ((m - k : ℤ) : ℝ) * L = x - (m : ℝ) * L := by push_cast; ring
    rw [this]; exact hm
  have := mem_of_mem_periodized_of_cell hL hQ (hP hk) hy
  exact Set.disjoint_left.mp hd hk this

section Geometry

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
theorem mem_H_iff (c : RationalCollaredInterval) (h : CameronMartinSpace Γ) :
    h ∈ intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior ↔
      ∀ x, x ∉ periodized L (Set.Icc (c.left : ℝ) c.right) →
        (fld (lt_trans (by norm_num) hp) hb hsc hL Γ h).val.toFun x = 0 := by
  have hc := hsa_carrier_eq hp hb hsc hL Γ hΓ hCM hsum c.interior
  have hmem := Set.ext_iff.mp hc h
  have hcl : closure c.interior = Set.Icc (c.left : ℝ) c.right :=
    closure_Ioo (by have := c.left_lt_right; exact_mod_cast this.ne)
  have hset : {x : ℝ | ∃ k : ℤ, ∃ y : ℝ, y ∈ closure c.interior ∧ x = y + (k : ℝ) * L} =
      periodized L (Set.Icc (c.left : ℝ) c.right) := by
    ext x
    constructor
    · rintro ⟨k, y, hy, rfl⟩
      exact ⟨k, by simpa [hcl] using hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, x - (k : ℝ) * L, by rw [hcl]; exact hk, by ring⟩
  have hmem' : h ∈ intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior ↔
      Function.support (fld (lt_trans (by norm_num) hp) hb hsc hL Γ h).val.toFun ⊆
        periodized L (Set.Icc (c.left : ℝ) c.right) := by
    rw [← hset]
    exact hmem
  rw [hmem', Function.support_subset_iff']


/-- The closed span of the collar-evaluation representers over a dense set `D` of an open
observation set `O` (real and imaginary parts of the actual point evaluations). -/
def collarSpan
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / evenSeries sc (physicalFrequency L n)))
    (O : TopologicalSpace.Opens ℝ) (D : Set ↥(O : Set ℝ)) :
    Submodule ℝ (CameronMartinSpace Γ) :=
  (Submodule.span ℝ (Set.range fun q : D × Bool => gaussianDualInFirstChaos Γ
        (if q.2 then Complex.reCLM.comp
            (Lift.pointEvalC (evenSeries sc) L 1 hL hsum q.1.1.1)
          else Complex.imCLM.comp
            (Lift.pointEvalC (evenSeries sc) L 1 hL hsum q.1.1.1)))).topologicalClosure

include hsum in
theorem mem_collarSpan_orth_iff
    (hcenter : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
    (O : TopologicalSpace.Opens ℝ) (D : Set ↥(O : Set ℝ)) (hDd : Dense D)
    (h : CameronMartinSpace Γ) :
    h ∈ (collarSpan hL Γ hsum O D)ᗮ ↔
      ∀ x ∈ (O : Set ℝ), (fld (lt_trans (by norm_num) hp) hb hsc hL Γ h).val.toFun x = 0 :=
  mem_orth_iff (lt_trans (by norm_num) hp) hb hsc hL hcenter hsum O D hDd h

end Geometry

theorem padded_subset_cell {L : ℝ} (r : CollaredRegion) (hcell : PatchInCell r.paddedPatch L)
    {c : RationalCollaredInterval} (hc : c ∈ r.components) :
    c.padded ⊆ Set.Ioo (-(L / 2)) (L / 2) := fun x hx =>
  hcell (subset_closure (show x ∈ (r.paddedPatch : Set ℝ) from Set.mem_iUnion₂.mpr ⟨c, hc, hx⟩))

theorem Icc_subset_padded (c : RationalCollaredInterval) :
    Set.Icc (c.left : ℝ) c.right ⊆ c.padded := by
  intro x hx
  have hl : (0 : ℝ) < (c.leftWidth : ℝ) := by exact_mod_cast c.leftWidth_pos
  have hr : (0 : ℝ) < (c.rightWidth : ℝ) := by exact_mod_cast c.rightWidth_pos
  simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith [hx.1, hx.2]

theorem padded_diff_Icc_subset_collars (c : RationalCollaredInterval) :
    c.padded \ Set.Icc (c.left : ℝ) c.right ⊆ c.collars := by
  rintro x ⟨hx, hnot⟩
  simp only [RationalCollaredInterval.padded, RationalCollaredInterval.collars, Set.mem_Ioo,
    Set.mem_union, Rat.cast_sub, Rat.cast_add, Set.mem_Icc, not_and_or, not_le] at hx hnot ⊢
  rcases hnot with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

theorem collars_disjoint_Icc (c : RationalCollaredInterval) :
    Disjoint c.collars (Set.Icc (c.left : ℝ) c.right) := by
  rw [Set.disjoint_left]
  intro x hx hxI
  simp only [RationalCollaredInterval.collars, Set.mem_union, Set.mem_Ioo] at hx
  rcases hx with h | h <;> linarith [hxI.1, hxI.2, h.1, h.2]

theorem collars_subset_padded' (c : RationalCollaredInterval) : c.collars ⊆ c.padded := by
  intro x hx
  have hlr : (c.left : ℝ) < c.right := by exact_mod_cast c.left_lt_right
  have hl : (0 : ℝ) < (c.leftWidth : ℝ) := by exact_mod_cast c.leftWidth_pos
  have hr : (0 : ℝ) < (c.rightWidth : ℝ) := by exact_mod_cast c.rightWidth_pos
  simp only [RationalCollaredInterval.collars, Set.mem_union, Set.mem_Ioo,
    Rat.cast_sub, Rat.cast_add] at hx
  simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add]
  rcases hx with hx | hx <;> constructor <;> linarith [hx.1, hx.2]

theorem collar_not_mem_periodized_Icc {L : ℝ} (hL : 0 < L) (r : CollaredRegion)
    (hcell : PatchInCell r.paddedPatch L) {c d : RationalCollaredInterval}
    (hc : c ∈ r.components) (hd : d ∈ r.components) {x : ℝ} (hx : x ∈ d.collars) :
    x ∉ periodized L (Set.Icc (c.left : ℝ) c.right) := by
  intro hxp
  have hxc : x ∈ Set.Ioo (-(L / 2)) (L / 2) := padded_subset_cell r hcell hd (collars_subset_padded' d hx)
  have hxI := mem_of_mem_periodized_of_cell hL
    ((Icc_subset_padded c).trans (padded_subset_cell r hcell hc)) hxc hxp
  by_cases hcd : c = d
  · subst hcd
    exact Set.disjoint_left.mp (collars_disjoint_Icc c) hx hxI
  · exact Set.disjoint_left.mp (r.disjoint_padded c hc d hd hcd)
      (Icc_subset_padded c hxI) (collars_subset_padded' d hx)


section Main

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
/-- Collar Markov decomposition (Hilbert form), generic in the realized Gaussian data. -/
theorem collar_markov_decomposition_generic
    (hcenter : ∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
    (hd : CMData (evenSeries sc) L Γ)
    (r : CollaredRegion) (hcell : PatchInCell r.paddedPatch L)
    (D : Set ↥((r.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ)) (hDd : Dense D) :
    (∀ h : CameronMartinSpace Γ,
      h ∈ (collarSpan hL Γ hsum r.collarPatch D)ᗮ ↔
        ∀ x ∈ r.collars, (fld (lt_trans (by norm_num) hp) hb hsc hL Γ h).val.toFun x = 0) ∧
    (∀ c ∈ r.components,
      intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior ≤
        (collarSpan hL Γ hsum r.collarPatch D)ᗮ) ∧
    (∀ c ∈ r.components, ∀ d ∈ r.components, c ≠ d →
      intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior ≤
        (intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM d.interior)ᗮ) ∧
    (∀ h ∈ (collarSpan hL Γ hsum r.collarPatch D)ᗮ,
      (∀ c ∈ r.components, h ∈ (intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior)ᗮ) →
        ∀ x ∈ r.interior,
          (fld (lt_trans (by norm_num) hp) hb hsc hL Γ h).val.toFun x = 0) := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hA0 : ∀ h : CameronMartinSpace Γ,
      h ∈ (collarSpan hL Γ hsum r.collarPatch D)ᗮ ↔
        ∀ x ∈ r.collars, (fld hp0 hb hsc hL Γ h).val.toFun x = 0 := fun h =>
    mem_collarSpan_orth_iff hp hb hsc hL Γ hsum hcenter r.collarPatch D hDd h
  have hmemH := fun (c : RationalCollaredInterval) (h : CameronMartinSpace Γ) =>
    mem_H_iff hp hb hsc hL Γ hΓ hCM hsum c h
  -- (A1)
  have hA1 : ∀ c ∈ r.components,
      intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior ≤
        (collarSpan hL Γ hsum r.collarPatch D)ᗮ := by
    intro c hc h hh
    rw [hA0]
    intro x hx
    obtain ⟨d, hd', hxd⟩ := Set.mem_iUnion₂.mp hx
    exact (hmemH c h).1 hh x (collar_not_mem_periodized_Icc hL r hcell hc hd' hxd)
  -- cover data for the component `c`
  have hcov : ∀ c : RationalCollaredInterval,
      IsOpen (periodized L c.padded) ∧
      IsOpen (periodized L (Set.Icc (c.left : ℝ) c.right))ᶜ ∧
      (∀ x, x ∈ periodized L c.padded ∨ x ∈ (periodized L (Set.Icc (c.left : ℝ) c.right))ᶜ) ∧
      (∀ x, x + L ∈ periodized L c.padded ↔ x ∈ periodized L c.padded) := by
    intro c
    refine ⟨isOpen_periodized L isOpen_Ioo,
      (isClosed_periodized_Icc hL _ _).isOpen_compl, fun x => ?_, periodized_add L _⟩
    by_cases hx : x ∈ periodized L (Set.Icc (c.left : ℝ) c.right)
    · exact Or.inl (periodized_mono L (Icc_subset_padded c) hx)
    · exact Or.inr hx
  refine ⟨hA0, hA1, ?_, ?_⟩
  · -- (A2)
    intro c hc d hd' hcd g hg
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hgv := (hmemH c g).1 hg
    have huv := (hmemH d u).1 hu
    have hdisj : ∀ x, x ∈ periodized L (Set.Icc (c.left : ℝ) c.right) →
        x ∈ periodized L (Set.Icc (d.left : ℝ) d.right) → False := fun x h1 h2 =>
      not_mem_both_periodized hL
        ((Icc_subset_padded c).trans (padded_subset_cell r hcell hc))
        ((Icc_subset_padded d).trans (padded_subset_cell r hcell hd'))
        (Set.disjoint_of_subset (Icc_subset_padded c) (Icc_subset_padded d)
          (r.disjoint_padded c hc d hd' hcd)) x h1 h2
    exact inner_eq_zero_of_cover (lt_trans (by norm_num) hp) hb hsc hL hd u g
      (U₁ := (periodized L (Set.Icc (c.left : ℝ) c.right))ᶜ)
      (U₂ := (periodized L (Set.Icc (d.left : ℝ) d.right))ᶜ)
      (isClosed_periodized_Icc hL _ _).isOpen_compl (isClosed_periodized_Icc hL _ _).isOpen_compl
      (fun x => by
        by_cases hx : x ∈ periodized L (Set.Icc (c.left : ℝ) c.right)
        · exact Or.inr (fun hx' => hdisj x hx hx')
        · exact Or.inl hx)
      (fun x hx => hgv x hx) (fun x hx => huv x hx)
  · -- (A3)
    intro h hh hperp x hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
    have hcoll := (hA0 h).1 hh
    obtain ⟨hO1, hO2, hcover, hper⟩ := hcov c
    have hf0 : ∀ y, y ∈ periodized L c.padded →
        y ∈ (periodized L (Set.Icc (c.left : ℝ) c.right))ᶜ →
        (fld hp0 hb hsc hL Γ h).val.toFun y = 0 := by
      intro y hy1 hy2
      obtain ⟨k, hk⟩ := hy1
      have hk' : y - (k : ℝ) * L ∈ c.collars := by
        apply padded_diff_Icc_subset_collars
        refine ⟨hk, fun hI => hy2 ⟨k, hI⟩⟩
      have hv := hcoll _ (Set.mem_iUnion₂.mpr ⟨c, hc, hk'⟩)
      rw [← (fld hp0 hb hsc hL Γ h).property.sub_int_mul_eq k]
      exact hv
    obtain ⟨q, hq⟩ := exists_piece_vector hp0 hb hsc hL hd h hO1 hO2 hcover hper hf0
    have hqH : q ∈ intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior := by
      rw [hmemH]
      intro y hy
      rw [hq y]
      have hy2 : y ∈ (periodized L (Set.Icc (c.left : ℝ) c.right))ᶜ := hy
      by_cases hy1 : y ∈ periodized L c.padded
      · rw [Set.indicator_of_mem hy1]; exact hf0 y hy1 hy2
      · rw [Set.indicator_of_notMem hy1]
    have hqv : ∀ y ∈ (periodized L (Set.Icc (c.left : ℝ) c.right))ᶜ,
        (fld hp0 hb hsc hL Γ q).val.toFun y = 0 := (hmemH c q).1 hqH
    have hrest : ∀ y ∈ periodized L c.padded,
        (fld hp0 hb hsc hL Γ (h - q)).val.toFun y = 0 := by
      intro y hy
      rw [fld_sub hp0 hb hsc hL h q y, hq y, Set.indicator_of_mem hy, sub_self]
    have horth : inner ℝ (h - q) q = 0 :=
      inner_eq_zero_of_cover hp0 hb hsc hL hd (h - q) q hO2 hO1
        (fun y => (hcover y).symm) hqv hrest
    have hhq : inner ℝ q h = 0 := (Submodule.mem_orthogonal _ _).1 (hperp c hc) q hqH
    have hqq : inner ℝ q q = 0 := by
      have h1 : inner ℝ (h - q) q = inner ℝ h q - inner ℝ q q := inner_sub_left h q q
      have h2 : inner ℝ h q = inner ℝ q h := real_inner_comm q h
      linarith
    have hq0 : q = 0 := inner_self_eq_zero.mp hqq
    have hxU : x ∈ periodized L c.padded :=
      subset_periodized L _ (Icc_subset_padded c (by
        have := hxc
        simp only [RationalCollaredInterval.interior, Set.mem_Ioo] at this
        exact ⟨this.1.le, this.2.le⟩))
    have := hq x
    rw [Set.indicator_of_mem hxU, hq0, fld_zero hp0 hb hsc hL] at this
    exact this.symm

end Main

section Concrete

open NlsGge.Thermodynamic.HSACarrierProbe NlsGge.Specification

/-- Collar Markov decomposition for the actual physical circle Gaussian: for the realization
`(Γ, K, hΓ, hG, hCM)` of `physicalGaussianLaw_cameronMartin` at `s = 1`, and every dense set `D`
of the open collar patch, with `V` the closed span of the collar-evaluation representers and
`H_c` the intrinsic supported Hilbert spaces of the components:
`Vᗮ` is the set of Cameron--Martin vectors whose field vanishes on the collars; each `H_c` lies in
`Vᗮ`; distinct `H_c` are orthogonal; and every vector of `Vᗮ` orthogonal to all `H_c` vanishes on
the interior. -/
theorem collar_markov_decomposition
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (r : CollaredRegion) (L : ℝ) (hL : 0 < L) (hcell : PatchInCell r.paddedPatch L) :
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
        (∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0) ∧
        ∃ hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
            physicalSobolevWeight L m n / evenSeries sc (physicalFrequency L n)),
        ∀ (D : Set ↥((r.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ)), Dense D →
          (∀ h : CameronMartinSpace Γ,
            h ∈ (collarSpan hL Γ hsum r.collarPatch D)ᗮ ↔
              ∀ x ∈ r.collars, (hilbertSmooth (lt_trans (by norm_num) hp) hb hsc 1 hL
                (cameronMartinInclusion Γ h)).val.toFun x = 0) ∧
          (∀ c ∈ r.components,
            intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior ≤
              (collarSpan hL Γ hsum r.collarPatch D)ᗮ) ∧
          (∀ c ∈ r.components, ∀ d ∈ r.components, c ≠ d →
            intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior ≤
              (intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM d.interior)ᗮ) ∧
          (∀ h ∈ (collarSpan hL Γ hsum r.collarPatch D)ᗮ,
            (∀ c ∈ r.components,
              h ∈ (intrinsicSupportedHilbert hp hb hsc hL Γ hΓ hCM c.interior)ᗮ) →
            ∀ x ∈ r.interior, (hilbertSmooth (lt_trans (by norm_num) hp) hb hsc 1 hL
              (cameronMartinInclusion Γ h)).val.toFun x = 0) := by
  obtain ⟨hS, Γ, K0, hprob, hK0, hmap0, hsample0, hΓ, hG, h0, h1, h2, h3⟩ :=
    physicalGaussianLaw_cameronMartin p b hp hb sc hsc L hL 1 (by norm_num)
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := hS
  letI : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
    (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ := hG
  have hCM : ∀ h : CameronMartinSpace Γ,
      Summable (fun n : ℤ => evenSeries sc (physicalFrequency L n) *
        ‖cmPhysicalCoefficients (evenSeries sc) L 1 (cameronMartinInclusion Γ h) n‖ ^ 2) :=
    fun h => (h2 h).1
  obtain ⟨-, hsum, -⟩ := gaussian_support p b hp hb sc hsc L hL 1 (by norm_num)
  have hd : CMData (evenSeries sc) L Γ :=
    ⟨fun h => (h2 h).1, fun h => (h2 h).2.1, fun h => (h2 h).2.2, h3⟩
  refine ⟨hS, Γ, K0, hprob, hK0, hmap0, hsample0, hΓ, hG, hCM, h0, hsum, ?_⟩
  intro D hDd
  exact collar_markov_decomposition_generic hp hb hsc hL Γ hΓ hCM hsum h0 hd r hcell D hDd

end Concrete

end NlsGge.Specification.SP03

