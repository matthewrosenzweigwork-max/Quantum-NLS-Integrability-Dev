import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishPeriodic
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishCircle
import NlsGge.InfiniteVolume.Fields.LocalSpacesPolishHelpers

/-!
# ST-06 (static block), O2: the range of `localEmbedding` is the closed set of compatible arrays

Generic in a `PositiveWeight w` and a cutoff system.  Two explicit interface hypotheses, both of which are
instances of the approved statements ST-07 (convex Sobolev weights) and ST-08 (logarithmic weights):

* `PeriodicRealization sys w`: every coefficient vector of the circle of length `T_m` is the orthonormal
  Fourier coefficient vector of a smooth `T_m`-periodic field (convex weights: `convexFieldOfCoeffs`,
  proved in `Weighted.lean`; logarithmic weights: `logPeriodicRealization`, from domination of the
  Sobolev weight by the logarithmic one, proved in `LocalSpacesWeightedPolishLog.lean`);
* `CutoffMultiplier sys w A`: continuous linear maps `A m : X_{w,T_{m+1}} → X_{w,T_m}` that, on the
  coefficients of any smooth `T_{m+1}`-periodic field `f`, return the cell Fourier coefficients of
  `ζ_m f` (ST-07 clause 1 / ST-08 multiplier clause with `χ = ζ_m`, `L = T_{m+1}`, `T = T_m`, `h = 0`).

Neither is a claim about `LocalSpace` itself.  Conclusions: `localEmbedding_range_eq_compatible`,
`localEmbedding_isClosedEmbedding`, and `localSpace_polishSpace`.
-/

set_option autoImplicit false
open scoped ENNReal ContDiff Topology

namespace NlsGge.InfiniteVolume

open NlsGge.InfiniteVolume.Analysis

section Generic

variable {σ : ℝ} (sys : GevreyCutoffSystem σ) (w : PositiveWeight)

/-- Every coefficient vector on each cutoff circle is the Fourier coefficient vector of a smooth
periodic field. -/
def PeriodicRealization : Prop :=
  ∀ (m : ℕ) (c : WeightedCircle w (sys.T m)), ∃ f : ℝ → ℂ,
    ContDiff ℝ ∞ f ∧ Function.Periodic f (sys.T m) ∧
      ∀ n : ℤ, periodicFourierCoeff (sys.T m) f n = (c : ℤ → ℂ) n

/-- The adjacent-cutoff multiplier maps `A m` read on the coefficients of smooth periodic fields. -/
def CutoffMultiplier
    (A : ∀ m : ℕ, WeightedCircle w (sys.T (m + 1)) →L[ℂ] WeightedCircle w (sys.T m)) : Prop :=
  ∀ (m : ℕ) (f : ℝ → ℂ), ContDiff ℝ ∞ f → Function.Periodic f (sys.T (m + 1)) →
    ∀ c : WeightedCircle w (sys.T (m + 1)),
      (∀ n : ℤ, (c : ℤ → ℂ) n = periodicFourierCoeff (sys.T (m + 1)) f n) →
      ∀ n : ℤ, ((A m c : WeightedCircle w (sys.T m)) : ℤ → ℂ) n =
        cellFourierCoeff (sys.T m) (cutoffLocalization sys m f) n

lemma cutoffLocalization_tsupport_subset {σ : ℝ} (sys : GevreyCutoffSystem σ) (m : ℕ)
    (u : ℝ → ℂ) : tsupport (cutoffLocalization sys m u) ⊆ tsupport (sys.ζ m) :=
  (tsupport_mul_subset_left).trans
    (tsupport_comp_subset (g := fun r : ℝ => (r : ℂ)) (by simp) (sys.ζ m))

lemma tsupport_zeta_subset_one {σ : ℝ} (sys : GevreyCutoffSystem σ) (m : ℕ) {t : ℝ}
    (ht : t ∈ tsupport (sys.ζ m)) : sys.ζ (m + 1) t = 1 := by
  obtain ⟨V, hV, hV1⟩ := sys.nested m
  exact hV1 t (subset_of_mem_nhdsSet hV ht)

lemma mem_cell_of_zeta_ne_zero {σ : ℝ} (sys : GevreyCutoffSystem σ) (m : ℕ) {t : ℝ}
    (ht : sys.ζ m t ≠ 0) :
    ∃ c : ℝ, tsupport (sys.ζ m) ⊆ Set.Ioo c (c + sys.T m) ∧ t ∈ Set.Ioo c (c + sys.T m) := by
  obtain ⟨c, hc⟩ := sys.cell m
  exact ⟨c, hc, hc (subset_tsupport _ ht)⟩

/-- Fields of the local space: continuity of the localizations. -/
lemma cutoffLocalization_continuous' {σ : ℝ} (sys : GevreyCutoffSystem σ) (m : ℕ) {f : ℝ → ℂ}
    (hf : Continuous f) : Continuous (cutoffLocalization sys m f) :=
  (Complex.continuous_ofReal.comp (sys.smooth m).continuous).mul hf

/-- Forward inclusion: the coordinates of a local field are compatible. -/
theorem localCoords_compatible (hreal : PeriodicRealization sys w)
    (A : ∀ m : ℕ, WeightedCircle w (sys.T (m + 1)) →L[ℂ] WeightedCircle w (sys.T m))
    (hA : CutoffMultiplier sys w A) (u : LocalSpace sys w) :
    cutoffArrayCompatible (fun m => (A m : WeightedCircle w (sys.T (m + 1)) →
      WeightedCircle w (sys.T m))) (localEmbedding sys w u) := by
  intro m
  apply Subtype.ext
  funext n
  obtain ⟨f, hf1, hf2, hf3⟩ := hreal (m + 1) (localCoords sys w u (m + 1))
  have hucont : Continuous u.1.toFun := (SmoothField.contDiff_toFun u.1).continuous
  have hgcont : Continuous (cutoffLocalization sys (m + 1) u.1.toFun) :=
    cutoffLocalization_continuous' sys (m + 1) hucont
  obtain ⟨c', hc'⟩ := sys.cell (m + 1)
  have hsupp : tsupport (cutoffLocalization sys (m + 1) u.1.toFun) ⊆ Set.Ioo c' (c' + sys.T (m + 1)) :=
    (cutoffLocalization_tsupport_subset sys (m + 1) _).trans hc'
  have heq := periodic_eq_cell_of_coeff (sys.T_pos (m + 1)) f _ hf1.continuous hf2 hgcont hsupp
    (fun n => by rw [hf3 n]; rfl)
  have hmul := hA m f hf1 hf2 (localCoords sys w u (m + 1)) (fun n => (hf3 n).symm) n
  have hfun : cutoffLocalization sys m f = cutoffLocalization sys m u.1.toFun := by
    funext t
    by_cases ht : sys.ζ m t = 0
    · simp [cutoffLocalization, ht]
    · have htm : t ∈ tsupport (sys.ζ m) := subset_tsupport _ ht
      have h1 := tsupport_zeta_subset_one sys m htm
      have htc : t ∈ Set.Ioo c' (c' + sys.T (m + 1)) := by
        refine hc' ?_
        exact subset_tsupport _ (Function.mem_support.mpr (by rw [h1]; exact one_ne_zero))
      have := heq t htc
      simp only [cutoffLocalization] at this ⊢
      rw [this, h1]; simp
  rw [hfun] at hmul
  change cellFourierCoeff (sys.T m) (cutoffLocalization sys m u.1.toFun) n =
    ((A m (localCoords sys w u (m + 1)) : WeightedCircle w (sys.T m)) : ℤ → ℂ) n
  rw [hmul]

/-- Backward inclusion: every compatible array comes from a local field. -/
theorem exists_localSpace_of_compatible (hreal : PeriodicRealization sys w)
    (A : ∀ m : ℕ, WeightedCircle w (sys.T (m + 1)) →L[ℂ] WeightedCircle w (sys.T m))
    (hA : CutoffMultiplier sys w A) (x : ∀ m, WeightedCircle w (sys.T m))
    (hx : cutoffArrayCompatible (fun m => (A m : WeightedCircle w (sys.T (m + 1)) →
      WeightedCircle w (sys.T m))) x) :
    ∃ u : LocalSpace sys w, localEmbedding sys w u = x := by
  choose f hf1 hf2 hf3 using fun m => hreal m (x m)
  -- Step A: `f m = ζ_m f (m+1)` on the support cell of `ζ_m`.
  have hstep : ∀ (m : ℕ) (t : ℝ), sys.ζ m t ≠ 0 → f m t = (sys.ζ m t : ℂ) * f (m + 1) t := by
    intro m t ht
    obtain ⟨c, hc, htc⟩ := mem_cell_of_zeta_ne_zero sys m ht
    have hgcont := cutoffLocalization_continuous' sys m (hf1 (m + 1)).continuous
    have hsupp : tsupport (cutoffLocalization sys m (f (m + 1))) ⊆ Set.Ioo c (c + sys.T m) :=
      (cutoffLocalization_tsupport_subset sys m _).trans hc
    have hmul := hA m (f (m + 1)) (hf1 (m + 1)) (hf2 (m + 1)) (x (m + 1))
      (fun n => (hf3 (m + 1) n).symm)
    have heq := periodic_eq_cell_of_coeff (sys.T_pos m) (f m) _ (hf1 m).continuous (hf2 m) hgcont
      hsupp (fun n => by rw [hf3 m n, hx m]; exact hmul n) t htc
    exact heq
  -- Step B: consistency on balls.
  have hball : ∀ (m : ℕ) (t : ℝ), |t| ≤ m → f m t = f (m + 1) t := by
    intro m t ht
    have h1 := sys.eq_one m t ht
    rw [hstep m t (by rw [h1]; exact one_ne_zero), h1]; simp
  have hball' : ∀ (m : ℕ) (t : ℝ), |t| ≤ m → ∀ k, m ≤ k → f m t = f k t := by
    intro m t ht k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [ih, hball k t (ht.trans (by exact_mod_cast hk))]
  -- the glued field
  let u : ℝ → ℂ := fun t => f ⌈|t|⌉₊ t
  have hu : ∀ (t : ℝ) (k : ℕ), |t| ≤ k → u t = f k t := by
    intro t k hk
    exact hball' _ t (Nat.le_ceil _) k (Nat.ceil_le.mpr hk)
  have hucd : ContDiff ℝ ∞ u := by
    rw [contDiff_iff_contDiffAt]
    intro t0
    have hev : u =ᶠ[nhds t0] f (⌈|t0|⌉₊ + 1) := by
      have hopen : IsOpen {t : ℝ | |t| < (⌈|t0|⌉₊ + 1 : ℕ)} :=
        isOpen_lt (continuous_abs) continuous_const
      have hmem : t0 ∈ {t : ℝ | |t| < (⌈|t0|⌉₊ + 1 : ℕ)} := by
        simp only [Set.mem_setOf_eq]
        push_cast
        linarith [Nat.le_ceil |t0|]
      filter_upwards [hopen.mem_nhds hmem] with t ht
      exact hu t _ (le_of_lt ht)
    exact ((hf1 _).contDiffAt).congr_of_eventuallyEq hev
  let ũ : SmoothLocal :=
    ⟨u, hucd.contDiffOn, fun x hx => absurd (by simp) hx⟩
  -- Step D: along a cutoff chain
  have hchain : ∀ (m : ℕ) (t : ℝ), t ∈ tsupport (sys.ζ m) → ∀ j, m + 1 ≤ j →
      sys.ζ j t = 1 ∧ f (m + 1) t = f j t := by
    intro m t ht j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨tsupport_zeta_subset_one sys m ht, rfl⟩
    | succ j hj ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨tsupport_zeta_subset_one sys j (subset_tsupport _ (Function.mem_support.mpr (by rw [h1]; exact one_ne_zero))), ?_⟩
      rw [h2, hstep j t (by rw [h1]; exact one_ne_zero), h1]; simp
  -- Step E: `ζ_m u = ζ_m f (m+1)`
  have hloc : ∀ m : ℕ, cutoffLocalization sys m ũ.toFun = cutoffLocalization sys m (f (m + 1)) := by
    intro m
    funext t
    by_cases ht : sys.ζ m t = 0
    · simp [cutoffLocalization, ht]
    · have htm : t ∈ tsupport (sys.ζ m) := subset_tsupport _ ht
      obtain ⟨_, h2⟩ := hchain m t htm (max ⌈|t|⌉₊ (m + 1)) (le_max_right _ _)
      have h3 : u t = f (max ⌈|t|⌉₊ (m + 1)) t :=
        hu t _ ((Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _))
      simp only [cutoffLocalization]
      show (sys.ζ m t : ℂ) * u t = _
      rw [h3, ← h2]
  have hcoef : ∀ (m : ℕ) (n : ℤ), cellFourierCoeff (sys.T m) (cutoffLocalization sys m ũ.toFun) n =
      ((x m : WeightedCircle w (sys.T m)) : ℤ → ℂ) n := by
    intro m n
    rw [hloc m]
    have hmul := hA m (f (m + 1)) (hf1 (m + 1)) (hf2 (m + 1)) (x (m + 1))
      (fun n => (hf3 (m + 1) n).symm) n
    rw [← hmul, hx m]
  have hfin : ∀ m, localNormSq sys w m ũ < ⊤ := by
    intro m
    unfold localNormSq cellWeightedNormSq
    have : cellFourierCoeff (sys.T m) (cutoffLocalization sys m ũ.toFun) =
        ((x m : WeightedCircle w (sys.T m)) : ℤ → ℂ) := funext (hcoef m)
    rw [this, coeffNormSq_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨ũ, hfin⟩, ?_⟩
  funext m
  apply Subtype.ext
  funext n
  exact hcoef m n

/-- The range of the product embedding is exactly the set of compatible arrays. -/
theorem localEmbedding_range_eq_compatible (hreal : PeriodicRealization sys w)
    (A : ∀ m : ℕ, WeightedCircle w (sys.T (m + 1)) →L[ℂ] WeightedCircle w (sys.T m))
    (hA : CutoffMultiplier sys w A) :
    Set.range (localEmbedding sys w) = {x | cutoffArrayCompatible (fun m =>
      (A m : WeightedCircle w (sys.T (m + 1)) → WeightedCircle w (sys.T m))) x} := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact localCoords_compatible sys w hreal A hA u
  · intro hx
    obtain ⟨u, hu⟩ := exists_localSpace_of_compatible sys w hreal A hA x hx
    exact ⟨u, hu⟩

/-- The product embedding of the local space is a closed embedding (conditional on the explicit
realization and multiplier interfaces). -/
theorem localEmbedding_isClosedEmbedding (hreal : PeriodicRealization sys w)
    (A : ∀ m : ℕ, WeightedCircle w (sys.T (m + 1)) →L[ℂ] WeightedCircle w (sys.T m))
    (hA : CutoffMultiplier sys w A) :
    Topology.IsClosedEmbedding (localEmbedding sys w) := by
  refine ⟨⟨localCoords_isInducing sys w, localEmbedding_injective sys w⟩, ?_⟩
  rw [localEmbedding_range_eq_compatible sys w hreal A hA]
  exact isClosed_cutoffArrayCompatible _ (fun m => (A m).continuous)

/-- Polishness of the local weighted space (conditional on the explicit realization and multiplier
interfaces, which are instances of ST-07/ST-08). -/
theorem localSpace_polishSpace (hreal : PeriodicRealization sys w)
    (A : ∀ m : ℕ, WeightedCircle w (sys.T (m + 1)) →L[ℂ] WeightedCircle w (sys.T m))
    (hA : CutoffMultiplier sys w A) : PolishSpace (LocalSpace sys w) :=
  (localEmbedding_isClosedEmbedding sys w hreal A hA).polishSpace

end Generic

end NlsGge.InfiniteVolume
