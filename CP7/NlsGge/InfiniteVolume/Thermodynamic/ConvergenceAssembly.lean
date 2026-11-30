import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import NlsGge.Signed.IdentificationUniqueness
import NlsGge.InfiniteVolume.Fields.LocalSpacesPolishHelpers
import NlsGge.Probability.UniqueWeakLimit

/-!
# ST-02 supporting assembly, NLS round 59

Conditional helpers only; no ST-02 producer or specification-class surrogate.
The fixed-period helper takes the ENTIRE approved FP-01 Prop verbatim. Generic
compact-containment and weak-limit helpers below are mathematical glue, not
claims that the currently unstated ST-01/SP-06/SP-02 Lean contracts exist.
No canonical measure is defined or selected globally from an unproved statement.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open scoped ENNReal ContDiff
namespace NlsGge.Thermodynamic.ST02Assembly

/-- Convert the complete FP-01 output into ST-02's dependent probability
family. All other FP-01 clauses remain in the hypothesis, without weakening it. -/
theorem fixed_period_family_of_FP01
    (hFP01 :
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β) (L : ℝ) (hL : 0 < L),
      -- every finite Fourier normalizer is a genuine positive finite number
      (∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N),
        ∀ N : ℕ, 0 < fourierPartition β L N (hE N) ∧ fourierPartition β L N (hE N) < ⊤) ∧
      -- every finite-gap (active set Λ) normalizer is a genuine positive finite number
      (∀ Λ : Finset ℤ, ∃ hE : FiniteGap.FiniteGapEnergySummable β L hL Λ,
        0 < FiniteGap.finiteGapPartition β L hL Λ hE ∧ FiniteGap.finiteGapPartition β L hL Λ hE < ⊤) ∧
      -- one Borel probability μ_{W,L} on smooth fields: the Sobolev weak limit of the Fourier laws, unique
      (∃! μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧ IsFourierCanonicalLimit β L hL μ) ∧
      (∀ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ → IsFourierCanonicalLimit β L hL μ →
        -- every increasing finite-gap exhaustion: positive finite normalizers and Sobolev weak convergence to μ
        (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k : ℕ, n ∈ Λs k) →
          ∃ (hE : ∀ k : ℕ, FiniteGap.FiniteGapEnergySummable β L hL (Λs k))
            (hpos : ∀ k : ℕ, 0 < FiniteGap.finiteGapPartition β L hL (Λs k) (hE k))
            (hfin : ∀ k : ℕ, FiniteGap.finiteGapPartition β L hL (Λs k) (hE k) < ⊤),
            ∀ m : ℕ, 1 ≤ m → ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
              Tendsto (fun k : ℕ => ∫ u, G (physicalSobolevEmbedding L hL m u)
                  ∂(FiniteGap.finiteGapLaw β L hL (Λs k) (hE k) (hpos k) (hfin k)))
                atTop (𝓝 (∫ u, G (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
        -- weak convergence in the physical weighted space X_{S,s,L} = WeightedCircle (convexSobolevWeight … S s) L of DEF-WEIGHTED,
        -- for EACH convexifying reference S = W + a₀ + a₂ r² of β and each 1/2 < s < 1 - 1/p; laws on smooth fields are carried by X
        -- through its measurable field realization `smoothFromCoefficients` (same μ, same finite-gap laws)
        (∀ (a₀ a₂ : ℝ) (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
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
                  Tendsto (fun k : ℕ => ∫ x, G x ∂(ν' k)) atTop (𝓝 (∫ x, G x ∂ν)))) ∧
        -- likelihood representation for each convexifying reference S = W + a₀ + a₂ r²
        (∀ (a₀ a₂ : ℝ) (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)),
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
                (fun u => ENNReal.ofReal (f u)))) )
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) :
    (∀ L : {L : ℝ // 0 < L},
      ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
        IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
    (∃ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      ∀ L, IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) := by
  have hfixed : ∀ L : {L : ℝ // 0 < L},
      ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
        IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val)) := by
    intro L
    obtain ⟨μ, hμ, huniq⟩ := (hFP01 p b hp hb β hβ L.val L.property).2.2.1
    refine ⟨⟨μ, hμ.1⟩, hμ.2, ?_⟩
    intro ν hν
    apply Subtype.ext
    exact huniq (ν : Measure (SmoothPeriodic L.val)) ⟨ν.2, hν⟩
  exact ⟨hfixed, Classical.axiomOfChoice fun L => (hfixed L).exists⟩

/-- Actual periodic inclusion, with measurability and integrability established
before the image integral identity. No whole-line exterior identity is used. -/
theorem periodic_image_test (L : ℝ) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (f : BoundedContinuousFunction SmoothLocal ℝ) :
    Measurable (fun u : SmoothPeriodic L => u.val) ∧
    Integrable (fun u : SmoothPeriodic L => f u.val) (ν : Measure (SmoothPeriodic L)) ∧
    (∫ u : SmoothLocal, f u ∂((ν : Measure (SmoothPeriodic L)).map Subtype.val)) = ∫ u : SmoothPeriodic L, f u.val ∂(ν : Measure (SmoothPeriodic L)) := by
  have hm : Measurable (fun u : SmoothPeriodic L => u.val) := measurable_subtype_coe
  have hi : Integrable (fun u : SmoothPeriodic L => f u.val)
      (ν : Measure (SmoothPeriodic L)) :=
    (f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩).integrable _
  refine ⟨hm, hi, ?_⟩
  let : IsProbabilityMeasure (ν : Measure (SmoothPeriodic L)) := ν.2
  let : IsProbabilityMeasure ((ν : Measure (SmoothPeriodic L)).map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact integral_map hm.aemeasurable (f.integrable _).aestronglyMeasurable

/-- Certified PB-12 applied to smooth probabilities. The compact-containment
bound is explicit generic input, NOT an unreviewed replacement for ST-01. -/
theorem smooth_subsequence_of_compact_containment
    (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set SmoothLocal,
      IsCompact K ∧ ∀ n, 1 - ε ≤ (ν n : Measure SmoothLocal) K) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure SmoothLocal), StrictMono φ ∧
      Tendsto (ν ∘ φ) atTop (𝓝 μ) := by
  let : PolishSpace SmoothLocal := NlsGge.InfiniteVolume.instPolishSpaceSmoothLocal
  obtain ⟨⟨φ, μ, hφ, hμ, hweak⟩, -⟩ :=
    NlsGge.InfiniteVolume.Probability.exists_tight_subsequence
      (fun n => (ν n : Measure SmoothLocal)) htight
  exact ⟨φ, ⟨μ, hμ⟩, hφ,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hweak⟩

/-- Height truncation weak passage for any continuous nonnegative functional.
All real integrals used here are of bounded continuous functions. The final
unbounded expectation remains extended and is obtained by monotone convergence. -/
theorem lintegral_le_of_weak_truncation_bounds
    (ν : ℕ → ProbabilityMeasure SmoothLocal) (μ : ProbabilityMeasure SmoothLocal)
    (hweak : Tendsto ν atTop (𝓝 μ)) (g : SmoothLocal → ℝ)
    (hg : Continuous g) (hg0 : ∀ u, 0 ≤ g u) (C : ℝ)
    (hbound : ∀ R : ℕ, ∀ᶠ n in atTop,
      (∫ u, min (g u) R ∂(ν n : Measure SmoothLocal)) ≤ C) :
    (∫⁻ u, ENNReal.ofReal (g u) ∂(μ : Measure SmoothLocal)) ≤ ENNReal.ofReal C := by
  let cap : ℕ → BoundedContinuousFunction SmoothLocal ℝ := fun R =>
    BoundedContinuousFunction.mkOfBound ⟨fun u => min (g u) R, hg.min continuous_const⟩ R (by
      intro u v
      change dist (min (g u) R) (min (g v) R) ≤ R
      rw [Real.dist_eq, abs_le]
      have hu0 := le_min (hg0 u) (Nat.cast_nonneg R)
      have hv0 := le_min (hg0 v) (Nat.cast_nonneg R)
      have huR := min_le_right (g u) (R : ℝ)
      have hvR := min_le_right (g v) (R : ℝ)
      constructor <;> linarith only [hu0, hv0, huR, hvR])
  have hcap (R : ℕ) : (∫ u, cap R u ∂(μ : Measure SmoothLocal)) ≤ C :=
    le_of_tendsto ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) (cap R))
      (hbound R)
  have hsup (u : SmoothLocal) : ENNReal.ofReal (g u) =
      ⨆ R : ℕ, ENNReal.ofReal (cap R u) := by
    refine le_antisymm ?_ (iSup_le fun R => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨R, hR⟩ := exists_nat_ge (g u)
    exact le_iSup_of_le R (by change _ ≤ ENNReal.ofReal (min (g u) R); rw [min_eq_left hR])
  simp_rw [hsup]
  rw [lintegral_iSup (fun R => (cap R).continuous.measurable.ennreal_ofReal) (by
    intro R S hRS u
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hRS)))]
  refine iSup_le fun R => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((cap R).integrable _)
    (Eventually.of_forall fun u => le_min (hg0 u) (Nat.cast_nonneg R))]
  exact ENNReal.ofReal_le_ofReal (hcap R)

/-- The second, charge-cutoff monotone limit. The SAME finite bound C is
outside the integer-cell and cutoff quantifiers. No real tsum is used. -/
theorem expected_iSup_cell_le
    (μ : Measure SmoothLocal) (F : ℤ → ℕ → SmoothLocal → ℝ≥0∞)
    (hF : ∀ n K, Measurable (F n K))
    (hmono : ∀ n, Monotone (F n)) (C : ℝ≥0∞)
    (hbound : ∀ n K, (∫⁻ u, F n K u ∂μ) ≤ C) :
    ∀ n, (∫⁻ u, ⨆ K, F n K u ∂μ) ≤ C := by
  intro n
  rw [lintegral_iSup (hF n) (hmono n)]
  exact iSup_le (hbound n)

/-- Positive REAL periods have a countable cofinal basis. This is a
filter fact, with no restriction of the convergence conclusion to integers. -/
theorem positive_period_atTop_countably_generated :
    (atTop : Filter {L : ℝ // 0 < L}).IsCountablyGenerated := by
  have hb : (atTop : Filter {L : ℝ // 0 < L}).HasBasis (fun _ : ℕ => True)
      (fun n => {L : {L : ℝ // 0 < L} | (n : ℝ) + 1 ≤ L.val}) := by
    refine atTop_basis.to_hasBasis ?_ ?_
    · intro L _
      obtain ⟨n, hn⟩ := exists_nat_ge L.val
      refine ⟨n, trivial, ?_⟩
      intro K hK
      exact le_trans (le_trans hn (le_add_of_nonneg_right zero_le_one)) hK
    · intro n _
      exact ⟨⟨(n : ℝ) + 1, by positivity⟩, trivial, fun _ h => h⟩
  exact hb.isCountablyGenerated

/-- Generic full positive-real-period passage using certified PB-23. The two
hypotheses are raw compactness/identification obligations, NOT newly declared
ST-01 or SP-06/SP-02 Props. No physical ST-02 theorem is exported here. -/
theorem real_period_tendsto_of_tightness_of_cluster_eq
    (ν : {L : ℝ // 0 < L} → ProbabilityMeasure SmoothLocal)
    (μ : ProbabilityMeasure SmoothLocal)
    (htight : ∀ Lseq : ℕ → {L : ℝ // 0 < L}, Tendsto Lseq atTop atTop →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set SmoothLocal,
        IsCompact K ∧ ∀ n, 1 - ε ≤ (ν (Lseq n) : Measure SmoothLocal) K)
    (hcluster : ∀ (Lseq : ℕ → {L : ℝ // 0 < L}), Tendsto Lseq atTop atTop →
      ∀ ρ : ProbabilityMeasure SmoothLocal,
        Tendsto (ν ∘ Lseq) atTop (𝓝 ρ) → ρ = μ) :
    Tendsto ν atTop (𝓝 μ) := by
  let : PolishSpace SmoothLocal := NlsGge.InfiniteVolume.instPolishSpaceSmoothLocal
  let : (atTop : Filter {L : ℝ // 0 < L}).IsCountablyGenerated :=
    positive_period_atTop_countably_generated
  apply Filter.tendsto_of_seq_tendsto
  intro Lseq hLseq
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  apply NlsGge.Probability.weak_convergence_of_unique_subsequential_limit
    (fun n => (ν (Lseq n) : Measure SmoothLocal)) (htight Lseq hLseq) (μ : Measure SmoothLocal)
  intro φ ρ hφ hρ hweak
  have heq := hcluster (Lseq ∘ φ) (hLseq.comp hφ.tendsto_atTop) ⟨ρ, hρ⟩
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hweak)
  exact congrArg (fun q : ProbabilityMeasure SmoothLocal => (q : Measure SmoothLocal)) heq

/-- Characterized families coincide at EVERY positive real period. This uses
actual Fourier-limit uniqueness, not an assumed reference-law equality. Binding
a correction-specific construction to this characterization remains FP-07's job. -/
theorem characterized_families_eq (β : ℕ → ℝ)
    (ν₁ ν₂ : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (hν₁ : ∀ L, IsFourierCanonicalLimit β L.val L.property (ν₁ L : Measure (SmoothPeriodic L.val)))
    (hν₂ : ∀ L, IsFourierCanonicalLimit β L.val L.property (ν₂ L : Measure (SmoothPeriodic L.val))) :
    ν₁ = ν₂ := by
  funext L
  apply ProbabilityMeasure.toMeasure_injective
  exact @fourierCanonicalLimit_unique β L.val L.property
    (ν₁ L : Measure (SmoothPeriodic L.val)) (ν₂ L : Measure (SmoothPeriodic L.val))
    (ν₁ L).2 (ν₂ L).2 (hν₁ L) (hν₂ L)

/-- The uniqueness part of ST-02's family-universal limit cannot be vacuous:
a characterized family is supplied before comparing all bounded real tests. -/
theorem smooth_limit_unique_of_family
    (ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (μ₁ μ₂ : ProbabilityMeasure SmoothLocal)
    (h₁ : ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
      Tendsto (fun L => ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
        atTop (𝓝 (∫ u, f u ∂(μ₁ : Measure SmoothLocal))))
    (h₂ : ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
      Tendsto (fun L => ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
        atTop (𝓝 (∫ u, f u ∂(μ₂ : Measure SmoothLocal)))) : μ₁ = μ₂ := by
  let : PolishSpace SmoothLocal := NlsGge.InfiniteVolume.instPolishSpaceSmoothLocal
  let : IsProbabilityMeasure (μ₁ : Measure SmoothLocal) := μ₁.2
  let : IsProbabilityMeasure (μ₂ : Measure SmoothLocal) := μ₂.2
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure
    (μ := (μ₁ : Measure SmoothLocal)) (ν := (μ₂ : Measure SmoothLocal))
    (fun f => tendsto_nhds_unique (h₁ f) (h₂ f))

/-- Transfer a proved weak image limit for ONE characterized family to
ST-02's universal family/test clause. Actual fixed-period equality is used
before passing to the period limit. -/
theorem all_characterized_families_tendsto_of_one
    (β : ℕ → ℝ)
    (ν₀ : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (hν₀ : ∀ L, IsFourierCanonicalLimit β L.val L.property
      (ν₀ L : Measure (SmoothPeriodic L.val)))
    (μ : ProbabilityMeasure SmoothLocal)
    (hweak : Tendsto (fun L => (ν₀ L).map Subtype.val) atTop (𝓝 μ)) :
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L, IsFourierCanonicalLimit β L.val L.property
        (ν L : Measure (SmoothPeriodic L.val))) →
      ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
        Tendsto (fun L => ∫ u : SmoothPeriodic L.val, f u.val
          ∂(ν L : Measure (SmoothPeriodic L.val))) atTop
          (𝓝 (∫ u, f u ∂(μ : Measure SmoothLocal))) := by
  intro ν hν f
  have heq := characterized_families_eq β ν ν₀ hν hν₀
  subst ν
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f
  have hi (L : {L : ℝ // 0 < L}) :
      (∫ u, f u ∂((ν₀ L).map Subtype.val : Measure SmoothLocal)) =
        ∫ u : SmoothPeriodic L.val, f u.val ∂(ν₀ L : Measure (SmoothPeriodic L.val)) :=
    (periodic_image_test L.val (ν₀ L) f).2.2
  simpa only [hi] using h


/-- The source damping interval is nonempty under precisely p > 2. -/
theorem exists_damping_exponent (p : ℝ) (hp : 2 < p) :
    ∃ a : ℝ, p / 2 < a ∧ a < p - 1 := by
  exact ⟨(p / 2 + (p - 1)) / 2, by constructor <;> linarith only [hp]⟩

/-- Admissibility controls the ENTIRE absolute-coefficient energy at J=0,
with the SAME p,a,b. This pointwise comparison is valid even at infinity. -/
theorem absoluteEnergy_zero_le_of_admissible
    (p b : ℝ) (β : ℕ → ℝ) (hβ : IsAdmissible p b β) :
    ∃ B : ℝ, 0 < B ∧ ∀ (a : ℝ) (u : SmoothLocal) (x : ℝ),
      PositiveEnergy.absoluteEnergy β a 0 u x ≤
        ENNReal.ofReal B * PositiveEnergy.energy p a b u x := by
  obtain ⟨B, κ, R, hB, _hκ, _hR, hcoef, _hW⟩ := hβ
  refine ⟨B, hB, fun a u x => ?_⟩
  have hc (j : ℕ) : ENNReal.ofReal (|β j| / ((j : ℝ) + 1) ^ a) ≤
      ENNReal.ofReal B * PositiveEnergy.weight p a b j := by
    have hw : PositiveEnergy.weight p a b j =
        ENNReal.ofReal (factorialWeight p b j / ((j : ℝ) + 1) ^ a) := by
      unfold PositiveEnergy.weight factorialWeight
      rw [div_div]
    rw [hw, ← ENNReal.ofReal_mul hB.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      |β j| / ((j : ℝ) + 1) ^ a ≤
          (B * factorialWeight p b j) / ((j : ℝ) + 1) ^ a :=
        div_le_div_of_nonneg_right (hcoef j) (Real.rpow_nonneg (by positivity) _)
      _ = _ := mul_div_assoc B (factorialWeight p b j) _
  unfold PositiveEnergy.absoluteEnergy PositiveEnergy.energy
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  simp only [Nat.add_zero]
  exact (mul_le_mul_left (hc j) _).trans_eq (mul_assoc _ _ _)

/-- A completed-energy mean bound transfers to the absolute energy
with J=0, without measurability or integrability assumptions hidden in a real
integral. C remains outside the integer-cell quantifier. -/
theorem expected_absolute_cell_bound_of_admissible
    (p b : ℝ) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a : ℝ) (μ : Measure SmoothLocal) (C : ℝ≥0∞)
    (hC : ∀ n : ℤ,
      (∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        PositiveEnergy.energy p a b u x) ∂μ) ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℤ,
      (∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        PositiveEnergy.absoluteEnergy β a 0 u x) ∂μ) ≤ ENNReal.ofReal B * C := by
  obtain ⟨B, hB, hpoint⟩ := absoluteEnergy_zero_le_of_admissible p b β hβ
  refine ⟨B, hB, fun n => ?_⟩
  calc
    _ ≤ ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        ENNReal.ofReal B * PositiveEnergy.energy p a b u x) ∂μ :=
      lintegral_mono fun u => lintegral_mono fun x => hpoint a u x
    _ = ENNReal.ofReal B *
        (∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          PositiveEnergy.energy p a b u x) ∂μ) := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := mul_le_mul_right (hC n) _

end NlsGge.Thermodynamic.ST02Assembly
