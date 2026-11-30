import NlsGge.InfiniteVolume.Specification.ParameterMixtureComparison
import NlsGge.InfiniteVolume.Specification.GaussianShiftProductBounds

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
open NlsGge.Probability

noncomputable section
namespace NlsGge.Specification

/-- SP-08, against the admitted first-chaos Cameron–Martin space and probability-domain DEF-TV. -/
theorem gaussian_shift_mixture_modulus
    {ι : Type*}
    (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    (β : ι → Type*) [∀ i, MeasurableSpace (β i)] [∀ i, StandardBorelSpace (β i)]
    (E : ι → Type*) [∀ i, MeasurableSpace (E i)]
    (G : ∀ i, Measure (H i)) [∀ i, IsGaussian (G i)]
    (hcentered : ∀ i (L : StrongDual ℝ (H i)), ∫ x, L x ∂(G i) = 0)
    (T : ∀ i, H i → β i) (hT : ∀ i, Measurable (T i))
    (π : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (π i)]
    (h : ∀ i, E i → CameronMartinSpace (G i))
    (hh : ∀ i, @Measurable (E i) (CameronMartinSpace (G i)) _ (borel _) (h i))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ i,
      π i {e | M < ‖h i e‖} ≤ ENNReal.ofReal ε) :
    let R : ∀ i, ProbabilityMeasure (β i) := fun i => parameterMixture (G i) (π i)
      (fun p => T i (p.2 + cameronMartinInclusion (G i) (h i p.1)))
      (measurable_cameronMartin_observation (G i) (h i) (hh i) (T i) (hT i))
    let GT : ∀ i, ProbabilityMeasure (β i) := fun i => ⟨(G i).map (T i), inferInstance⟩
    let η : ℝ → ℝ≥0∞ := fun M => ⨆ i, π i {e | M < ‖h i e‖}
    (∃ ω : ℝ → ℝ, UniformMutualAC (fun i => (R i : Measure (β i)))
      (fun i => (GT i : Measure (β i))) ω) ∧
    (∀ M : ℝ, 0 ≤ M → ∀ (i : ι) (D : Set (β i)), MeasurableSet D →
      (R i : Measure (β i)) D ≤ η M + ENNReal.ofReal (Real.exp (M ^ 2 / 2)) * ((GT i : Measure (β i)) D) ^ (1 / 2 : ℝ)) ∧
    (∀ M₀ : ℝ, 0 ≤ M₀ → η M₀ ≤ 1 / 2 → ∀ (i : ι) (D : Set (β i)), MeasurableSet D →
      (GT i : Measure (β i)) D ≤ ENNReal.ofReal (Real.sqrt 2 * Real.exp (M₀ ^ 2 / 2)) * ((R i : Measure (β i)) D) ^ (1 / 2 : ℝ)) := by
  exact parameter_mixture_uniform_comparison H E β G π (fun i => (G i).map (T i))
    (fun i p => T i (p.2 + cameronMartinInclusion (G i) (h i p.1)))
    (fun i => measurable_cameronMartin_observation (G i) (h i) (hh i) (T i) (hT i))
    (fun i e => ‖h i e‖) (fun i => measurable_cameronMartin_norm (G i) (h i) (hh i))
    htight (fun M hM i e he D hD =>
      ⟨cameronMartin_observed_forward_bounded (G i) (hcentered i) (T i) (hT i) (h i e) hM he D hD,
       cameronMartin_observed_reverse_bounded (G i) (hcentered i) (T i) (hT i) (h i e) hM he D hD⟩)

/-- The same assertion for finite independent products, with the sum-of-squares CM norm. -/
theorem gaussian_shift_mixture_modulus_product
    {ι : Type*} (n : ℕ)
    (H : ι → Fin n → Type*) [∀ i j, NormedAddCommGroup (H i j)]
    [∀ i j, InnerProductSpace ℝ (H i j)] [∀ i j, CompleteSpace (H i j)]
    [∀ i j, SecondCountableTopology (H i j)]
    [∀ i j, MeasurableSpace (H i j)] [∀ i j, BorelSpace (H i j)]
    (β : ι → Type*) [∀ i, MeasurableSpace (β i)] [∀ i, StandardBorelSpace (β i)]
    (E : ι → Type*) [∀ i, MeasurableSpace (E i)]
    (G : ∀ i j, Measure (H i j)) [∀ i j, IsGaussian (G i j)]
    (hcentered : ∀ i j (L : StrongDual ℝ (H i j)), ∫ x, L x ∂(G i j) = 0)
    (T : ∀ i, (∀ j, H i j) → β i) (hT : ∀ i, Measurable (T i))
    (π : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (π i)]
    (h : ∀ i, E i → ∀ j, CameronMartinSpace (G i j))
    (hh : ∀ i j, @Measurable (E i) (CameronMartinSpace (G i j)) _ (borel _)
      (fun e => h i e j))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ i,
      π i {e | M < Real.sqrt (∑ j, cameronMartinNormSq (G i j) (h i e j))} ≤ ENNReal.ofReal ε) :
    let R : ∀ i, ProbabilityMeasure (β i) := fun i => parameterMixture (Measure.pi (G i)) (π i)
      (fun p => T i (fun j => p.2 j + cameronMartinInclusion (G i j) (h i p.1 j)))
      (hT i |>.comp (Measurable.of_eval fun j =>
        ((measurable_pi_apply j).comp measurable_snd).add
          ((measurable_cameronMartin_shift (G i j) (fun e => h i e j) (hh i j)).comp measurable_fst)))
    let GT : ∀ i, ProbabilityMeasure (β i) := fun i => ⟨(Measure.pi (G i)).map (T i), inferInstance⟩
    let η : ℝ → ℝ≥0∞ := fun M =>
      ⨆ i, π i {e | M < Real.sqrt (∑ j, cameronMartinNormSq (G i j) (h i e j))}
    (∃ ω : ℝ → ℝ, UniformMutualAC (fun i => (R i : Measure (β i)))
      (fun i => (GT i : Measure (β i))) ω) ∧
    (∀ M : ℝ, 0 ≤ M → ∀ (i : ι) (D : Set (β i)), MeasurableSet D →
      (R i : Measure (β i)) D ≤ η M + ENNReal.ofReal (Real.exp (M ^ 2 / 2)) * ((GT i : Measure (β i)) D) ^ (1 / 2 : ℝ)) ∧
    (∀ M₀ : ℝ, 0 ≤ M₀ → η M₀ ≤ 1 / 2 → ∀ (i : ι) (D : Set (β i)), MeasurableSet D →
      (GT i : Measure (β i)) D ≤ ENNReal.ofReal (Real.sqrt 2 * Real.exp (M₀ ^ 2 / 2)) * ((R i : Measure (β i)) D) ^ (1 / 2 : ℝ)) := by
  exact parameter_mixture_uniform_comparison (fun i => ∀ j, H i j) E β
    (fun i => Measure.pi (G i)) π (fun i => (Measure.pi (G i)).map (T i))
    (fun i p => T i (fun j => p.2 j + cameronMartinInclusion (G i j) (h i p.1 j)))
    (fun i => (hT i).comp (Measurable.of_eval fun j =>
      ((measurable_pi_apply j).comp measurable_snd).add
        ((measurable_cameronMartin_shift (G i j) (fun e => h i e j) (hh i j)).comp measurable_fst)))
    (fun i e => Real.sqrt (∑ j, cameronMartinNormSq (G i j) (h i e j)))
    (fun i => measurable_cameronMartin_product_norm (H i) (G i) (h i) (hh i))
    htight (fun M hM i e he D hD =>
      cameronMartin_product_observed_bounded (H i) (G i) (hcentered i) (h i e) (T i) (hT i)
        hM he D hD)

end NlsGge.Specification
