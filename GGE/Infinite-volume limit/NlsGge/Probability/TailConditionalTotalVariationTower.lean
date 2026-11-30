import NlsGge.Probability.TailConditionalTotalVariationBridge

/-! PB-20 step R3 (owned by the PB-20 worker; generic helpers, not the main theorem).
For a measurable `A ⊆ E` let `F_A = 1_{X ∈ A}` (ambient) and `G_A(ω) = (K0(Y0 ω)(A)).toReal`, where
`K0` is the regular conditional law of `X` given `Y0` (joint-law identity `hK0`).
* `setLIntegral_K0_eq_indicator`: `∫⁻_{Y0⁻¹B0} K0(Y0 ω)(A) dP = ∫⁻_{Y0⁻¹B0} 1_{X ∈ A} dP` for `B0` Borel.
* `setIntegral_K0_eq_indicator`: the real form.
* `condExp_K0_completed`: on the completed space, `G_A ∘ id` is a version of the completed conditional expectation
  given `completedSigmaIn (comap Y0)` of `F_A ∘ id` (bridge + ambient identification of `E[F_A | σ(Y0)] = G_A`). -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace NlsGge.Probability

theorem setLIntegral_K0_eq_indicator {Ω E0 E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E0]
    [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (Y0 : Ω → E0) (hY0 : Measurable Y0)
    (X : Ω → E) (hX : Measurable X) (K0 : Kernel E0 E) [IsMarkovKernel K0]
    (hK0 : P.map (fun ω => (Y0 ω, X ω)) = P.map Y0 ⊗ₘ K0)
    {A : Set E} (hA : MeasurableSet A) {B0 : Set E0} (hB0 : MeasurableSet B0) :
    ∫⁻ ω in Y0 ⁻¹' B0, K0 (Y0 ω) A ∂P = ∫⁻ ω in Y0 ⁻¹' B0, (X ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
  have h1 : P (Y0 ⁻¹' B0 ∩ X ⁻¹' A) = ∫⁻ y in B0, K0 y A ∂(P.map Y0) := by
    have hpre : (fun ω => (Y0 ω, X ω)) ⁻¹' (B0 ×ˢ A) = Y0 ⁻¹' B0 ∩ X ⁻¹' A := by
      ext ω; simp
    have e1 : (P.map (fun ω => (Y0 ω, X ω))) (B0 ×ˢ A) = P (Y0 ⁻¹' B0 ∩ X ⁻¹' A) := by
      rw [Measure.map_apply (hY0.prodMk hX) (hB0.prod hA), hpre]
    have e2 : (P.map Y0 ⊗ₘ K0) (B0 ×ˢ A) = ∫⁻ y in B0, K0 y A ∂(P.map Y0) :=
      Measure.compProd_apply_prod hB0 hA
    rw [← e1, hK0, e2]
  calc ∫⁻ ω in Y0 ⁻¹' B0, K0 (Y0 ω) A ∂P = ∫⁻ y in B0, K0 y A ∂(P.map Y0) :=
        (setLIntegral_map hB0 (Kernel.measurable_coe K0 hA) hY0).symm
    _ = P (Y0 ⁻¹' B0 ∩ X ⁻¹' A) := h1.symm
    _ = P (X ⁻¹' A ∩ Y0 ⁻¹' B0) := by rw [inter_comm]
    _ = (P.restrict (Y0 ⁻¹' B0)) (X ⁻¹' A) := by rw [Measure.restrict_apply (hX hA)]
    _ = ∫⁻ ω in Y0 ⁻¹' B0, (X ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
        (lintegral_indicator_one (hX hA)).symm

theorem setIntegral_K0_eq_indicator {Ω E0 E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E0]
    [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (Y0 : Ω → E0) (hY0 : Measurable Y0)
    (X : Ω → E) (hX : Measurable X) (K0 : Kernel E0 E) [IsMarkovKernel K0]
    (hK0 : P.map (fun ω => (Y0 ω, X ω)) = P.map Y0 ⊗ₘ K0)
    {A : Set E} (hA : MeasurableSet A) {B0 : Set E0} (hB0 : MeasurableSet B0) :
    ∫ ω in Y0 ⁻¹' B0, (K0 (Y0 ω) A).toReal ∂P
      = ∫ ω in Y0 ⁻¹' B0, (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω ∂P := by
  have hfin : ∀ ω, K0 (Y0 ω) A < ∞ := fun ω => lt_of_le_of_lt prob_le_one ENNReal.one_lt_top
  have hm : Measurable (fun ω => K0 (Y0 ω) A) := (Kernel.measurable_coe K0 hA).comp hY0
  have hmI : Measurable (fun ω => (X ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
    measurable_const.indicator (hX hA)
  have hindR : ∀ ω, (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω
      = ((X ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) ω).toReal := by
    intro ω
    by_cases h : X ω ∈ A <;> simp [Set.indicator, h]
  rw [integral_toReal hm.aemeasurable (Eventually.of_forall hfin)]
  simp only [hindR]
  rw [integral_toReal hmI.aemeasurable (Eventually.of_forall fun ω => by
    by_cases h : X ω ∈ A <;> simp [Set.indicator, h])]
  rw [setLIntegral_K0_eq_indicator P Y0 hY0 X hX K0 hK0 hA hB0]

/-- Ambient identification: `E[1_{X∈A} | σ(Y0)] = K0(Y0)(A)` P-a.e. -/
theorem condExp_K0_ambient {Ω E0 E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E0]
    [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (Y0 : Ω → E0) (hY0 : Measurable Y0)
    (X : Ω → E) (hX : Measurable X) (K0 : Kernel E0 E) [IsMarkovKernel K0]
    (hK0 : P.map (fun ω => (Y0 ω, X ω)) = P.map Y0 ⊗ₘ K0)
    {A : Set E} (hA : MeasurableSet A) :
    P[(X ⁻¹' A).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap Y0 inferInstance]
      =ᵐ[P] fun ω => (K0 (Y0 ω) A).toReal := by
  have hle : MeasurableSpace.comap Y0 inferInstance ≤ mΩ := hY0.comap_le
  have hint : Integrable ((X ⁻¹' A).indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hX hA)
  have hGm : Measurable[MeasurableSpace.comap Y0 inferInstance] (fun ω => (K0 (Y0 ω) A).toReal) :=
    (((Kernel.measurable_coe K0 hA).comp (comap_measurable Y0))).ennreal_toReal
  have hGint : Integrable (fun ω => (K0 (Y0 ω) A).toReal) P := by
    refine (integrable_const (1 : ℝ)).mono' (hGm.mono hle le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hint (fun s _ _ => hGint.integrableOn) ?_ ?_).symm
  · intro s hs _
    obtain ⟨B0, hB0, rfl⟩ := (MeasurableSpace.measurableSet_comap).1 hs
    exact setIntegral_K0_eq_indicator P Y0 hY0 X hX K0 hK0 hA hB0
  · exact (hGm.stronglyMeasurable).aestronglyMeasurable

/-- A P-a.e. statement about membership in `S` transfers to the Pc-a.e. statement about `id`. -/
theorem ae_completed_of_ae {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Set Ω) (h : ∀ᵐ ω ∂P, ω ∈ S) : ∀ᵐ u : Ωc mΩ P ∂(Pc mΩ P), (id u : Ω) ∈ S := by
  rw [ae_iff] at h ⊢
  exact (Measure.completion_apply P {ω | ¬ ω ∈ S}).trans h

/-- R3 on the completed space: `G_A ∘ id` (with `G_A = (K0(Y0 ·)(A)).toReal`) is a version of the completed
conditional expectation given `completedSigmaIn (comap Y0)` of `1_{X∈A} ∘ id`. -/
theorem condExp_K0_completed {Ω E0 E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E0]
    [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (Y0 : Ω → E0) (hY0 : Measurable Y0)
    (X : Ω → E) (hX : Measurable X) (K0 : Kernel E0 E) [IsMarkovKernel K0]
    (hK0 : P.map (fun ω => (Y0 ω, X ω)) = P.map Y0 ⊗ₘ K0)
    {A : Set E} (hA : MeasurableSet A) :
    (fun u : Ωc mΩ P => (K0 (Y0 (id u)) A).toReal) =ᵐ[Pc mΩ P]
      condExp (completedSigmaIn mΩ P (MeasurableSpace.comap Y0 inferInstance)) (Pc mΩ P)
        (fun u : Ωc mΩ P => (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) (id u)) := by
  have hamb := condExp_K0_ambient P Y0 hY0 X hX K0 hK0 hA
  have hbr := condExp_completed_ae (MeasurableSpace.comap Y0 inferInstance) P hY0.comap_le
    ((X ⁻¹' A).indicator (fun _ => (1 : ℝ))) ((integrable_const (1 : ℝ)).indicator (hX hA))
  have hS := ae_completed_of_ae P {ω | P[(X ⁻¹' A).indicator (fun _ => (1 : ℝ))
    | MeasurableSpace.comap Y0 inferInstance] ω = (K0 (Y0 ω) A).toReal} hamb
  filter_upwards [hS, hbr] with u hu hu2
  exact hu.symm.trans hu2

end NlsGge.Probability
