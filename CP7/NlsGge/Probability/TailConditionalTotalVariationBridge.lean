import NlsGge.Probability.ReverseMartingale

/-! PB-20 completion bridge (owned by the PB-20 worker; generic helpers, not the main theorem).
(ii) of the PB-20 handoff, on the certified completed space `Ωc mΩ P` with measure `Pc mΩ P`:
* `completed_ae_sets`: every set of the completed σ-field `completedSigmaIn mΩ P 𝒢` agrees Pc-a.e. with
  the preimage of a set of `𝒢`;
* `integral_restrict_id`: restricted integrals of ambient functions transfer to the completed space;
* `condExp_completed_ae`: the ambient conditional expectation given `𝒢`, composed with `id`, is a version of the
  completed conditional expectation given `completedSigmaIn mΩ P 𝒢`;
* `tail_condExp_limit_completed`: the reverse-martingale limit for an arbitrary sequence of ambient σ-fields whose
  completions decrease (wrapper of `reverse_limit_generic`, no exact ambient monotonicity needed);
* `ae_of_ae_completed`: a Pc-a.e. statement about `id` for a measurable ambient set gives a P-a.e. statement. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace NlsGge.Probability

/-- The σ-algebra of sets agreeing `μ`-a.e. with a set of `𝒢` (generic). -/
private abbrev aeSetsC {α : Type*} [m0 : MeasurableSpace α] (μ : Measure α) (𝒢 : MeasurableSpace α) :
    MeasurableSpace α where
  MeasurableSet' A := ∃ B, MeasurableSet[𝒢] B ∧ A =ᵐ[μ] B
  measurableSet_empty := ⟨∅, MeasurableSet.empty, Filter.EventuallyEq.refl _ _⟩
  measurableSet_compl := by
    rintro A ⟨B, hB, hAB⟩
    refine ⟨Bᶜ, hB.compl, ?_⟩
    rw [ae_eq_set] at hAB ⊢
    rw [compl_sdiff_compl, compl_sdiff_compl]
    exact ⟨hAB.2, hAB.1⟩
  measurableSet_iUnion := by
    intro f hf
    choose B hB hAB using hf
    refine ⟨⋃ n, B n, MeasurableSet.iUnion hB, ?_⟩
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx => ?_)
        (measure_iUnion_null fun n => (ae_eq_set.1 (hAB n)).1)
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx.1
      exact mem_iUnion.2 ⟨n, hn, fun hBn => hx.2 (mem_iUnion.2 ⟨n, hBn⟩)⟩
    · refine measure_mono_null (fun x hx => ?_)
        (measure_iUnion_null fun n => (ae_eq_set.1 (hAB n)).2)
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx.1
      exact mem_iUnion.2 ⟨n, hn, fun hfn => hx.2 (mem_iUnion.2 ⟨n, hfn⟩)⟩

/-- Sets of `𝒢 ⊔ σ(μ-null sets)` agree `μ`-a.e. with sets of `𝒢` (generic). -/
private lemma sup_null_ae_sets {α : Type*} [m0 : MeasurableSpace α] (μ : Measure α)
    (𝒢 : MeasurableSpace α) :
    ∀ A, MeasurableSet[𝒢 ⊔ MeasurableSpace.generateFrom {A : Set α | MeasurableSet[m0] A ∧ μ A = 0}] A →
      ∃ B, MeasurableSet[𝒢] B ∧ A =ᵐ[μ] B := by
  have hle : 𝒢 ⊔ MeasurableSpace.generateFrom {A : Set α | MeasurableSet[m0] A ∧ μ A = 0}
      ≤ aeSetsC (m0 := m0) μ 𝒢 :=
    sup_le (fun s hs => ⟨s, hs, Filter.EventuallyEq.refl _ _⟩)
      (MeasurableSpace.generateFrom_le fun s hs => ⟨∅, MeasurableSet.empty, ae_eq_empty.2 hs.2⟩)
  exact fun A hA => hle A hA

/-- Every set of the completed σ-field `completedSigmaIn mΩ P 𝒢` agrees Pc-a.e. with the preimage under `id`
of a set of `𝒢`. -/
theorem completed_ae_sets {Ω : Type*} (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) :
    ∀ A : Set (Ωc mΩ P), MeasurableSet[completedSigmaIn mΩ P 𝒢] A →
      ∃ B : Set Ω, MeasurableSet[𝒢] B ∧ A =ᵐ[Pc mΩ P] (id : Ωc mΩ P → Ω) ⁻¹' B := by
  intro A hA
  obtain ⟨D, hD, hAD⟩ := sup_null_ae_sets (m0 := inferInstance) (Pc mΩ P) (liftSigma mΩ P 𝒢) A hA
  obtain ⟨B, hB, rfl⟩ := (MeasurableSpace.measurableSet_comap).1 hD
  exact ⟨B, hB, hAD⟩

/-- Restricted integrals of an integrable ambient function over an ambient set `B` equal the integral of its
composite with `id` over the preimage of `B` in the completed space. -/
theorem integral_restrict_id {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {B : Set Ω} (hB : MeasurableSet B) (φ : Ω → ℝ) (hφ : Integrable φ P) :
    ∫ u in (id : Ωc mΩ P → Ω) ⁻¹' B, φ (id u) ∂(Pc mΩ P) = ∫ ω in B, φ ω ∂P := by
  have hS : MeasurableSet[inferInstance] ((id : Ωc mΩ P → Ω) ⁻¹' B) := ambientIn_le P _ hB
  have hind : ((id : Ωc mΩ P → Ω) ⁻¹' B).indicator (fun u => φ (id u))
      = fun u => (B.indicator φ) (id u) := by
    funext u
    rfl
  rw [← integral_indicator hS, hind, ← integral_indicator hB]
  exact integral_pc P (hφ.indicator hB)

/-- Bridge: the ambient conditional expectation given `𝒢`, composed with `id`, is a version of the conditional
expectation of `f ∘ id` given the completed σ-field `completedSigmaIn mΩ P 𝒢` on the completed space. -/
theorem condExp_completed_ae {Ω : Type*} (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ) (f : Ω → ℝ) (hf : Integrable f P) :
    (fun u : Ωc mΩ P => P[f | 𝒢] (id u)) =ᵐ[Pc mΩ P]
      condExp (completedSigmaIn mΩ P 𝒢) (Pc mΩ P) (fun u : Ωc mΩ P => f (id u)) := by
  have hm : completedSigmaIn mΩ P 𝒢 ≤ (inferInstance : MeasurableSpace (Ωc mΩ P)) :=
    completedSigmaIn_le P 𝒢 h𝒢
  have hint : Integrable (fun u : Ωc mΩ P => f (id u)) (Pc mΩ P) := integrable_pc P hf
  have hcond : Integrable (fun u : Ωc mΩ P => P[f | 𝒢] (id u)) (Pc mΩ P) :=
    integrable_pc P integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hint (fun s _ _ => hcond.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨B, hB, hsB⟩ := completed_ae_sets 𝒢 P s hs
    calc ∫ u in s, P[f | 𝒢] (id u) ∂(Pc mΩ P)
        = ∫ u in (id : Ωc mΩ P → Ω) ⁻¹' B, P[f | 𝒢] (id u) ∂(Pc mΩ P) := setIntegral_congr_set hsB
      _ = ∫ ω in B, P[f | 𝒢] ω ∂P := integral_restrict_id P (h𝒢 _ hB) _ integrable_condExp
      _ = ∫ ω in B, f ω ∂P := setIntegral_condExp h𝒢 hf hB
      _ = ∫ u in (id : Ωc mΩ P → Ω) ⁻¹' B, f (id u) ∂(Pc mΩ P) :=
          (integral_restrict_id P (h𝒢 _ hB) f hf).symm
      _ = ∫ u in s, f (id u) ∂(Pc mΩ P) := (setIntegral_congr_set hsB).symm
  · have hmeas : Measurable[MeasurableSpace.comap (id : Ωc mΩ P → Ω) 𝒢]
        (fun u : Ωc mΩ P => P[f | 𝒢] (id u)) :=
      (stronglyMeasurable_condExp (m := 𝒢) (μ := P) (f := f)).measurable.comp
        (comap_measurable id)
    have hmeas2 : Measurable[completedSigmaIn mΩ P 𝒢] (fun u : Ωc mΩ P => P[f | 𝒢] (id u)) :=
      hmeas.mono le_sup_left le_rfl
    exact (hmeas2.stronglyMeasurable).aestronglyMeasurable

/-- Reverse-martingale limit on the completed space for an arbitrary sequence of ambient σ-fields `ℰ n` whose
completions decrease; the limit of the conditional expectations of `Z ∘ id` is `E Z = 1` Pc-a.e. when the
intersection of the completed σ-fields is Pc-trivial. -/
theorem tail_condExp_limit_completed {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ℰ : ℕ → MeasurableSpace Ω) (hℰ : ∀ n, ℰ n ≤ mΩ)
    (hdec : ∀ n, completedSigmaIn mΩ P (ℰ (n + 1)) ≤ completedSigmaIn mΩ P (ℰ n))
    (htriv : ∀ A : Set (Ωc mΩ P),
      @MeasurableSet (Ωc mΩ P) (⨅ n, completedSigmaIn mΩ P (ℰ n)) A → Pc mΩ P A = 0 ∨ Pc mΩ P A = 1)
    (Z : Ω → ℝ) (hZ : Integrable Z P) (hmean : ∫ y, Z y ∂P = 1) :
    ∀ᵐ u ∂(Pc mΩ P),
      Tendsto (fun n => condExp (completedSigmaIn mΩ P (ℰ n)) (Pc mΩ P) (fun v => Z (id v)) u)
        atTop (𝓝 1) := by
  have hZ' : Integrable (fun v : Ωc mΩ P => Z (id v)) (Pc mΩ P) := integrable_pc P hZ
  have hc : ∫ v : Ωc mΩ P, Z (id v) ∂(Pc mΩ P) = 1 := by
    calc ∫ v : Ωc mΩ P, Z (id v) ∂(Pc mΩ P) = ∫ v : Ωc mΩ P, Z v ∂(Pc mΩ P) := rfl
      _ = ∫ y, Z y ∂P := integral_pc P hZ
      _ = 1 := hmean
  obtain ⟨h1, -, h3⟩ := reverse_limit_generic (Ω' := Ωc mΩ P) (Pc mΩ P)
    (fun n => completedSigmaIn mΩ P (ℰ n)) (fun n => completedSigmaIn_le P (ℰ n) (hℰ n))
    (fun n => hdec n) (fun v => Z (id v)) hZ' 1 hc
  filter_upwards [h1, h3 htriv] with u hu1 hu3
  rw [hu3] at hu1
  exact hu1

/-- A Pc-a.e. statement about `id` for a measurable ambient set `S` gives the P-a.e. statement on `S`. -/
theorem ae_of_ae_completed {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Set Ω) (h : ∀ᵐ u : Ωc mΩ P ∂(Pc mΩ P), (id u : Ω) ∈ S) :
    ∀ᵐ ω ∂P, ω ∈ S := by
  rw [ae_iff] at h ⊢
  -- the completed measure of any set is the ambient outer measure (`Measure.completion_apply` is `rfl`)
  have e : Pc mΩ P ((id : Ωc mΩ P → Ω) ⁻¹' Sᶜ) = P Sᶜ := Measure.completion_apply P _
  have h' : Pc mΩ P ((id : Ωc mΩ P → Ω) ⁻¹' Sᶜ) = 0 := h
  rw [e] at h'
  exact h'

end NlsGge.Probability
