import Mathlib
import NlsGge.Probability.ReverseMartingale
import NlsGge.Probability.TotalVariation
import NlsGge.Probability.ConditionalDensity
import NlsGge.Probability.TailConditionalTotalVariationTV

/-! PB-20 production module: `NlsGge.Probability.conditionalTotalVariation_of_trivialTail` (spec thm:PB-20,

Helpers come from the PB-20 helper modules (Aux, Conv, Kernel, CE, Bridge, Disint, Good, Tower, Central, TV). -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace NlsGge.Probability

theorem isProb_map_of {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    [IsProbabilityMeasure P] {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- The bind of the Y0-marginal along the regular law `K0` is the law of `X` (joint-law identity `hK0`). -/
theorem bind_map_eq_map {Ω E0 E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E0] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y0 : Ω → E0) (hY0 : Measurable Y0) (X : Ω → E) (hX : Measurable X)
    (K0 : Kernel E0 E) [IsMarkovKernel K0] (hK0 : P.map (fun ω => (Y0 ω, X ω)) = P.map Y0 ⊗ₘ K0) :
    (P.map Y0).bind K0 = P.map X := by
  ext D hD
  rw [Measure.bind_apply hD (Kernel.measurable K0).aemeasurable]
  have h2 : P.map (fun ω => (Y0 ω, X ω)) (Set.univ ×ˢ D) = P.map X D := by
    rw [Measure.map_apply (hY0.prodMk hX) (MeasurableSet.univ.prod hD), Measure.map_apply hX hD]
    congr 1
    ext ω
    simp
  rw [hK0, Measure.compProd_apply_prod MeasurableSet.univ hD, Measure.restrict_univ] at h2
  exact h2

/-- Joint law from ambient rectangle identities: `P.map (Yn, X) = P.map Yn ⊗ₘ K` once the restricted
integrals of `K(Yn ·)(A)` over every `Yn⁻¹B` equal those of `1_{X∈A}` (π-system of rectangles). -/
theorem joint_law_of_ambient {Ω E' E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E'] [MeasurableSpace E]
    [StandardBorelSpace E'] [StandardBorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (Yn : Ω → E') (hYn : Measurable Yn) (X : Ω → E) (hX : Measurable X)
    (K : Kernel E' E) [IsMarkovKernel K]
    (hamb : ∀ B : Set E', MeasurableSet B → ∀ A : Set E, MeasurableSet A →
      ∫ ω in Yn ⁻¹' B, (K (Yn ω) A).toReal ∂P = ∫ ω in Yn ⁻¹' B, (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω ∂P) :
    P.map (fun ω => (Yn ω, X ω)) = P.map Yn ⊗ₘ K := by
  have hmeas : Measurable (fun ω => (Yn ω, X ω)) := hYn.prodMk hX
  refine ext_of_generate_finite
    (Set.image2 (fun (s : Set E') (t : Set E) => s ×ˢ t) {s : Set E' | MeasurableSet s}
      {t : Set E | MeasurableSet t})
    ?_ ?_ ?_ ?_
  · exact (generateFrom_prod).symm
  · exact isPiSystem_prod
  · rintro _ ⟨B, hB, A, hA, rfl⟩
    have hpre : (fun ω => (Yn ω, X ω)) ⁻¹' (B ×ˢ A) = Yn ⁻¹' B ∩ X ⁻¹' A := by
      ext ω
      simp
    have hS : MeasurableSet (Yn ⁻¹' B) := hYn hB
    have hT : MeasurableSet (X ⁻¹' A) := hX hA
    have hmK : Measurable (fun ω => K (Yn ω) A) := (Kernel.measurable_coe K hA).comp hYn
    have hint : Integrable (fun ω => (K (Yn ω) A).toReal) (P.restrict (Yn ⁻¹' B)) :=
      integrable_toReal_le_one_of_measurable (P.restrict (Yn ⁻¹' B)) hmK (fun ω => prob_le_one)
    have hreal := hamb B hB A hA
    have hind : ∫ ω in Yn ⁻¹' B, (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω ∂P
        = P.real (Yn ⁻¹' B ∩ X ⁻¹' A) := by
      simp only [setIntegral_indicator hT, setIntegral_const, smul_eq_mul, mul_one]
    have hfin : ∫⁻ ω in Yn ⁻¹' B, K (Yn ω) A ∂P
        = ENNReal.ofReal (∫ ω in Yn ⁻¹' B, (K (Yn ω) A).toReal ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω => ENNReal.toReal_nonneg)]
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [Measure.map_apply hmeas (hB.prod hA), Measure.compProd_apply_prod hB hA,
      setLIntegral_map hB (Kernel.measurable_coe K hA) hYn, hpre, hfin, hreal, hind, ofReal_measureReal]
  · rw [measure_univ, measure_univ]

theorem conditionalTotalVariation_of_trivialTail
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace Ω]
    [StandardBorelSpace E] {E' : ℕ → Type*} [∀ n, MeasurableSpace (E' n)]
    [∀ n, StandardBorelSpace (E' n)]
    -- the fixed countable generating algebra of E (source 09_probability_C06.tex:4-17), chosen before P, X, Y, K0
    (𝒜 : Set (Set E)) (h𝒜count : 𝒜.Countable) (h𝒜alg : IsSetAlgebra 𝒜)
    (h𝒜gen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace E›)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : (n : ℕ) → Ω → E' n)
    (hX : Measurable X) (hY : ∀ n, Measurable (Y n))
    -- the P-completed σ-fields G_n = σ(Y_n)^P decrease
    (hdec : ∀ n, completedSigmaIn mΩ P (MeasurableSpace.comap (Y (n + 1)) inferInstance) ≤
      completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance))
    -- the P-completed tail ⋂ G_n is P-trivial (in the completed ambient space)
    (htrivial : ∀ A : Set (Ωc mΩ P),
      @MeasurableSet (Ωc mΩ P) (⨅ n, completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)) A →
        Pc mΩ P A = 0 ∨ Pc mΩ P A = 1)
    -- an arbitrary regular conditional law K₀ of X given Y₀ with K₀(ω,·) ≪ p for P-a.e. ω
    (K0 : Kernel (E' 0) E) [IsMarkovKernel K0]
    (hK0 : P.map (fun ω => (Y 0 ω, X ω)) = P.map (Y 0) ⊗ₘ K0)
    (hac : ∀ᵐ ω ∂P, K0 (Y 0 ω) ≪ P.map X) :
    ∃ K : (n : ℕ) → Kernel (E' n) E,
      (∀ n, IsMarkovKernel (K n)) ∧
      (∀ n, P.map (fun ω => (Y n ω, X ω)) = P.map (Y n) ⊗ₘ K n) ∧
      -- total variation to p tends to zero a.s. and in L¹(P)
      (∃ _ : ∀ n, IsMarkovKernel (K n),
        (∀ᵐ ω ∂P, Tendsto (fun n => probabilityTV (K n (Y n ω)) (P.map X)) atTop (𝓝 0)) ∧
        Tendsto (fun n => ∫ ω, probabilityTV (K n (Y n ω)) (P.map X) ∂P) atTop (𝓝 0)) ∧
      -- tower identities on one full-measure event, for the FIXED algebra 𝒜 (bound before P, X, Y, K0)
      (∀ᵐ ω ∂(Pc mΩ P), ∀ m n : ℕ, m ≤ n → ∀ A ∈ 𝒜,
          (K n (Y n ω) A).toReal = condExp (completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance))
            (Pc mΩ P) (fun ω' => (K m (Y m ω') A).toReal) ω) := by
  haveI : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  haveI : IsProbabilityMeasure (P.map X) := isProb_map_of P hX
  haveI : IsProbabilityMeasure (P.map (Y 0)) := isProb_map_of P (hY 0)
  -- absolute continuity transferred from P-a.e. ω to ν = P.map (Y 0)-a.e. y
  have hac' : ∀ᵐ y ∂(P.map (Y 0)), K0 y ≪ P.map X :=
    (ae_map_iff (hY 0).aemeasurable
      (Kernel.measurableSet_absolutelyContinuous K0 (Kernel.const (E' 0) (P.map X)))).2 hac
  -- PB-16: joint density k0 of K0 relative to p = P.map X
  obtain ⟨k0, -, hk0m, hk0K, hbind⟩ := measurable_conditional_density K0 (P.map (Y 0)) (P.map X) hac'
  have hbindeq : (P.map (Y 0)).bind K0 = P.map X := bind_map_eq_map P (Y 0) (hY 0) X hX K0 hK0
  have hk0K' : ∀ᵐ y ∂(P.map (Y 0)), ∀ A : Set E, MeasurableSet A → K0 y A = ∫⁻ x in A, k0 y x ∂(P.map X) :=
    hk0K.mono fun y hy => hy.1
  have hxae : ∀ᵐ x ∂(P.map X), ∫⁻ ω, k0 (Y 0 ω) x ∂P = 1 := by
    filter_upwards [hbind hbindeq] with x hx
    have hm1 : Measurable (fun y => k0 y x) := hk0m.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_map hm1 (hY 0)] at hx
    exact hx
  have hnorm : ∀ᵐ ω ∂P, ∫⁻ x, k0 (Y 0 ω) x ∂(P.map X) = 1 :=
    ae_of_ae_map (hY 0).aemeasurable (hk0K.mono fun y hy => hy.2)
  -- the completed σ-fields decrease, hence G_n ≤ G_0 and G_n ≤ G_m for m ≤ n
  have hanti : Antitone (fun n => completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)) :=
    antitone_nat_of_succ_le hdec
  have hGle : ∀ n, completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)
      ≤ completedSigmaIn mΩ P (MeasurableSpace.comap (Y 0) inferInstance) :=
    fun n => hanti (Nat.zero_le n)
  -- the candidate kernels K_n and their Markov property
  have hkn : ∀ n, Measurable (Function.uncurry
      (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0)) :=
    fun n => knAvg_uncurry_measurable (R := condDistrib (fun ω : Ω => ω) (Y n) P) (hY 0) hk0m
  haveI hM : ∀ n, IsMarkovKernel (knKernel (P.map X)
      (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0)) :=
    fun n => knKernel_isMarkov (hkn n)
  -- joint law identity (A)
  have hJ : ∀ n, P.map (fun ω => (Y n ω, X ω)) = P.map (Y n) ⊗ₘ knKernel (P.map X)
      (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) := by
    intro n
    exact joint_law_of_ambient P (Y n) (hY n) X hX _ (fun B hB A hA =>
      ambient_identity P (Y n) (hY n) (Y 0) (hY 0) X hX K0 hK0 k0 hk0m (P.map X) hk0K' hnorm (hGle n) hA hB)
  -- R4 in Pc form for every n and measurable A
  have hR4 : ∀ n (A : Set E), MeasurableSet A →
      (fun u : Ωc mΩ P => (knKernel (P.map X) (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0)
        (Y n (id u)) A).toReal)
        =ᵐ[Pc mΩ P] condExp (completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)) (Pc mΩ P)
          (fun u : Ωc mΩ P => (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) (id u)) :=
    fun n A hA => central_completed P (Y n) (hY n) (Y 0) (hY 0) X hX K0 hK0 k0 hk0m (P.map X) hk0K' hnorm
      (hGle n) hA
  -- countable generating algebra: its members are measurable, and it is countable
  have hA𝒜 : ∀ A ∈ 𝒜, MeasurableSet A := fun A hA => by
    have h := MeasurableSpace.measurableSet_generateFrom hA
    rwa [h𝒜gen] at h
  haveI : Countable 𝒜 := h𝒜count.to_subtype
  -- tower identity (C), for each pair m ≤ n and each A ∈ 𝒜, almost surely
  have key : ∀ m n : ℕ, ∀ A : 𝒜, ∀ᵐ u ∂(Pc mΩ P), m ≤ n →
      (knKernel (P.map X) (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) (Y n u) (A : Set E)).toReal
        = condExp (completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)) (Pc mΩ P)
            (fun ω' => (knKernel (P.map X) (knAvg (condDistrib (fun ω : Ω => ω) (Y m) P) (Y 0) k0)
              (Y m ω') (A : Set E)).toReal) u := by
    intro m n A
    by_cases hmn : m ≤ n
    · have hm := hR4 m A (hA𝒜 A A.2)
      have hn := hR4 n A (hA𝒜 A A.2)
      have hle : completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)
          ≤ completedSigmaIn mΩ P (MeasurableSpace.comap (Y m) inferInstance) := hanti hmn
      have h2 := condExp_congr_ae (m := completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)) hm
      have h3 : condExp (completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)) (Pc mΩ P)
          (condExp (completedSigmaIn mΩ P (MeasurableSpace.comap (Y m) inferInstance)) (Pc mΩ P)
            (fun u : Ωc mΩ P => (X ⁻¹' (A : Set E)).indicator (fun _ => (1 : ℝ)) (id u)))
          =ᵐ[Pc mΩ P] condExp (completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)) (Pc mΩ P)
            (fun u : Ωc mΩ P => (X ⁻¹' (A : Set E)).indicator (fun _ => (1 : ℝ)) (id u)) :=
        condExp_condExp_of_le hle (completedSigmaIn_le P _ (hY m).comap_le)
      filter_upwards [hn, h2, h3] with u hu hu2 hu3 _
      exact hu.trans (hu3.symm.trans hu2.symm)
    · exact Filter.Eventually.of_forall fun u h => absurd h hmn
  have hC : ∀ᵐ u ∂(Pc mΩ P), ∀ m n : ℕ, m ≤ n → ∀ A ∈ 𝒜,
      (knKernel (P.map X) (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) (Y n u) A).toReal
        = condExp (completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)) (Pc mΩ P)
            (fun ω' => (knKernel (P.map X) (knAvg (condDistrib (fun ω : Ω => ω) (Y m) P) (Y 0) k0)
              (Y m ω') A).toReal) u := by
    have hall := ae_all_iff.2 fun m => ae_all_iff.2 fun n => ae_all_iff.2 fun A => key m n A
    filter_upwards [hall] with u hu m n hmn A hA
    exact hu m n ⟨A, hA⟩ hmn
  -- assembly
  exact ⟨fun n => knKernel (P.map X) (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0), hM, hJ,
    ⟨hM, tv_convergence P Y hY hdec htrivial k0 hk0m (P.map X) hnorm hxae⟩, hC⟩

end NlsGge.Probability
