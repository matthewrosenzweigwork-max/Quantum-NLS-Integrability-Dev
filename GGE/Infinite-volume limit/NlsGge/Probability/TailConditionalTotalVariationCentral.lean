import NlsGge.Probability.TailConditionalTotalVariationTower
import NlsGge.Probability.TailConditionalTotalVariationGood

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace NlsGge.Probability

theorem integrable_toReal_le_one_of_measurable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {F : α → ℝ≥0∞} (hF : Measurable F) (h1 : ∀ a, F a ≤ 1) :
    Integrable (fun a => (F a).toReal) μ := by
  refine (integrable_const (1 : ℝ)).mono' hF.ennreal_toReal.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact h1 a)

theorem ambient_identity {Ω E0 E E' : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace E0] [MeasurableSpace E] [MeasurableSpace E'] [StandardBorelSpace E']
    (P : Measure Ω) [IsProbabilityMeasure P] (Yn : Ω → E') (hYn : Measurable Yn)
    (Y0 : Ω → E0) (hY0 : Measurable Y0) (X : Ω → E) (hX : Measurable X)
    (K0 : Kernel E0 E) [IsMarkovKernel K0] (hK0 : P.map (fun ω => (Y0 ω, X ω)) = P.map Y0 ⊗ₘ K0)
    (k0 : E0 → E → ℝ≥0∞) (hk0 : Measurable (Function.uncurry k0))
    (p : Measure E) [IsProbabilityMeasure p]
    (hk0K : ∀ᵐ y ∂(P.map Y0), ∀ A : Set E, MeasurableSet A → K0 y A = ∫⁻ x in A, k0 y x ∂p)
    (hnorm : ∀ᵐ ω ∂P, ∫⁻ x, k0 (Y0 ω) x ∂p = 1)
    (hG : completedSigmaIn mΩ P (MeasurableSpace.comap Yn inferInstance)
      ≤ completedSigmaIn mΩ P (MeasurableSpace.comap Y0 inferInstance))
    {A : Set E} (hA : MeasurableSet A) {B : Set E'} (hB : MeasurableSet B) :
    ∫ ω in Yn ⁻¹' B, (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn ω) A).toReal ∂P
      = ∫ ω in Yn ⁻¹' B, (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω ∂P := by
  have hkn : Measurable (Function.uncurry (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0)) :=
    knAvg_uncurry_measurable (R := condDistrib (fun ω : Ω => ω) Yn P) hY0 hk0
  have : IsMarkovKernel (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0)) :=
    knKernel_isMarkov hkn
  have hgAm : Measurable (fun ω' => ∫⁻ x in A, k0 (Y0 ω') x ∂p) := by
    have hF : Measurable (fun q : Ω × E => k0 (Y0 q.1) q.2) :=
      hk0.comp ((hY0.comp measurable_fst).prodMk measurable_snd)
    exact hF.lintegral_prod_right' (ν := p.restrict A)
  have hgood := good_fibre_ae P Yn hYn Y0 hY0 k0 hk0 p hnorm
  have hpt : ∀ᵐ ω ∂P, knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn ω) A
      = ∫⁻ ω', (∫⁻ x in A, k0 (Y0 ω') x ∂p) ∂(condDistrib (fun ω : Ω => ω) Yn P (Yn ω)) := by
    filter_upwards [hgood] with ω hω
    exact knKernel_apply_good (condDistrib (fun ω : Ω => ω) Yn P) Y0 hY0 k0 hk0 p (Yn ω) hω hA
  have hfin1 : ∀ ω, knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn ω) A < ∞ :=
    fun ω => measure_lt_top _ _
  have hfin0 : ∀ ω, K0 (Y0 ω) A < ∞ := fun ω => measure_lt_top _ _
  have hEN : ∫⁻ ω in Yn ⁻¹' B, knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn ω) A ∂P
      = ∫⁻ ω in Yn ⁻¹' B, K0 (Y0 ω) A ∂P := by
    calc ∫⁻ ω in Yn ⁻¹' B, knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn ω) A ∂P
        = ∫⁻ ω in Yn ⁻¹' B, (∫⁻ ω', (∫⁻ x in A, k0 (Y0 ω') x ∂p)
            ∂(condDistrib (fun ω : Ω => ω) Yn P (Yn ω))) ∂P :=
          lintegral_congr_ae (ae_restrict_of_ae hpt)
      _ = ∫⁻ ω in Yn ⁻¹' B, (∫⁻ x in A, k0 (Y0 ω) x ∂p) ∂P :=
          lintegral_condDistrib_setLIntegral P Yn hYn _ hgAm hB
      _ = ∫⁻ ω in Yn ⁻¹' B, K0 (Y0 ω) A ∂P := by
          refine lintegral_congr_ae (ae_restrict_of_ae ?_)
          have h1 : ∀ᵐ ω ∂P, K0 (Y0 ω) A = ∫⁻ x in A, k0 (Y0 ω) x ∂p :=
            ae_of_ae_map hY0.aemeasurable (by filter_upwards [hk0K] with y hy using hy A hA)
          filter_upwards [h1] with ω hω using hω.symm
  have hmK : Measurable (fun ω => knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn ω) A) :=
    (Kernel.measurable_coe _ hA).comp hYn
  have hmK0 : Measurable (fun ω => K0 (Y0 ω) A) := (Kernel.measurable_coe K0 hA).comp hY0
  have hreal : ∫ ω in Yn ⁻¹' B, (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn ω) A).toReal ∂P
      = ∫ ω in Yn ⁻¹' B, (K0 (Y0 ω) A).toReal ∂P := by
    rw [integral_toReal hmK.aemeasurable (Filter.Eventually.of_forall hfin1),
      integral_toReal hmK0.aemeasurable (Filter.Eventually.of_forall hfin0), hEN]
  rw [hreal]
  have hYnB : MeasurableSet (Yn ⁻¹' B) := hYn hB
  have hL : MeasurableSet[MeasurableSpace.comap (id : Ωc mΩ P → Ω) (MeasurableSpace.comap Yn inferInstance)]
      ((id : Ωc mΩ P → Ω) ⁻¹' (Yn ⁻¹' B)) :=
    MeasurableSpace.measurableSet_comap.2 ⟨Yn ⁻¹' B, MeasurableSpace.measurableSet_comap.2 ⟨B, hB, rfl⟩, rfl⟩
  have hDn : MeasurableSet[completedSigmaIn mΩ P (MeasurableSpace.comap Yn inferInstance)]
      ((id : Ωc mΩ P → Ω) ⁻¹' (Yn ⁻¹' B)) :=
    (le_sup_left : MeasurableSpace.comap (id : Ωc mΩ P → Ω) (MeasurableSpace.comap Yn inferInstance)
      ≤ completedSigmaIn mΩ P (MeasurableSpace.comap Yn inferInstance)) _ hL
  have hD0 := hG _ hDn
  have hR3 := condExp_K0_completed P Y0 hY0 X hX K0 hK0 hA
  have hintP : Integrable (fun ω => (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω) P :=
    (integrable_const (1 : ℝ)).indicator (hX hA)
  have hintInd : Integrable (fun u : Ωc mΩ P => (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) (id u)) (Pc mΩ P) :=
    integrable_pc P hintP
  have hK0int : Integrable (fun ω => (K0 (Y0 ω) A).toReal) P :=
    integrable_toReal_le_one_of_measurable P hmK0 (fun ω => prob_le_one)
  have hcomp : ∫ u in (id : Ωc mΩ P → Ω) ⁻¹' (Yn ⁻¹' B), (K0 (Y0 (id u)) A).toReal ∂(Pc mΩ P)
      = ∫ u in (id : Ωc mΩ P → Ω) ⁻¹' (Yn ⁻¹' B), (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) (id u) ∂(Pc mΩ P) := by
    calc ∫ u in (id : Ωc mΩ P → Ω) ⁻¹' (Yn ⁻¹' B), (K0 (Y0 (id u)) A).toReal ∂(Pc mΩ P)
        = ∫ u in (id : Ωc mΩ P → Ω) ⁻¹' (Yn ⁻¹' B),
            condExp (completedSigmaIn mΩ P (MeasurableSpace.comap Y0 inferInstance)) (Pc mΩ P)
              (fun u : Ωc mΩ P => (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) (id u)) u ∂(Pc mΩ P) :=
          integral_congr_ae (ae_restrict_of_ae hR3)
      _ = ∫ u in (id : Ωc mΩ P → Ω) ⁻¹' (Yn ⁻¹' B), (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) (id u)
            ∂(Pc mΩ P) :=
          setIntegral_condExp (completedSigmaIn_le P _ hY0.comap_le) hintInd hD0
  have hI1 := integral_restrict_id P hYnB (fun ω => (K0 (Y0 ω) A).toReal) hK0int
  have hI2 := integral_restrict_id P hYnB (fun ω => (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω) hintP
  exact hI1.symm.trans (hcomp.trans hI2)

theorem central_completed {Ω E0 E E' : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace E0] [MeasurableSpace E] [MeasurableSpace E'] [StandardBorelSpace E']
    (P : Measure Ω) [IsProbabilityMeasure P] (Yn : Ω → E') (hYn : Measurable Yn)
    (Y0 : Ω → E0) (hY0 : Measurable Y0) (X : Ω → E) (hX : Measurable X)
    (K0 : Kernel E0 E) [IsMarkovKernel K0] (hK0 : P.map (fun ω => (Y0 ω, X ω)) = P.map Y0 ⊗ₘ K0)
    (k0 : E0 → E → ℝ≥0∞) (hk0 : Measurable (Function.uncurry k0))
    (p : Measure E) [IsProbabilityMeasure p]
    (hk0K : ∀ᵐ y ∂(P.map Y0), ∀ A : Set E, MeasurableSet A → K0 y A = ∫⁻ x in A, k0 y x ∂p)
    (hnorm : ∀ᵐ ω ∂P, ∫⁻ x, k0 (Y0 ω) x ∂p = 1)
    (hG : completedSigmaIn mΩ P (MeasurableSpace.comap Yn inferInstance)
      ≤ completedSigmaIn mΩ P (MeasurableSpace.comap Y0 inferInstance))
    {A : Set E} (hA : MeasurableSet A) :
    (fun u : Ωc mΩ P => (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn (id u)) A).toReal)
      =ᵐ[Pc mΩ P] condExp (completedSigmaIn mΩ P (MeasurableSpace.comap Yn inferInstance)) (Pc mΩ P)
        (fun u : Ωc mΩ P => (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) (id u)) := by
  have hkn : Measurable (Function.uncurry (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0)) :=
    knAvg_uncurry_measurable (R := condDistrib (fun ω : Ω => ω) Yn P) hY0 hk0
  have : IsMarkovKernel (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0)) :=
    knKernel_isMarkov hkn
  have hFm : Measurable (fun y => knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) y A) :=
    Kernel.measurable_coe _ hA
  have hFG : Measurable[completedSigmaIn mΩ P (MeasurableSpace.comap Yn inferInstance)]
      (fun u : Ωc mΩ P => knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn (id u)) A) :=
    ((hFm.comp (comap_measurable Yn)).comp (comap_measurable (id : Ωc mΩ P → Ω))).mono le_sup_left le_rfl
  have hFamb : Measurable (fun u : Ωc mΩ P => knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn (id u)) A) :=
    hFG.mono (completedSigmaIn_le P _ hYn.comap_le) le_rfl
  have hfint : Integrable (fun u : Ωc mΩ P => (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn (id u)) A).toReal) (Pc mΩ P) :=
    integrable_toReal_le_one_of_measurable (Pc mΩ P) hFamb (fun u => prob_le_one)
  have hintP : Integrable (fun ω => (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω) P :=
    (integrable_const (1 : ℝ)).indicator (hX hA)
  have hintInd : Integrable (fun u : Ωc mΩ P => (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) (id u)) (Pc mΩ P) :=
    integrable_pc P hintP
  have hint' : Integrable (fun ω => (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn ω) A).toReal) P :=
    integrable_toReal_le_one_of_measurable P (hFm.comp hYn) (fun ω => prob_le_one)
  refine ae_eq_condExp_of_forall_setIntegral_eq (completedSigmaIn_le P _ hYn.comap_le) hintInd
    (fun s _ _ => hfint.integrableOn) ?_ hFG.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  obtain ⟨B0, hB0, hsB0⟩ := completed_ae_sets (MeasurableSpace.comap Yn inferInstance) P s hs
  obtain ⟨B, hB, rfl⟩ := (MeasurableSpace.measurableSet_comap).1 hB0
  calc ∫ u in s, (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn (id u)) A).toReal ∂(Pc mΩ P)
      = ∫ u in (id : Ωc mΩ P → Ω) ⁻¹' (Yn ⁻¹' B),
          (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn (id u)) A).toReal ∂(Pc mΩ P) :=
        setIntegral_congr_set hsB0
    _ = ∫ ω in Yn ⁻¹' B, (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn ω) A).toReal ∂P :=
        integral_restrict_id P (hYn hB) (fun ω => (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) (Yn ω) A).toReal) hint'
    _ = ∫ ω in Yn ⁻¹' B, (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω ∂P :=
        ambient_identity P Yn hYn Y0 hY0 X hX K0 hK0 k0 hk0 p hk0K hnorm hG hA hB
    _ = ∫ u in (id : Ωc mΩ P → Ω) ⁻¹' (Yn ⁻¹' B), (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) (id u) ∂(Pc mΩ P) :=
        (integral_restrict_id P (hYn hB) (fun ω => (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω) hintP).symm
    _ = ∫ u in s, (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) (id u) ∂(Pc mΩ P) := (setIntegral_congr_set hsB0).symm

end NlsGge.Probability
