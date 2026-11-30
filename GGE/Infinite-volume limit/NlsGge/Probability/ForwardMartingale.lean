import Mathlib

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace NlsGge.Probability

theorem ui_forward_martingale_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ P) (hMint : ∀ n, Integrable (M n) P)
    (hUI : UniformIntegrable M 1 P) :
    ∃ Mlim : Ω → ℝ, Integrable Mlim P ∧
      @NullMeasurable Ω ℝ (⨆ n, ℱ n) inferInstance Mlim (P.trim (iSup_le ℱ.le)) ∧
      (∀ᵐ x ∂P, Tendsto (fun n => M n x) atTop (𝓝 (Mlim x))) ∧
      Tendsto (fun n => ∫ x, |M n x - Mlim x| ∂P) atTop (𝓝 0) ∧
      (∀ n, M n =ᵐ[P] P[Mlim | ℱ n]) ∧
      ((∀ n, ∀ᵐ x ∂P, 0 ≤ M n x) → (∀ n, (∫ x, M n x ∂P) = 1) →
        (∀ᵐ x ∂P, 0 ≤ Mlim x) ∧ (∫ x, Mlim x ∂P) = 1) := by
  let f : Ω → ℝ := ℱ.limitProcess M P
  obtain ⟨R, hR⟩ := hUI.2
  have hfint : Integrable f P :=
    (Filtration.memLp_limitProcess_of_eLpNorm_bdd (ℱ := ℱ)
      hUI.aestronglyMeasurable hR).integrable le_rfl
  have hfm : StronglyMeasurable[⨆ n, ℱ n] f :=
    Filtration.stronglyMeasurable_limitProcess
  have hae : ∀ᵐ x ∂P, Tendsto (fun n => M n x) atTop (𝓝 (f x)) :=
    hM.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hUI
  have hL1 : Tendsto (fun n => eLpNorm (M n - f) 1 P) atTop (𝓝 0) :=
    hM.submartingale.tendsto_eLpNorm_one_limitProcess hUI
  have hL1real : Tendsto (fun n => ∫ x, |M n x - f x| ∂P) atTop (𝓝 0) := by
    have heq : ∀ n, (∫ x, |M n x - f x| ∂P) = (eLpNorm (M n - f) 1 P).toReal := by
      intro n
      rw [eLpNorm_one_eq_lintegral_enorm ((hMint n).sub hfint).aestronglyMeasurable,
        ← integral_norm_eq_lintegral_enorm ((hMint n).sub hfint).aestronglyMeasurable]
      rfl
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
    change Tendsto (fun n => (eLpNorm (M n - f) 1 P).toReal) atTop (𝓝 (0 : ℝ)) at ht
    exact ht.congr' (Eventually.of_forall (fun n => (heq n).symm))
  have hnull : @NullMeasurable Ω ℝ (⨆ n, ℱ n) inferInstance f (P.trim (iSup_le ℱ.le)) := by
    let : MeasurableSpace Ω := ⨆ n, ℱ n
    exact hfm.measurable.nullMeasurable
  refine ⟨f, hfint, hnull, hae, hL1real,
    (fun n => hM.ae_eq_condExp_limitProcess hUI n), ?_⟩
  intro hpos hmean
  constructor
  · filter_upwards [hae, ae_all_iff.2 hpos] with x hx hxp
    exact ge_of_tendsto hx (Eventually.of_forall hxp)
  · have ht : Tendsto (fun n => ∫ x, M n x ∂P) atTop (𝓝 (∫ x, f x ∂P)) :=
      tendsto_integral_of_L1' f (Eventually.of_forall hMint) hL1
    have htone : Tendsto (fun n => ∫ x, M n x ∂P) atTop (𝓝 (1 : ℝ)) := by
      simpa only [hmean] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    exact tendsto_nhds_unique ht htone

end NlsGge.Probability
