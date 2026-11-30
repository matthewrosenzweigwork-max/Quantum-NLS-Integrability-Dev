import NlsGge.InfiniteVolume.PositiveEnergy.MeasurableDensity
import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceTonelli

/-!
# MO-06 helpers (signed worker): joint Borel measurability and the single full event

`proof:MO-06`, second paragraph: the completed density is jointly Borel on `SmoothLocal × ℝ`
(reusing `rhohat`, the NS-07/MO-07 jet technique), so its infinity locus is a Borel set, and the
fixed-point almost-sure statement upgrades to one Borel full event on which the exceptional
spatial set is Lebesgue-null (Tonelli, countable intersection over `J₀`).
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

theorem measurable_energy_pair (p a b : ℝ) :
    Measurable (fun q : SmoothLocal × ℝ => energy p a b q.1 q.2) := by
  have h : (fun q : SmoothLocal × ℝ => energy p a b q.1 q.2) =
      fun q => ∑' j : ℕ, weight p a b j * ENNReal.ofReal (rhohat j q) := by
    funext q
    simp only [energy]
    refine tsum_congr fun j => ?_
    rw [rhohat_eq q.1 j q.2]
  rw [h]
  exact Measurable.tsum fun j =>
    measurable_const.mul ((measurable_rhohat j).ennreal_ofReal)

theorem measurable_absoluteEnergy_pair (β : ℕ → ℝ) (a : ℝ) (J : ℕ) :
    Measurable (fun q : SmoothLocal × ℝ => absoluteEnergy β a J q.1 q.2) := by
  have h : (fun q : SmoothLocal × ℝ => absoluteEnergy β a J q.1 q.2) =
      fun q => ∑' j : ℕ, ENNReal.ofReal (|β (j + J)| / (((j + J : ℕ) : ℝ) + 1) ^ a) *
        ENNReal.ofReal (rhohat (j + J) q) := by
    funext q
    simp only [absoluteEnergy]
    refine tsum_congr fun j => ?_
    rw [rhohat_eq q.1 (j + J) q.2]
  rw [h]
  exact Measurable.tsum fun j =>
    measurable_const.mul ((measurable_rhohat (j + J)).ennreal_ofReal)

theorem measurableSet_energy_eq_top (p a b : ℝ) :
    MeasurableSet {q : SmoothLocal × ℝ | energy p a b q.1 q.2 = ⊤} :=
  (measurable_energy_pair p a b) (measurableSet_singleton ⊤)

theorem measurableSet_absoluteEnergy_eq_top (β : ℕ → ℝ) (a : ℝ) (J : ℕ) :
    MeasurableSet {q : SmoothLocal × ℝ | absoluteEnergy β a J q.1 q.2 = ⊤} :=
  (measurable_absoluteEnergy_pair β a J) (measurableSet_singleton ⊤)

/-- One Borel full event on which, for every index `n`, the exceptional spatial set is null. -/
theorem exists_full_event_ae_slice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ι : Type*} [Countable ι] {q : ι → Ω → ℝ → Prop}
    (hmeas : ∀ n, MeasurableSet {z : Ω × ℝ | q n z.1 z.2})
    (h : ∀ n (x : ℝ), ∀ᵐ ω ∂P, q n ω x) :
    ∃ E : Set Ω, MeasurableSet E ∧ P E = 1 ∧
      ∀ ω ∈ E, ∀ n, ∀ᵐ x ∂(volume : Measure ℝ), q n ω x := by
  have hE : ∀ n, MeasurableSet {ω : Ω | ∀ᵐ x ∂(volume : Measure ℝ), q n ω x} := by
    intro n
    have h1 : MeasurableSet {z : Ω × ℝ | ¬ q n z.1 z.2} := (hmeas n).compl
    have h2 := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) h1
    have h3 : MeasurableSet {ω : Ω | (volume : Measure ℝ) (Prod.mk ω ⁻¹' {z : Ω × ℝ | ¬ q n z.1 z.2}) = 0} :=
      h2 (measurableSet_singleton 0)
    refine h3.congr ?_
    ext ω
    simp [ae_iff]
  refine ⟨⋂ n, {ω : Ω | ∀ᵐ x ∂(volume : Measure ℝ), q n ω x}, MeasurableSet.iInter hE, ?_, ?_⟩
  · have hae : ∀ᵐ ω ∂P, ω ∈ ⋂ n, {ω : Ω | ∀ᵐ x ∂(volume : Measure ℝ), q n ω x} := by
      have : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ x ∂(volume : Measure ℝ), q n ω x :=
        ae_all_iff.mpr fun n => ae_ae_of_forall_ae P (hmeas n) (h n)
      filter_upwards [this] with ω hω
      exact Set.mem_iInter.mpr hω
    exact (prob_compl_eq_zero_iff (MeasurableSet.iInter hE)).mp (ae_iff.mp hae)
  · intro ω hω n
    exact Set.mem_iInter.mp hω n

end NlsGge.InfiniteVolume.PositiveEnergy
