import NlsGge.InfiniteVolume.Nls.DomainInverse

/-!
# NS-13: identification of the path law with the trajectory image of its initial law


class is a measurable set of full measure; on it the trajectory map inverts evaluation at time 0
(DEF-NS-DOMAIN / NS-07 inverse identities in `DomainInverse.lean`).
-/

noncomputable section
open MeasureTheory NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

theorem pathLaw_eq_trajectory_map_initial
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (P : Measure SmoothNlsPath) (hP : IsProbabilityMeasure P)
    (hPclass : P (borelPathClass p a b) = 1) :
    Measurable (trajectory p a b) ∧
    (P.map (evaluate 0)) (canonicalDomain p a b) = 1 ∧
    P = (P.map (evaluate 0)).map (trajectory p a b) := by
  have hT := measurable_trajectory p a b hp hb ha₀ ha₁
  obtain ⟨hD, -, -, -, h5, h6⟩ := borel_domain_and_trajectory_inverse_noMass p a b hp hb ha₀ ha₁
  obtain ⟨hmeas, -⟩ := measurableSet_canonicalPathClass_and_shift_invariant p a b hp hb ha₀ ha₁
  have he : Measurable (evaluate 0 : SmoothNlsPath → SmoothLocal) :=
    (continuous_evaluate.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨hT, ?_, ?_⟩
  · rw [Measure.map_apply he hD]
    refine le_antisymm prob_le_one ?_
    rw [← hPclass]
    exact measure_mono fun u hu => ⟨u, hu, rfl⟩
  · have hae : ∀ᵐ u ∂P, u ∈ borelPathClass p a b := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff hmeas).mpr hPclass
    rw [Measure.map_map hT he]
    have : (trajectory p a b ∘ evaluate 0) =ᵐ[P] id := by
      filter_upwards [hae] with u hu
      exact h6 u hu
    rw [Measure.map_congr this, Measure.map_id]

end NlsGge.InfiniteVolume.Nls
