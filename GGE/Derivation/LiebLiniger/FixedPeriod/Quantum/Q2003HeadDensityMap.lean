import LiebLiniger.FixedPeriod.Quantum.Q2003NestedCoordinates

/-! The genuine finite-dimensional head-coordinate pushforward of a
nonnegative density, using the proved product-coordinate volume. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal InnerProductSpace TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

/-- AE measurable densities suffice for the literal complex coordinate map.
The actual measurable equivalence handles arbitrary nonnegative integrands;
Tonelli only uses the earned AE measurability of the pulled-back density. -/
theorem finHeadCoordinates_map_withDensity_ae {d k : ℕ}
    (F : (Fin (d+k) → ℂ) → ℝ≥0∞) (hF : AEMeasurable F volume) :
    Measure.map (finHeadCoordinates d k) ((volume : Measure (Fin (d+k) → ℂ)).withDensity F) =
      (volume : Measure (Fin d → ℂ)).withDensity
        (fun z => ∫⁻ w : Fin k → ℂ, F (Fin.addCases z w)) := by
  ext s hs
  rw [Measure.map_apply (measurable_finHeadCoordinates d k) hs,
    withDensity_apply _ (hs.preimage (measurable_finHeadCoordinates d k)),
    withDensity_apply _ hs]
  let e := finAddCasesCoordinates d k
  have hchange := (finAddCasesCoordinates_measurePreserving d k).setLIntegral_comp_preimage_emb
    e.measurableEmbedding F ((finHeadCoordinates d k) ⁻¹' s)
  have hset : e ⁻¹' ((finHeadCoordinates d k) ⁻¹' s) = s ×ˢ (Set.univ : Set (Fin k → ℂ)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    rw [show e p = Fin.addCases p.1 p.2 from finAddCasesCoordinates_apply d k p,
      finHeadCoordinates_addCases]
  change (∫⁻ p in e ⁻¹' ((finHeadCoordinates d k) ⁻¹' s), F (e p)
    ∂(volume : Measure (Fin d → ℂ)).prod (volume : Measure (Fin k → ℂ))) = _ at hchange
  rw [hset] at hchange
  rw [← hchange]
  have hjoint := hF.comp_quasiMeasurePreserving
    (finAddCasesCoordinates_measurePreserving d k).quasiMeasurePreserving
  have ht := setLIntegral_prod (s := s) (t := Set.univ) (fun p => F (e p))
    (hjoint.mono_measure Measure.restrict_le_self)
  rw [ht]
  simp only [Measure.restrict_univ, e, finAddCasesCoordinates_apply]

end LiebLiniger.FixedPeriod.Quantum
end
