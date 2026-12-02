import LiebLiniger.FixedPeriod.PhysicalSelectedCellIntegral
import LiebLiniger.FixedPeriod.PhysicalNonemptyQuantumBlock

/-! Whole S3-027: actual fixed-label particle sums as actual moving quantile
interval integrals. ANY positive epsilon with a nonempty particle configuration;
no GoodEpsilon mass lower bound, inverse field or asymptotic premise.
Source-only root-authored candidate; no compiler or acceptance claim. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal
namespace LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
open LiebLiniger.FixedPeriod.CellAveragingCandidate

/-- Every actual fixed-label sum is the source moving-block integral. The
integrability claim is earned before the identity, for every complex test F;
bounded Borel tests are included since the finite root set alone is sampled.
The literal roots solve the SAME D-dependent Bethe equations. -/
theorem fixed_label_quantile_integral_of_count_pos (D : Actions)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hN : 0 < D.count epsilon)
    (m : ℤ) (F : ℝ → ℂ) :
    IntegrableOn (fun t => F (step (D.roots epsilon hepsilon) t))
      (Ioo (D.leftQuantumEndpoint epsilon m) (D.rightQuantumEndpoint epsilon m)) volume ∧
    epsilon • (∑ a ∈ Finset.univ.filter
      (fun a : Fin (D.count epsilon) => D.labels epsilon a = D.frequency m),
        F (D.roots epsilon hepsilon a)) =
      D.quantumMass epsilon •
        ∫ t in Ioo (D.leftQuantumEndpoint epsilon m) (D.rightQuantumEndpoint epsilon m),
          F (step (D.roots epsilon hepsilon) t) := by
  classical
  let S : Finset (Fin (D.count epsilon)) :=
    Finset.univ.filter (fun a => D.labels epsilon a = D.frequency m)
  let B : Set ℝ := Ioo (D.leftQuantumEndpoint epsilon m) (D.rightQuantumEndpoint epsilon m)
  have hB : B =ᵐ[volume] selectedCellUnion S :=
    selectedCellUnion_ae_eq_of_label_interval hN (D.labels epsilon) (D.frequency m)
      B measurableSet_Ioo
      (D.quantumBlock_subset_unit_of_count_pos epsilon hepsilon hN m)
      (fun t ht => D.step_labels_on_quantumBlock_of_count_pos'
        epsilon hepsilon hN m ht)
      (D.quantumBlock_volume_real_eq_card_of_count_pos epsilon hepsilon hN m)
  have hs := selectedCellUnion_complex_integral hN (D.roots epsilon hepsilon) F S
  have hfi : IntegrableOn (fun t => F (step (D.roots epsilon hepsilon) t)) B volume :=
    hs.1.congr_set_ae hB
  have hformula : (∫ t in B, F (step (D.roots epsilon hepsilon) t)) =
      (1 / (D.count epsilon : ℝ)) • ∑ a ∈ S, F (D.roots epsilon hepsilon a) :=
    (setIntegral_congr_set hB).trans hs.2
  refine ⟨hfi, ?_⟩
  change epsilon • (∑ a ∈ S, F (D.roots epsilon hepsilon a)) =
    D.quantumMass epsilon • ∫ t in B, F (step (D.roots epsilon hepsilon) t)
  symm
  rw [hformula, smul_smul]
  congr 1
  rw [D.quantumMass_eq]
  have hn : (D.count epsilon : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp

end LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
