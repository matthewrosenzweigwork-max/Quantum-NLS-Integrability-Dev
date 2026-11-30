import NlsGge.InfiniteVolume.Fields.GaussianLocalizationMean
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftObserved

/-!
# Evaluation sigma-algebras at exterior boundary points

For a smooth periodic field, evaluations on a dense open subset generate the
same sigma-algebra as evaluations on its closure. This is the measurable
boundary step needed when the source exterior includes endpoints omitted by
an open restriction.
-/

set_option autoImplicit false
open MeasureTheory
noncomputable section

namespace NlsGge.Thermodynamic.GaussianLocalization

open NlsGge.Signed.Periodic

/-- Evaluations on a set `F` generate the same sigma-algebra as restriction to
an open set `O` whenever `O` is contained in `F` and dense in `F`. In
particular, every boundary evaluation in `F` is recovered as a measurable
limit of evaluations from `O`. -/
theorem evalSigma_eq_smoothRestriction_of_dense
    (L : ℝ) (F : Set ℝ) (O : TopologicalSpace.Opens ℝ)
    (hOF : (O : Set ℝ) ⊆ F) (hFO : F ⊆ closure (O : Set ℝ)) :
    (⨆ x : {x : ℝ // x ∈ F},
      MeasurableSpace.comap
        (fun u : SmoothPeriodic L => u.val.toFun x.1) (borel ℂ)) =
      smoothRestrictionSigma L O := by
  have hrestriction := NlsGge.Probability.Lift.observedSigma_eq_iSup_eval L O
  let mO : MeasurableSpace (SmoothPeriodic L) :=
    ⨆ x : O, MeasurableSpace.comap
      (fun u : SmoothPeriodic L => u.val.toFun x.1) (borel ℂ)
  have hO : smoothRestrictionSigma L O = mO := by
    dsimp [smoothRestrictionSigma, mO]
    exact hrestriction
  have hmeasO (y : O) :
      Measurable[mO, borel ℂ] (fun u : SmoothPeriodic L => u.val.toFun y.1) :=
    Measurable.of_comap_le (le_iSup
      (fun x : O => MeasurableSpace.comap
        (fun u : SmoothPeriodic L => u.val.toFun x.1) (borel ℂ)) y)
  apply le_antisymm
  · calc
      (⨆ x : {x : ℝ // x ∈ F},
        MeasurableSpace.comap
          (fun u : SmoothPeriodic L => u.val.toFun x.1) (borel ℂ)) ≤ mO := by
        refine iSup_le fun x => ?_
        obtain ⟨v, hvO, hvt⟩ := mem_closure_iff_seq_limit.mp (hFO x.2)
        have hmeas : Measurable[mO, borel ℂ]
            (fun u : SmoothPeriodic L => u.val.toFun x.1) := by
          refine measurable_of_tendsto_metrizable
            (f := fun (n : ℕ) (u : SmoothPeriodic L) => u.val.toFun (v n))
            (g := fun u : SmoothPeriodic L => u.val.toFun x.1)
            (fun n => hmeasO ⟨v n, hvO n⟩) ?_
          rw [tendsto_pi_nhds]
          intro u
          exact ((smoothPeriodic_contDiff L u).continuous.tendsto x.1).comp hvt
        exact hmeas.comap_le
      _ = smoothRestrictionSigma L O := hO.symm
  · calc
      smoothRestrictionSigma L O = mO := hO
      _ ≤ (⨆ x : {x : ℝ // x ∈ F},
        MeasurableSpace.comap
          (fun u : SmoothPeriodic L => u.val.toFun x.1) (borel ℂ)) := by
          refine iSup_le fun y => ?_
          exact le_iSup_of_le ⟨y.1, hOF y.2⟩ le_rfl

end NlsGge.Thermodynamic.GaussianLocalization

#print axioms NlsGge.Thermodynamic.GaussianLocalization.evalSigma_eq_smoothRestriction_of_dense
