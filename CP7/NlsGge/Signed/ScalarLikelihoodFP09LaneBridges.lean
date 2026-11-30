import NlsGge.Signed.ScalarLikelihoodFP09Conditional
import NlsGge.Signed.IdentificationDefinitions
import NlsGge.InfiniteVolume.Specification.KernelDefinitions

/-! ===== SP-05 clause (2), part (i) (author gsupp-found, 2026-11-20). AUTHOR artifact; independent review required.
`FP01SignedStatement` is the approved amended FP-01 statement (SIGN-RESTORE-20261120/FP01_signs.lean sha256 0900a73a, lines 210-272,
statement text byte-identical, `theorem … := by sorry` turned into `def … : Prop :=`). `scalar_likelihood_identity_of_fp01_signed` is the
production `scalar_likelihood_identity_of_fp01` (ScalarLikelihoodFP09Conditional.lean:46) with the premise swapped to the amended statement;
same conclusion text, same proof except that the likelihood clause is used at a₀,a₂ ≥ 0. Route note: same proof, premise = approved amendment. ===== -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff




/-! ===== part (ii): FP-09 scalar vs SP-04 relative scalar (author gsupp-found). ===== -/
namespace NlsGge.Signed.Periodic
open CP7FP09Probe ScalarLikelihood

theorem relativeNonlinearTerm_eq_remainderOn (w : PositiveWeight) (L : ℝ) (σ : ℕ → ℝ) (c : WeightedCircle w L)
    (j : ℕ) :
    NlsGge.Specification.relativeNonlinearTerm σ L (fourierSeriesTsum L (c : ℤ → ℂ)) j =
      σ j * remainderOn w L j c := rfl

/-- On a weighted point `c` with absolutely summable remainder series, the SP-04 relative scalar of the realized field is
`scalarOnDomain - a₀Q₀ - a₂Q₁`, and the FP-09 exponent `-scalarOnDomain + a₀Q₀ + a₂Q₁` is `-relativeScalarOnDomain`. -/
theorem relScalar_bridge (β : ℕ → ℝ) (a₀ a₂ : ℝ) (w : PositiveWeight) (L : ℝ)
    (hV : ∀ c : WeightedCircle w L, Summable (fun j : ℕ => |physicalCorrection β a₀ a₂ j * remainderOn w L j c|))
    (c : WeightedCircle w L) :
    ∃ h : NlsGge.Specification.HasRelativeScalar (physicalCorrection β a₀ a₂) L (fourierSeriesTsum L (c : ℤ → ℂ)),
      -scalarOnDomain w L (physicalCorrection β a₀ a₂) hV c +
          a₀ * periodCharge 0 L (fourierSeriesTsum L (c : ℤ → ℂ)) + a₂ * periodCharge 1 L (fourierSeriesTsum L (c : ℤ → ℂ)) =
        -NlsGge.Specification.relativeScalarOnDomain β a₀ a₂ L (fourierSeriesTsum L (c : ℤ → ℂ)) h := by
  have h : NlsGge.Specification.HasRelativeScalar (physicalCorrection β a₀ a₂) L (fourierSeriesTsum L (c : ℤ → ℂ)) :=
    (hV c).of_abs
  refine ⟨h, ?_⟩
  unfold NlsGge.Specification.relativeScalarOnDomain scalarOnDomain
  have : (∑' j : ℕ, NlsGge.Specification.relativeNonlinearTerm (physicalCorrection β a₀ a₂) L
      (fourierSeriesTsum L (c : ℤ → ℂ)) j) = ∑' j : ℕ, physicalCorrection β a₀ a₂ j * remainderOn w L j c := rfl
  rw [this]
  ring

theorem smoothFromCoefficients_toFun_eq {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (s : ℝ) {L : ℝ} (hL : 0 < L)
    (c : WeightedCircle (convexSobolevWeight hp hσ s) L) :
    (smoothFromCoefficients hp hb hσ s hL c).val.toFun = fourierSeriesTsum L (c : ℤ → ℂ) := rfl

/-- pointwise step: a weighted representative with the FP-09 exponent gives the SP-04 form. -/
theorem density_relScalar_pointwise {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {L : ℝ} (hL : 0 < L)
    (a₀ a₂ : ℝ) (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s : ℝ)
    (hV : ∀ c : WeightedCircle (convexSobolevWeight (lt_trans two_pos hp) hσ s) L,
      Summable (fun j : ℕ => |physicalCorrection β a₀ a₂ j * remainderOn (convexSobolevWeight (lt_trans two_pos hp) hσ s) L j c|))
    (f : SmoothPeriodic L → ℝ) (u : SmoothPeriodic L)
    (hu : ∃ c : WeightedCircle (convexSobolevWeight (lt_trans two_pos hp) hσ s) L,
      smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL c = u ∧
      f u = Real.exp (-scalarOnDomain (convexSobolevWeight (lt_trans two_pos hp) hσ s) L (physicalCorrection β a₀ a₂) hV c +
        a₀ * periodCharge 0 L u.val.toFun + a₂ * periodCharge 1 L u.val.toFun)) :
    ∃ h : NlsGge.Specification.HasRelativeScalar (physicalCorrection β a₀ a₂) L u.val.toFun,
      f u = Real.exp (-NlsGge.Specification.relativeScalarOnDomain β a₀ a₂ L u.val.toFun h) := by
  obtain ⟨c, hc, hf⟩ := hu
  obtain ⟨h, hh⟩ := relScalar_bridge β a₀ a₂ (convexSobolevWeight (lt_trans two_pos hp) hσ s) L hV c
  have hu' : u.val.toFun = fourierSeriesTsum L (c : ℤ → ℂ) := by
    rw [← hc]
    exact smoothFromCoefficients_toFun_eq (lt_trans two_pos hp) hb hσ s hL c
  rw [hu'] at hf ⊢
  rw [hf, hh]
  exact ⟨h, rfl⟩

end NlsGge.Signed.Periodic

#print axioms NlsGge.Signed.Periodic.relScalar_bridge
#print axioms NlsGge.Signed.Periodic.density_relScalar_pointwise
