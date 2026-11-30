import NlsGge.Signed.FiniteGapChart
import NlsGge.Hierarchy.Positive.Densities

/-!
# DEF-FINITE-ENSEMBLES finite-gap part: measurability of the complete-charge density (Terra r32)

CP7 hard-chain, round 32.  The density `z ↦ e^{-E_{W,L}(Φ_L⁻¹ z)}` of `finiteGapCoordinateMeasure` is Borel measurable on the
active-set coordinates, so `withDensity` in `finiteGapCoordinateMeasure` denotes exactly the source density (no Lean
totalization of a non-measurable function is involved).

* `measurable_periodCharge_smoothLocal`: every charge `u ↦ Q_{2j,T}(u)` is Borel on smooth fields (the proof is the one of
  `NlsGge.Specification.measurable_periodCharge`, wt/q2 KernelDefinitions.lean:557, reproduced here because that module is not in q1:
  the density is a polynomial in the real jet, `density_eq_eval_rhoPoly`, and `measurable_poly_integral`).
* `measurable_finiteGapCharge`: `z ↦ Q_{2j,L}(Φ_L⁻¹ z)` is measurable (composition with the measurable chart).
* `measurable_finiteGapEnergy`, `measurable_finiteGapDensity`: countable sum and `exp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace NlsGge.Signed.Periodic.FiniteGap

theorem measurable_periodCharge_smoothLocal (T : ℝ) (j : ℕ) :
    Measurable (fun u : NlsGge.InfiniteVolume.SmoothLocal =>
      NlsGge.Hierarchy.Positive.periodCharge j T u.toFun) := by
  have heq : (fun u : NlsGge.InfiniteVolume.SmoothLocal =>
      NlsGge.Hierarchy.Positive.periodCharge j T u.toFun) =
      fun u => ∫ x in (0 : ℝ)..T,
        MvPolynomial.eval (NlsGge.Hierarchy.Positive.reImJet j u.toFun x)
          (NlsGge.Hierarchy.Positive.rhoPoly j) := by
    funext u
    apply intervalIntegral.integral_congr
    intro x _
    exact NlsGge.Hierarchy.Positive.density_eq_eval_rhoPoly
      (contDiffOn_univ.mp u.contDiffOn) j x
  rw [heq]
  exact NlsGge.Hierarchy.Positive.measurable_poly_integral j
    (NlsGge.Hierarchy.Positive.rhoPoly j) (by simp)

theorem measurable_finiteGapCharge (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (j : ℕ) :
    Measurable (fun z : Λ → ℂ =>
      NlsGge.Hierarchy.Positive.periodCharge j L (finiteGapChart L hL Λ z).val.toFun) :=
  (measurable_periodCharge_smoothLocal L j).comp
    (measurable_subtype_coe.comp (measurable_finiteGapChart L hL Λ))

theorem measurable_finiteGapEnergy (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable β L hL Λ) :
    Measurable (finiteGapEnergy β L hL Λ hE) := by
  unfold finiteGapEnergy NlsGge.Signed.chargeEnergy
  exact Measurable.tsum fun j => measurable_const.mul (measurable_finiteGapCharge L hL Λ j)

/-- **The complete-charge density of the finite-gap law is Borel measurable.** -/
theorem measurable_finiteGapDensity (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable β L hL Λ) :
    Measurable (finiteGapDensity β L hL Λ hE) := by
  unfold finiteGapDensity
  exact Real.measurable_exp.comp (measurable_finiteGapEnergy β L hL Λ hE).neg

theorem measurable_finiteGapDensity_ofReal (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable β L hL Λ) :
    Measurable (fun z => ENNReal.ofReal (finiteGapDensity β L hL Λ hE z)) :=
  ENNReal.measurable_ofReal.comp (measurable_finiteGapDensity β L hL Λ hE)

/-- With the measurable density, the law has the source density: for every measurable set of coordinates,
`ν_Λ(A) = Z⁻¹ ∫_A e^{-E(Φ_L⁻¹ z)} dz`. -/
theorem finiteGapCoordinateMeasure_apply (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable β L hL Λ)
    (hpos : 0 < finiteGapPartition β L hL Λ hE) (hfin : finiteGapPartition β L hL Λ hE < ⊤)
    (A : Set (Λ → ℂ)) (hA : MeasurableSet A) :
    finiteGapCoordinateMeasure β L hL Λ hE hpos hfin A =
      (finiteGapPartition β L hL Λ hE)⁻¹ *
        ∫⁻ z in A, ENNReal.ofReal (finiteGapDensity β L hL Λ hE z) := by
  rw [finiteGapCoordinateMeasure, Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul]

end NlsGge.Signed.Periodic.FiniteGap
