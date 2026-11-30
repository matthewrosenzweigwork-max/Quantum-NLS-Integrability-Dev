import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Fields.LocalSpacesFourierHelpers
import NlsGge.Signed.Convexification
import NlsGge.Signed.ScalarRemainderTails

/-!
# DEF-LOCAL-KERNEL source-cell adapter

The bounded source-facing adapter statement was approved in Round 48 and is
proved below from the literal compatible cutoff field and the certified FP-10
input. This file also contains open-cell derivative/charge bridges, the
generic FP-10 summability consequence, and the earlier measurability helper.
The full source Gaussian collar kernel and supporting-definition admission
remain open.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification

open NlsGge.InfiniteVolume
open NlsGge.Signed
open NlsGge.Hierarchy.Positive
open scoped ContDiff

/-- Agreement on an open cell propagates to every iterated derivative there.
Equality on the open cell alone propagates through every iterated derivative there. -/
lemma smoothPeriodic_iteratedDeriv_eqOn_openCell {T : ℝ} (_hT : 0 < T)
    (u v : ℝ → ℂ) (_hu : ContDiff ℝ ∞ u) (_hv : ContDiff ℝ ∞ v)
    (hEq : Set.EqOn u v (Set.Ioo (0 : ℝ) T)) :
    ∀ n : ℕ, Set.EqOn (iteratedDeriv n u) (iteratedDeriv n v)
      (Set.Ioo (0 : ℝ) T) := by
  intro n
  exact hEq.iteratedDeriv_of_isOpen isOpen_Ioo n

private lemma gradedComponent_eqOn_of_eqOn_open
    {s : Set ℝ} (hs : IsOpen s) {u v : ℝ → ℂ}
    (hEq : Set.EqOn u v s) :
    ∀ j m : ℕ, Set.EqOn (fun x => gradedComponent j m u x)
      (fun x => gradedComponent j m v x) s := by
  intro j
  induction j with
  | zero =>
      intro m x hx
      change gradedComponent 0 m u x = gradedComponent 0 m v x
      simp [gradedComponent, gradedVector, oneBasedSeed, hEq hx]
  | succ j ih =>
      intro m x hx
      change gradedComponent (j + 1) m u x = gradedComponent (j + 1) m v x
      by_cases hm : m = 0
      · subst m
        simp [gradedComponent_grade_zero]
      · have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have hderiv :
            deriv (fun y => gradedComponent j m u y) x =
              deriv (fun y => gradedComponent j m v y) x := by
          have hiter := (ih m).iteratedDeriv_of_isOpen hs 1
          simpa only [iteratedDeriv_one] using hiter hx
        rw [gradedComponent_succ j m hm' u x,
          gradedComponent_succ j m hm' v x]
        simp [hderiv, hEq hx, ih (m - 1) hx, ih (m + 1) hx]

private lemma density_eqOn_of_eqOn_open
    {s : Set ℝ} (hs : IsOpen s) {u v : ℝ → ℂ}
    (hEq : Set.EqOn u v s) (j : ℕ) :
    Set.EqOn (density j u) (density j v) s := by
  intro x hx
  simp only [density]
  apply Finset.sum_congr rfl
  intro m hm
  have hcomp := gradedComponent_eqOn_of_eqOn_open hs hEq j m hx
  simpa only using congrArg (fun z : ℂ => ‖z‖ ^ 2) hcomp

/-- The positive hierarchy charge depends only on the field in the open cell.
This is the integral bridge used after identifying the Fourier reconstruction
with the compact-cell representative. -/
lemma smoothPeriodic_periodCharge_eq_of_eqOn_openCell {T : ℝ} (hT : 0 < T)
    (u v : ℝ → ℂ) (_hu : ContDiff ℝ ∞ u) (_hv : ContDiff ℝ ∞ v)
    (hEq : Set.EqOn u v (Set.Ioo (0 : ℝ) T)) (j : ℕ) :
    periodCharge j T u = periodCharge j T v := by
  unfold periodCharge
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  exact density_eqOn_of_eqOn_open isOpen_Ioo hEq j

private lemma periodicFourierCoeff_eq_cellFourierCoeff_of_support {T : ℝ}
    (hT : 0 < T) {f : ℝ → ℂ}
    (hs : Function.support f ⊆ Set.Ioo (0 : ℝ) T) (n : ℤ) :
    periodicFourierCoeff T f n = cellFourierCoeff T f n := by
  have hshift : periodicFourierCoeff T f n =
      periodicFourierCoeff T (cellPeriodicLift T 0 hT f) n := by
    unfold periodicFourierCoeff
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le hT.le
    intro x hx
    change f x * _ = cellPeriodicLift T 0 hT f x * _
    rw [cellPeriodicLift_eq_of_mem_Ioo T 0 hT f (by simpa using hx)]
  rw [hshift, periodicFourierCoeff_cellPeriodicLift T 0 hT f
    (by simpa using hs) n]

/-- FP-10 supplies the full corrected charge series for every already
constructed weighted-circle element whose coefficient sequence has the stated
factorial majorant. The source adapter uses this after its independent
cell-to-circle construction. -/
lemma fp10_summableRemainder_of_majorant {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {S : ℝ → ℝ} {cS CS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ ρ, cS * factorialSymbol p b ρ ≤ S ρ)
    (hup : ∀ ρ, S ρ ≤ CS * factorialSymbol p b ρ)
    {B : ℝ} {a : ℕ → ℝ}
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (ha_bound : ∀ j, a j ≤ B * factorialWeight p b j)
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (κ : ℕ → ℝ) (hκ : ∀ j, |κ j| ≤ a j)
    {L : ℝ} (hL : 0 < L)
    (c : WeightedCircle
      (sobolevWeight S
        (NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow) s) L) :
    Summable (fun j : ℕ => κ j *
      NlsGge.Signed.Periodic.CP7FP10Probe.remainderOn
        (sobolevWeight S
          (NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow) s)
        L j c) := by
  have hFP := NlsGge.Signed.Periodic.scalar_remainder_tails
    p b hp hb S cS CS hcS hlow hup B a ha_nonneg ha_bound s hs₁ hs₂
  rcases hFP with ⟨_, _, _, hseries, _⟩
  exact (hseries κ hκ).1 L hL c
/-- The source compatible cutoff field has a concrete weighted circle realization,
and that realization carries the same full relative scalar series. -/
theorem compatibleCutoffField_cellToCircleAdapter :
    ∀ (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
      (cell : r.AuxiliaryCellData χ) (cv : r.collarCompatibility)
      {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
      (S : ℝ → ℝ) (cS CS : ℝ) (hcS : 0 < cS)
      (hlow : ∀ ρ, cS * factorialSymbol p b ρ ≤ S ρ)
      (hup : ∀ ρ, S ρ ≤ CS * factorialSymbol p b ρ)
      (B : ℝ) (β : ℕ → ℝ)
      (hβ : ∀ j, |β j| ≤ B * factorialWeight p b j)
      (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
      (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p),
      cv ∈ r.compatibleWeightedDomain χ cell.origin cell.period
        (sobolevWeight S (NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow) s) →
    ∃ c : WeightedCircle
        (sobolevWeight S (NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow) s) cell.period,
      (∀ n : ℤ, (c : ℤ → ℂ) n =
        cellFourierCoeff cell.period (r.compatibleCutoffField χ cell.origin cv).toFun n) ∧
      ContDiff ℝ ∞ (fourierSeriesTsum cell.period (c : ℤ → ℂ)) ∧
      Function.Periodic (fourierSeriesTsum cell.period (c : ℤ → ℂ)) cell.period ∧
      (∀ x ∈ Set.Ioo 0 cell.period,
        fourierSeriesTsum cell.period (c : ℤ → ℂ) x =
          (r.compatibleCutoffField χ cell.origin cv).toFun x) ∧
      Summable (fun j : ℕ => physicalCorrection β a₀ a₂ j *
        NlsGge.Signed.Periodic.CP7FP10Probe.remainderOn
          (sobolevWeight S (NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow) s)
          cell.period j c) ∧
      (∀ j : ℕ,
        relativeNonlinearTerm (physicalCorrection β a₀ a₂) cell.period
          (r.compatibleCutoffField χ cell.origin cv).toFun j =
        physicalCorrection β a₀ a₂ j *
          NlsGge.Signed.Periodic.CP7FP10Probe.remainderOn
            (sobolevWeight S (NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow) s)
            cell.period j c) ∧
      HasRelativeScalar (physicalCorrection β a₀ a₂) cell.period
        (r.compatibleCutoffField χ cell.origin cv).toFun := by
  intro r σ χ cell cv p b hp hb S cS CS hcS hlow hup B β hβ a₀ a₂ ha₀ ha₂ s hs₁ hs₂ hdom
  let f : ℝ → ℂ := (r.compatibleCutoffField χ cell.origin cv).toFun
  let w : PositiveWeight :=
    sobolevWeight S (NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow) s
  have hT : 0 < cell.period := lt_of_lt_of_le (by norm_num) cell.period_ge_one
  have hts : tsupport f ⊆ Set.Ioo (0 : ℝ) cell.period := by
    simpa [f] using r.tsupport_compatibleCutoffField_subset χ cell cv
  have hsupport : Function.support f ⊆ Set.Ioo (0 : ℝ) cell.period := by
    intro x hx
    exact hts (subset_closure hx)
  have hf_smooth : ContDiff ℝ ∞ f := by
    exact contDiffOn_univ.mp (by simpa [f] using
      (r.compatibleCutoffField χ cell.origin cv).contDiffOn)
  have hf_cont : Continuous f := hf_smooth.continuous
  have hcoeff : periodicFourierCoeff cell.period f =
      cellFourierCoeff cell.period f := by
    funext n
    exact periodicFourierCoeff_eq_cellFourierCoeff_of_support hT hsupport n
  have hfinite : coeffNormSq w cell.period (cellFourierCoeff cell.period f) < ⊤ := by
    change periodicWeightedNormSq w cell.period f < ⊤ at hdom
    rw [periodicWeightedNormSq, hcoeff] at hdom
    exact hdom
  have hsum := summable_of_coeffNormSq_lt_top w cell.period
    (cellFourierCoeff cell.period f) hfinite
  have hmem : cellFourierCoeff cell.period f ∈
      NlsGge.Pilot.weightedSubmodule (fun n : ℤ => w.toFun (freq cell.period n)) :=
    (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _
      (fun n => w.nonneg _) _).2 hsum
  let c : WeightedCircle w cell.period :=
    (⟨cellFourierCoeff cell.period f, hmem⟩ :
      NlsGge.Pilot.weightedSubmodule _)
  have hc : (c : ℤ → ℂ) = cellFourierCoeff cell.period f := rfl
  have hSpos : ∀ ρ, 0 < S ρ :=
    fun ρ => NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow ρ
  have hsmooth : ContDiff ℝ ∞ (fourierSeriesTsum cell.period (c : ℤ → ℂ)) :=
    NlsGge.Signed.Periodic.ScalarTails.fieldOf_contDiff
      (by linarith) hb hcS hlow hSpos s hT c
  have hperiodic : Function.Periodic
      (fourierSeriesTsum cell.period (c : ℤ → ℂ)) cell.period :=
    NlsGge.Signed.Periodic.ScalarTails.fieldOf_periodic
      (by linarith) hb hcS hlow hSpos s hT c
  have hrealizes : fourierSeriesTsum cell.period (c : ℤ → ℂ) =
      cellPeriodicLift cell.period 0 hT f := by
    rw [NlsGge.Signed.Periodic.ScalarTails.fieldOf_eq_convexField
      (by linarith) hb hcS hlow hSpos s hT c]
    apply NlsGge.InfiniteVolume.convexFieldOfCoeffs_eq_cellPeriodicLift
      (by linarith) hb
      (NlsGge.Signed.Periodic.ScalarTails.isConvexReference_factorialWeight p b)
      s cell.period 0 hT f hf_cont (by simpa only [zero_add] using hsupport)
      (NlsGge.Signed.Periodic.ScalarTails.inclF
        (by linarith) hcS hlow hSpos s cell.period c)
    have hmap :
        ((NlsGge.Signed.Periodic.ScalarTails.inclF
          (by linarith) hcS hlow hSpos s cell.period c :
            WeightedCircle
              (convexSobolevWeight (by linarith)
                (NlsGge.Signed.Periodic.ScalarTails.isConvexReference_factorialWeight p b) s)
              cell.period) : ℤ → ℂ) = (c : ℤ → ℂ) := by
      funext n
      exact NlsGge.Pilot.weightedComparison_apply _ _ cS⁻¹
        (inv_nonneg.mpr hcS.le)
        (NlsGge.Signed.Periodic.ScalarTails.weight_comparison
          (by linarith) hcS hlow hSpos s cell.period) c n
    exact hmap.trans hc
  have hEq : Set.EqOn (fourierSeriesTsum cell.period (c : ℤ → ℂ)) f
      (Set.Ioo (0 : ℝ) cell.period) := by
    intro x hx
    rw [hrealizes]
    exact cellPeriodicLift_eq_of_mem_Ioo cell.period 0 hT f (by simpa using hx)
  have hβcorr : ∀ j, |physicalCorrection β a₀ a₂ j| ≤
      (B + a₀ + a₂ / b ^ 2) * factorialWeight p b j :=
    fun j => NlsGge.Signed.physicalCorrection_abs_le hb hβ ha₀ ha₂ j
  have hseries : Summable (fun j : ℕ => physicalCorrection β a₀ a₂ j *
      NlsGge.Signed.Periodic.CP7FP10Probe.remainderOn w cell.period j c) :=
    fp10_summableRemainder_of_majorant
      (p := p) (b := b) hp hb (S := S) (cS := cS) (CS := CS) hcS hlow hup
      (B := B + a₀ + a₂ / b ^ 2)
      (a := fun j => |physicalCorrection β a₀ a₂ j|)
      (fun j => abs_nonneg _) hβcorr s hs₁ hs₂
      (physicalCorrection β a₀ a₂) (fun _ => le_rfl) hT c
  have hderivs := smoothPeriodic_iteratedDeriv_eqOn_openCell hT
      (fourierSeriesTsum cell.period (c : ℤ → ℂ)) f hsmooth hf_smooth hEq
  have hcharge (j : ℕ) :
      periodCharge j cell.period (fourierSeriesTsum cell.period (c : ℤ → ℂ)) =
        periodCharge j cell.period f :=
    smoothPeriodic_periodCharge_eq_of_eqOn_openCell hT
      (fourierSeriesTsum cell.period (c : ℤ → ℂ)) f hsmooth hf_smooth hEq j
  have hquad (j : ℕ) :
      (∫ x in (0 : ℝ)..cell.period,
        ‖iteratedDeriv j (fourierSeriesTsum cell.period (c : ℤ → ℂ)) x‖ ^ 2) =
      ∫ x in (0 : ℝ)..cell.period, ‖iteratedDeriv j f x‖ ^ 2 := by
    apply intervalIntegral.integral_congr_Ioo_of_le hT.le
    intro x hx
    change ‖iteratedDeriv j (fourierSeriesTsum cell.period (c : ℤ → ℂ)) x‖ ^ 2 =
      ‖iteratedDeriv j f x‖ ^ 2
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hderivs j hx)
  have hterm (j : ℕ) :
      relativeNonlinearTerm (physicalCorrection β a₀ a₂) cell.period f j =
        physicalCorrection β a₀ a₂ j *
          NlsGge.Signed.Periodic.CP7FP10Probe.remainderOn w cell.period j c := by
    unfold relativeNonlinearTerm
    rw [NlsGge.Signed.Periodic.CP7FP10Probe.remainderOn,
      NlsGge.Signed.Periodic.CP7FP10Probe.scalarRemainder]
    rw [hcharge j, hquad j]
  have hscalar : HasRelativeScalar (physicalCorrection β a₀ a₂) cell.period f := by
    change Summable (fun j : ℕ => relativeNonlinearTerm
      (physicalCorrection β a₀ a₂) cell.period f j)
    exact hseries.congr (fun j => (hterm j).symm)
  exact ⟨c, (fun n => congrFun hc n), hsmooth, hperiodic,
    (fun x hx => hEq hx), hseries, hterm, hscalar⟩


end NlsGge.Specification

namespace NlsGge.Specification.CollaredRegion

open NlsGge.InfiniteVolume

/-- The relative scalar is measurable on the actual finite-norm and
scalar-convergence subtype, by applying measurability term by term to the full
series and both physical compensation charges. -/
lemma measurable_scalarOnConvergenceDomain (r : CollaredRegion) {σ : ℝ}
    (χ : r.CutoffData σ) (cell : r.AuxiliaryCellData χ) (w : PositiveWeight)
    (β : ℕ → ℝ) (a₀ a₂ : ℝ) :
    Measurable (r.scalarOnConvergenceDomain χ cell w β a₀ a₂) := by
  let f : r.scalarConvergenceDomain χ cell w β a₀ a₂ → SmoothLocal :=
    fun cv => r.compatibleCutoffField χ cell.origin cv.val
  have hf : Measurable f :=
    (r.measurable_compatibleCutoffField χ cell.origin).comp measurable_subtype_coe
  change Measurable (fun cv : r.scalarConvergenceDomain χ cell w β a₀ a₂ =>
    (∑' j : ℕ, relativeNonlinearTerm (NlsGge.Signed.physicalCorrection β a₀ a₂)
      cell.period (f cv).toFun j) -
      a₀ * NlsGge.Hierarchy.Positive.periodCharge 0 cell.period (f cv).toFun -
      a₂ * NlsGge.Hierarchy.Positive.periodCharge 1 cell.period (f cv).toFun)
  apply Measurable.sub
  · apply Measurable.sub
    · exact Measurable.tsum fun j =>
        (measurable_relativeNonlinearTerm
          (NlsGge.Signed.physicalCorrection β a₀ a₂) cell.period j).comp hf
    · exact measurable_const.mul
        ((measurable_periodCharge cell.period 0).comp hf)
  · exact measurable_const.mul
      ((measurable_periodCharge cell.period 1).comp hf)

end NlsGge.Specification.CollaredRegion

#print axioms NlsGge.Specification.CollaredRegion.measurable_scalarOnConvergenceDomain
#print axioms NlsGge.Specification.smoothPeriodic_iteratedDeriv_eqOn_openCell
#print axioms NlsGge.Specification.smoothPeriodic_periodCharge_eq_of_eqOn_openCell
#print axioms NlsGge.Specification.fp10_summableRemainder_of_majorant
#print axioms NlsGge.Specification.compatibleCutoffField_cellToCircleAdapter
