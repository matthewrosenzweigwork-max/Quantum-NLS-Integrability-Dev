import NlsGge.Signed.FiniteTiltsPhysical

/-!
# Finite Fourier quarter-margin reserves

FP-11's exact Fourier exponential/partition identity and integrability at
every individual cutoff, using the genuine FP-02 guards. This does not
assert the still-open uniform numerator bound or common-limit realization.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FixedCharge
open CP7FP11Probe NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Every individual Fourier reserve is a genuine finite expectation at the
source quarter margin. The zero charge and Fourier cutoff zero are included.
The two laws are the actual complete-energy laws, not arbitrary tilts. -/
theorem fourier_quarter_reserve {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 0 < L) (N k : ℕ) :
    ∃ (hE : FourierEnergySummable σ L hL N)
      (hEd : FourierEnergySummable (decrementSeq p b σ k (η / 4)) L hL N)
      (hpos : 0 < fourierPartition σ L hL N hE)
      (hfin : fourierPartition σ L hL N hE < ⊤)
      (hdpos : 0 < fourierPartition (decrementSeq p b σ k (η / 4)) L hL N hEd)
      (hdfin : fourierPartition (decrementSeq p b σ k (η / 4)) L hL N hEd < ⊤),
    let μ := fourierLaw σ L hL N hE hpos hfin
    let ν := fourierLaw (decrementSeq p b σ k (η / 4)) L hL N hEd hdpos hdfin
    let F := fun u : SmoothPeriodic L =>
      η * factorialWeight p b k / 4 * periodCharge k L u.val.toFun
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    Integrable (fun u => Real.exp (F u)) μ ∧
    0 < ∫ u, Real.exp (F u) ∂μ ∧
    (∫ u, Real.exp (F u) ∂μ) =
      (fourierPartition (decrementSeq p b σ k (η / 4)) L hL N hEd).toReal /
        (fourierPartition σ L hL N hE).toReal ∧
    ν = μ.tilted F := by
  have hbase : FourierEnergySummable σ L hL N ∧
      0 < (∫⁻ z : Coordinates N, ENNReal.ofReal (Real.exp
        (-∑' j, σ j * periodCharge j L (fourierChart L hL N z).val.toFun))) ∧
      (∫⁻ z : Coordinates N, ENNReal.ofReal (Real.exp
        (-∑' j, σ j * periodCharge j L (fourierChart L hL N z).val.toFun))) < ⊤ := by
    have h := fourier_partition_guards hp hb σ ⟨B, η, hσ⟩ 0 L hL N
    simp only [Finsupp.zero_apply, add_zero] at h
    exact h
  obtain ⟨hE, hpos, hfin⟩ := hbase
  have hdref : IsConvexReference p b (decrementSeq p b σ k (η / 4)) :=
    ⟨B + η / 4, η - η / 4, (reference_decrement hp hb hσ k).1⟩
  have hdec : FourierEnergySummable (decrementSeq p b σ k (η / 4)) L hL N ∧
      0 < (∫⁻ z : Coordinates N, ENNReal.ofReal (Real.exp
        (-∑' j, decrementSeq p b σ k (η / 4) j *
          periodCharge j L (fourierChart L hL N z).val.toFun))) ∧
      (∫⁻ z : Coordinates N, ENNReal.ofReal (Real.exp
        (-∑' j, decrementSeq p b σ k (η / 4) j *
          periodCharge j L (fourierChart L hL N z).val.toFun))) < ⊤ := by
    have h := fourier_partition_guards hp hb _ hdref 0 L hL N
    simp only [Finsupp.zero_apply, add_zero] at h
    exact h
  obtain ⟨hEd, hdpos, hdfin⟩ := hdec
  refine ⟨hE, hEd, hpos, hfin, hdpos, hdfin, ?_⟩
  apply FiniteTilts.canonical_tilt volume (fourierChart L hL N)
    (FourierChart.measurable_fourierChart L hL N)
    (fourierEnergy σ L hL N hE)
    (fourierEnergy (decrementSeq p b σ k (η / 4)) L hL N hEd)
    (FourierChart.measurable_fourierEnergy σ L hL N)
    (fun u => η * factorialWeight p b k / 4 * periodCharge k L u.val.toFun)
    (((FiniteGap.measurable_periodCharge_smoothLocal L k).comp
      measurable_subtype_coe).const_mul _)
    _ hpos hfin hdpos hdfin
  intro z
  have h := (chargeEnergy_decrement p b σ
    (fun j => periodCharge j L (fourierChart L hL N z).val.toFun) k (η / 4) (hE z)).2
  rw [show η / 4 * factorialWeight p b k = η * factorialWeight p b k / 4 by ring] at h
  simpa only [fourierEnergy, chargeEnergy] using h

end NlsGge.Signed.Periodic.FixedCharge
