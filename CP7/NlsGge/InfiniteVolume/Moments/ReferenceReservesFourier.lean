import NlsGge.InfiniteVolume.Moments.ReferenceReserves
import NlsGge.Signed.EnsembleTransportMain
import NlsGge.Signed.FourierChartIdentification

/-!
# Exact Fourier-plane transport for reference reserves

The reviewed MO-13/MO-04 chart uses coordinates indexed by [-N,N]. FP-02
uses Fin(2N+1). This is a volume-preserving coordinate permutation with the
same physical synthesis, including the zero mode and L^(-1/2) amplitude.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open NlsGge.Signed.Periodic
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- The literal ascending enumeration -N,...,N. -/
def modeEquiv (N : ℕ) : Fin (2 * N + 1) ≃ FourierChart.Modes N where
  toFun i := ⟨(i.val : ℤ) - (N : ℤ), by
    simp only [FourierChart.Modes, Finset.mem_Icc]
    constructor <;> omega⟩
  invFun n := ⟨(n.val + (N : ℤ)).toNat, by
    have hn := n.property
    simp only [FourierChart.Modes, Finset.mem_Icc] at hn
    omega⟩
  left_inv i := by apply Fin.ext; dsimp; omega
  right_inv n := by
    apply Subtype.ext
    have hn := n.property
    simp only [FourierChart.Modes, Finset.mem_Icc] at hn
    dsimp
    omega

/-- Exact coefficient relabeling; this changes no coordinate amplitude. -/
def planeCoordinates (N : ℕ) : (FourierChart.Modes N → ℂ) ≃ᵐ
    CP7PhysicalPeriodProbe.Plane N :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * N + 1) => ℂ) (modeEquiv N).symm

@[simp] theorem planeCoordinates_apply (N : ℕ) (z : FourierChart.Modes N → ℂ)
    (i : Fin (2 * N + 1)) : planeCoordinates N z i = z (modeEquiv N i) := by
  simpa only [planeCoordinates, Equiv.symm_apply_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (2 * N + 1) => ℂ)
      (modeEquiv N).symm z (modeEquiv N i))

/-- The relabeling preserves planar Lebesgue volume exactly. -/
theorem measurePreserving_planeCoordinates (N : ℕ) :
    MeasurePreserving (planeCoordinates N) volume volume :=
  volume_measurePreserving_piCongrLeft _ _

/-- The two source Fourier charts give the identical physical field. -/
theorem fourierChart_eq_planeField (L : ℝ) (hL : 0 < L) (N : ℕ)
    (z : FourierChart.Modes N → ℂ) :
    (FourierChart.fourierChart L hL N z).val.toFun =
      CP7PhysicalPeriodProbe.planeField L N (planeCoordinates N z) := by
  funext x
  rw [FourierChart.fourierChart_toFun, CP7PhysicalPeriodProbe.planeField,
    Finset.mul_sum]
  rw [← (modeEquiv N).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [planeCoordinates_apply]
  have hmode : ((modeEquiv N i : FourierChart.Modes N) : ℤ) =
      (i.val : ℤ) - (N : ℤ) := rfl
  simp only [fourierTerm, freq, hmode, CP7PhysicalPeriodProbe.mode, physicalFrequency]
  have hphase : Complex.I *
      ((2 * Real.pi * ((((i.val : ℤ) - (N : ℤ)) : ℤ) : ℝ) / L : ℝ) : ℂ) * (x : ℂ) =
      ((2 * Real.pi * ((((i.val : ℤ) - (N : ℤ)) : ℤ) : ℝ) / L * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hphase]
  ring

/-- FP-02 proves convergence of the complete hierarchy on the exact reviewed
Fourier chart, for every finite real correction and every coefficient vector. -/
theorem fourier_energy_summable {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (z : FourierChart.Modes N → ℂ) :
    Summable (fun j => (σ j + P j) *
      periodCharge j L (FourierChart.fourierChart L hL N z).val.toFun) := by
  rw [fourierChart_eq_planeField L hL N z]
  exact (full_energy_partitions p b hp hb σ hσ P L hL).2.1 N (planeCoordinates N z)

/-- The reviewed Fourier partition is exactly FP-02's full-energy plane
partition. The equality is a volume-preserving relabeling, with no determinant
or compensating constant. -/
theorem fourier_partition_eq_raw (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : CP7PhysicalPeriodProbe.EnergySummable β L N) :
    (∫⁻ z : FourierChart.Modes N → ℂ, ENNReal.ofReal (Real.exp
      (-∑' j, β j * periodCharge j L (FourierChart.fourierChart L hL N z).val.toFun))) =
      CP7PhysicalPeriodProbe.rawCanonical β L N hE := by
  have hi := (measurePreserving_planeCoordinates N).lintegral_comp_emb
    (planeCoordinates N).measurableEmbedding
    (fun z : CP7PhysicalPeriodProbe.Plane N => ENNReal.ofReal (Real.exp
      (-∑' j, β j * periodCharge j L (CP7PhysicalPeriodProbe.planeField L N z))))
  simp_rw [← fourierChart_eq_planeField L hL N] at hi
  exact hi

/-- FP-02's positive finite partitions on the exact Fourier chart used by
MO-13/MO-04. The complete-series convergence witness is an output. -/
theorem fourier_partition_guards {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ)
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (∀ z : FourierChart.Modes N → ℂ, Summable (fun j => (σ j + P j) *
      periodCharge j L (FourierChart.fourierChart L hL N z).val.toFun)) ∧
    0 < (∫⁻ z : FourierChart.Modes N → ℂ, ENNReal.ofReal (Real.exp
      (-∑' j, (σ j + P j) * periodCharge j L (FourierChart.fourierChart L hL N z).val.toFun))) ∧
    (∫⁻ z : FourierChart.Modes N → ℂ, ENNReal.ofReal (Real.exp
      (-∑' j, (σ j + P j) * periodCharge j L (FourierChart.fourierChart L hL N z).val.toFun))) < ⊤ := by
  obtain ⟨hE, hpos, hfin⟩ := (full_energy_partitions p b hp hb σ hσ P L hL).2.2.2.2.1 N
  refine ⟨fourier_energy_summable hp hb σ hσ P L hL N, ?_⟩
  rw [fourier_partition_eq_raw _ L hL N hE]
  exact ⟨hpos, hfin⟩

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
