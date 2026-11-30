import NlsGge.Signed.PeriodicInvarianceBorel
import NlsGge.Signed.PeriodicInvarianceCharges
import NlsGge.NLS38.TorusTwist38

/-! The full-energy Fourier canonical laws are invariant under the actual spatial
and phase symmetries. There is no assertion of Fourier-plane NLS invariance:
the source uses finite-gap planes for NLS, and Fourier planes for these symmetries. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive
open scoped ComplexConjugate ENNReal
namespace NlsGge.Signed.Periodic.Invariance
open CP7FP08Probe

theorem fourierSmooth_eq_chart (L : ℝ) (hL : 0 < L) (N : ℕ) (z : FourierCoordinates N) :
    fourierSmooth L hL.ne' N z = FourierChart.fourierChart L hL N z :=
  FourierChart.eq_fourierChart_of_toFun L hL N z _ (fun _ => rfl)

theorem measurable_fourierSmooth (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Measurable (fourierSmooth L hL.ne' N) := by
  have he : fourierSmooth L hL.ne' N = FourierChart.fourierChart L hL N :=
    funext (fourierSmooth_eq_chart L hL N)
  rw [he]
  exact FourierChart.measurable_fourierChart L hL N

theorem measurable_fourierDensity (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N) :
    Measurable (fun z => ENNReal.ofReal (fourierDensity β L N hE z)) := by
  have he : (fun z => ENNReal.ofReal (fourierDensity β L N hE z)) =
      fun z => ENNReal.ofReal (Real.exp (-∑' j : ℕ,
        β j * periodCharge j L (FourierChart.fourierChart L hL N z).val.toFun)) := by
    funext z
    have hf := congrArg (fun u : SmoothPeriodic L => u.val.toFun) (fourierSmooth_eq_chart L hL N z)
    change fourierSynthesis L N z = (FourierChart.fourierChart L hL N z).val.toFun at hf
    simp only [fourierDensity, fullEnergy, NlsGge.Signed.chargeEnergy, hf]
  rw [he]
  exact FourierChart.measurable_fourierDensity β L hL N

/-- Unit diagonal Fourier phases, with ordinary complex planar coordinates. -/
def fourierRotate (N : ℕ) (θ : {n : ℤ // n ∈ fourierModes N} → ℝ)
    (z : FourierCoordinates N) : FourierCoordinates N :=
  fun n => Complex.exp ((θ n : ℂ) * Complex.I) * z n

theorem measurable_fourierRotate (N : ℕ) (θ : {n : ℤ // n ∈ fourierModes N} → ℝ) :
    Measurable (fourierRotate N θ) :=
  NlsGge.NLS38.measurable_twist (fun _ => θ) measurable_const

theorem fourierRotate_volume (N : ℕ) (θ : {n : ℤ // n ∈ fourierModes N} → ℝ) :
    MeasurePreserving (fourierRotate N θ) (volume : Measure (FourierCoordinates N)) volume :=
  NlsGge.NLS38.measurePreserving_twist_const θ

theorem fourierSynthesis_phase (L : ℝ) (N : ℕ) (α : ℝ) (z : FourierCoordinates N) :
    fourierSynthesis L N (fourierRotate N (fun _ => α) z) =
      fun x => Complex.exp ((α : ℂ) * Complex.I) * fourierSynthesis L N z x := by
  funext x
  simp only [fourierSynthesis, fourierRotate, fourierTerm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem fourierSynthesis_translate (L : ℝ) (N : ℕ) (y : ℝ) (z : FourierCoordinates N) :
    fourierSynthesis L N (fourierRotate N (fun n => freq L n * y) z) =
      fun x => fourierSynthesis L N z (x + y) := by
  funext x
  simp only [fourierSynthesis, fourierRotate]
  apply Finset.sum_congr rfl
  intro n _
  unfold fourierTerm
  rw [show Complex.I * (freq L n : ℂ) * ((x + y : ℝ) : ℂ) =
      Complex.I * (freq L n : ℂ) * (x : ℂ) + ((freq L n * y : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_add]
  ring

private theorem phase_unit (α : ℝ) :
    Complex.exp ((α : ℂ) * Complex.I) * conj (Complex.exp ((α : ℂ) * Complex.I)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp

theorem fourierDensity_phase (β : ℕ → ℝ) (L : ℝ) (N : ℕ)
    (hE : FourierEnergySummable β L N) (α : ℝ) (z : FourierCoordinates N) :
    fourierDensity β L N hE (fourierRotate N (fun _ => α) z) = fourierDensity β L N hE z := by
  unfold fourierDensity fullEnergy NlsGge.Signed.chargeEnergy
  rw [fourierSynthesis_phase]
  simp only [periodCharge_phase _ _ _ _ (phase_unit α) (Complex.norm_exp_ofReal_mul_I α)]

theorem fourierDensity_translate (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N) (y : ℝ) (z : FourierCoordinates N) :
    fourierDensity β L N hE (fourierRotate N (fun n => freq L n * y) z) = fourierDensity β L N hE z := by
  have hu := smoothPeriodic_contDiff L (fourierSmooth L hL.ne' N z)
  have hp := (fourierSmooth L hL.ne' N z).property
  change ContDiff ℝ _ (fourierSynthesis L N z) at hu
  change Function.Periodic (fourierSynthesis L N z) L at hp
  unfold fourierDensity fullEnergy NlsGge.Signed.chargeEnergy
  rw [fourierSynthesis_translate]
  simp only [periodCharge_translate _ L _ hu hp y]

private theorem normalizedFourier_map_rotate (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N) (hp : 0 < fourierPartition β L N hE)
    (hf : fourierPartition β L N hE < ⊤)
    (θ : {n : ℤ // n ∈ fourierModes N} → ℝ)
    (hdens : ∀ z, fourierDensity β L N hE (fourierRotate N θ z) = fourierDensity β L N hE z) :
    (normalizedFourierCoordinateMeasure β L N hE hp hf).map (fourierRotate N θ) =
      normalizedFourierCoordinateMeasure β L N hE hp hf := by
  unfold normalizedFourierCoordinateMeasure
  rw [Measure.map_smul _ (measurable_fourierRotate N θ).aemeasurable]
  congr 1
  exact NlsGge.NLS38.map_withDensity_twist (fun _ => θ) measurable_const (fun _ _ => rfl) _
    (measurable_fourierDensity β L hL N hE) (fun z => congrArg ENNReal.ofReal (hdens z))

/-- Actual complete-energy canonical Fourier coordinate law: phase invariance. -/
theorem normalizedFourier_phase (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N) (hp : 0 < fourierPartition β L N hE)
    (hf : fourierPartition β L N hE < ⊤) (α : ℝ) :
    (normalizedFourierCoordinateMeasure β L N hE hp hf).map (fourierRotate N (fun _ => α)) =
      normalizedFourierCoordinateMeasure β L N hE hp hf :=
  normalizedFourier_map_rotate β L hL N hE hp hf _ (fourierDensity_phase β L N hE α)

/-- Actual complete-energy canonical Fourier coordinate law: spatial translation. -/
theorem normalizedFourier_translate (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N) (hp : 0 < fourierPartition β L N hE)
    (hf : fourierPartition β L N hE < ⊤) (y : ℝ) :
    (normalizedFourierCoordinateMeasure β L N hE hp hf).map
      (fourierRotate N (fun n => freq L n * y)) = normalizedFourierCoordinateMeasure β L N hE hp hf :=
  normalizedFourier_map_rotate β L hL N hE hp hf _ (fourierDensity_translate β L hL N hE y)

/-- The smooth synthesis intertwines the genuine phase maps. -/
theorem fourierSmooth_phase (L : ℝ) (hL : 0 < L) (N : ℕ) (α : ℝ) (z : FourierCoordinates N) :
    fourierSmooth L hL.ne' N (fourierRotate N (fun _ => α) z) =
      phaseRotate L α (fourierSmooth L hL.ne' N z) := by
  apply Subtype.ext
  apply SmoothField.ext
  exact fourierSynthesis_phase L N α z

/-- The smooth synthesis intertwines the genuine translation maps. -/
theorem fourierSmooth_translate (L : ℝ) (hL : 0 < L) (N : ℕ) (y : ℝ) (z : FourierCoordinates N) :
    fourierSmooth L hL.ne' N (fourierRotate N (fun n => freq L n * y) z) =
      periodTranslate L y (fourierSmooth L hL.ne' N z) := by
  apply Subtype.ext
  apply SmoothField.ext
  exact fourierSynthesis_translate L N y z

/-- Borel phase invariance of the finite law on the actual smooth field space. -/
theorem smoothFourier_phase (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N) (hp : 0 < fourierPartition β L N hE)
    (hf : fourierPartition β L N hE < ⊤) (α : ℝ) :
    ((normalizedFourierCoordinateMeasure β L N hE hp hf).map
      (fourierSmooth L hL.ne' N)).map (phaseRotate L α) =
    (normalizedFourierCoordinateMeasure β L N hE hp hf).map (fourierSmooth L hL.ne' N) := by
  rw [Measure.map_map (measurable_phaseRotate L α) (measurable_fourierSmooth L hL N)]
  have he : phaseRotate L α ∘ fourierSmooth L hL.ne' N =
      fourierSmooth L hL.ne' N ∘ fourierRotate N (fun _ => α) :=
    funext fun z => (fourierSmooth_phase L hL N α z).symm
  rw [he, ← Measure.map_map (measurable_fourierSmooth L hL N) (measurable_fourierRotate N _),
    normalizedFourier_phase β L hL N hE hp hf α]

/-- Borel translation invariance of the finite law on the actual smooth field space. -/
theorem smoothFourier_translate (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N) (hp : 0 < fourierPartition β L N hE)
    (hf : fourierPartition β L N hE < ⊤) (y : ℝ) :
    ((normalizedFourierCoordinateMeasure β L N hE hp hf).map
      (fourierSmooth L hL.ne' N)).map (periodTranslate L y) =
    (normalizedFourierCoordinateMeasure β L N hE hp hf).map (fourierSmooth L hL.ne' N) := by
  rw [Measure.map_map (measurable_periodTranslate L y) (measurable_fourierSmooth L hL N)]
  have he : periodTranslate L y ∘ fourierSmooth L hL.ne' N =
      fourierSmooth L hL.ne' N ∘ fourierRotate N (fun n => freq L n * y) :=
    funext fun z => (fourierSmooth_translate L hL N y z).symm
  rw [he, ← Measure.map_map (measurable_fourierSmooth L hL N) (measurable_fourierRotate N _),
    normalizedFourier_translate β L hL N hE hp hf y]
end NlsGge.Signed.Periodic.Invariance
