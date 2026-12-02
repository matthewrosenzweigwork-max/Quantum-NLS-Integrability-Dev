import LiebLiniger.FixedPeriod.Quantum.PeriodSpectralMonodromy
import LiebLiniger.FixedPeriod.Quantum.TransferZsPhysicalGaugeDyson

/-! General-period trace bridge for the SAME physical L² field. The literal
centered interval representative is AE equal to the raw periodic representative,
then genuine Dyson propagation and trace cyclicity remove the basepoint shift. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum

/-- Right multiplication has the stated initial matrix; integrability precedes
the finite-sum and integral exchanges. -/
private theorem roughDyson_right_matrix_volterra
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hB : ∀ i j, IntervalIntegrable (fun s => B s i j) volume 0 T)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T)
    (i j : Fin 2) :
    (genericRoughMatrixDysonTsum32 B t * M) i j = M i j +
      ∫ s in (0 : ℝ)..t,
        (B s * (genericRoughMatrixDysonTsum32 B s * M)) i j := by
  let X := genericRoughMatrixDysonTsum32 B
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hInt (k : Fin 2) : IntervalIntegrable (fun s => (B s * X s) i k) volume 0 t :=
    (intervalIntegrable_genericRoughMatrixProduct32 B X T hT hB
      (roughDyson_continuousOn B T hT hB) i k).mono_set hsub
  have hX : X t = (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Matrix.of (fun i k => ∫ s in (0 : ℝ)..t, (B s * X s) i k) := by
    ext i k
    exact (genericRoughMatrixDysonTsum_wellPosed32 B T hT hB).2 t ht i k
  have hSum : (∑ k : Fin 2, (∫ s in (0 : ℝ)..t, (B s * X s) i k) * M k j) =
      ∫ s in (0 : ℝ)..t, ∑ k : Fin 2, (B s * X s) i k * M k j := by
    simp_rw [← intervalIntegral.integral_mul_const]
    exact (intervalIntegral.integral_finsetSum
      (fun k _ => (hInt k).mul_const (M k j))).symm
  change (X t * M) i j = M i j + ∫ s in (0 : ℝ)..t, (B s * (X s * M)) i j
  rw [hX, Matrix.add_mul, Matrix.one_mul]
  change M i j + (∑ k : Fin 2, (∫ s in (0 : ℝ)..t, (B s * X s) i k) * M k j) = _
  rw [hSum]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  exact congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N i j)
    (Matrix.mul_assoc (B s) (X s) M)

/-- The actual rough propagator factors at any nonnegative intermediate time.
Both factors solve the same shifted Volterra equation with initial X(a). -/
private theorem roughDyson_concatenation
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a T : ℝ) (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hB : ∀ i j, IntervalIntegrable (fun s => B s i j) volume 0 (a+T)) :
    genericRoughMatrixDysonTsum32 B (a+T) =
      genericRoughMatrixDysonTsum32 (fun s => B (s+a)) T *
        genericRoughMatrixDysonTsum32 B a := by
  let X := genericRoughMatrixDysonTsum32 B
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s => B (s+a)
  let Y := genericRoughMatrixDysonTsum32 C
  have haT : 0 ≤ a+T := add_nonneg ha hT
  have hac : a ∈ uIcc (0 : ℝ) (a+T) := by
    rw [uIcc_of_le haT]
    exact ⟨ha, le_add_of_nonneg_right hT⟩
  have hC : ∀ i j, IntervalIntegrable (fun s => C s i j) volume 0 T := by
    intro i j
    have h := ((hB i j).mono_set (uIcc_subset_uIcc hac right_mem_uIcc)).comp_add_right a
    change IntervalIntegrable (fun s => B (s+a) i j) volume 0 T
    convert h using 1 <;> ring
  have hX := roughDyson_continuousOn B (a+T) haT hB
  have hY := roughDyson_continuousOn C T hT hC
  have hF : ContinuousOn (fun t => X (t+a)) (Icc (0 : ℝ) T) :=
    hX.comp (continuous_id.add continuous_const).continuousOn (by
      intro t ht
      constructor <;> linarith [ht.1, ht.2])
  have hG : ContinuousOn (fun t => Y t * X a) (Icc (0 : ℝ) T) :=
    hY.mul continuousOn_const
  have hVF : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j,
      X (t+a) i j = X a i j +
        ∫ s in (0 : ℝ)..t, (C s * X (s+a)) i j := by
    intro t ht i j
    let P : ℝ → ℂ := fun s => (B s * X s) i j
    have hP : IntervalIntegrable P volume 0 (a+T) :=
      intervalIntegrable_genericRoughMatrixProduct32 B X (a+T) haT hB hX i j
    have hta : t+a ∈ Icc (0 : ℝ) (a+T) := by
      constructor <;> linarith [ht.1, ht.2]
    have htac : t+a ∈ uIcc (0 : ℝ) (a+T) := by
      simpa only [uIcc_of_le haT] using hta
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hP.mono_set (uIcc_subset_uIcc left_mem_uIcc hac))
      (hP.mono_set (uIcc_subset_uIcc hac htac))
    have hwp := (genericRoughMatrixDysonTsum_wellPosed32 B (a+T) haT hB).2
    have hXt := hwp (t+a) hta i j
    have hXa := hwp a (by simpa only [uIcc_of_le haT] using hac) i j
    change X (t+a) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
      ∫ s in (0 : ℝ)..(t+a), P s at hXt
    change X a i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
      ∫ s in (0 : ℝ)..a, P s at hXa
    have hshift : (∫ s in (0 : ℝ)..t, P (s+a)) = ∫ s in a..(t+a), P s := by
      simpa only [zero_add] using
        intervalIntegral.integral_comp_add_right (f := P) (a := (0 : ℝ)) (b := t) a
    change X (t+a) i j = X a i j + ∫ s in (0 : ℝ)..t, P (s+a)
    rw [hshift, hXt, hXa, ← hadd]
    ring
  have hVG : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j,
      (Y t * X a) i j = X a i j +
        ∫ s in (0 : ℝ)..t, (C s * (Y s * X a)) i j := by
    intro t ht i j
    exact roughDyson_right_matrix_volterra C T hT hC (X a) t ht i j
  have heq := genericRoughMatrixVolterra_same_initial_unique32 C T hT hC (X a)
    (fun t => X (t+a)) (fun t => Y t * X a) hF hG hVF hVG
  simpa only [X, Y, C, add_comm T a] using heq T ⟨hT, le_rfl⟩

/-- At an arbitrary positive physical period, the two half-period
propagators appear in reverse order; cyclicity gives equality of full traces. -/
private theorem roughDyson_periodic_half_shift_trace_L
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (L : ℝ) (hL : 0 < L)
    (hperiod : Function.Periodic B L)
    (hB : ∀ i j, IntervalIntegrable (fun s => B s i j) volume 0 L)
    (hC : ∀ i j, IntervalIntegrable (fun s => B (s-L/2) i j) volume 0 L) :
    Matrix.trace (genericRoughMatrixDysonTsum32 (fun s => B (s-L/2)) L) =
      Matrix.trace (genericRoughMatrixDysonTsum32 B L) := by
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s => B (s-L/2)
  have hBC : (fun s => B (s+L/2)) = C := by
    funext s
    change B (s+L/2) = B (s-L/2)
    convert hperiod (s-L/2) using 1 <;> congr 1 <;> ring
  have hCB : (fun s => C (s+L/2)) = B := by
    funext s
    change B (s+L/2-L/2) = B s
    rw [add_sub_cancel_right]
  have hB' : ∀ i j, IntervalIntegrable (fun s => B s i j) volume 0 (L/2+L/2) := by
    simpa only [show L/2+L/2 = L by ring] using hB
  have hC' : ∀ i j, IntervalIntegrable (fun s => C s i j) volume 0 (L/2+L/2) := by
    simpa only [show L/2+L/2 = L by ring] using hC
  have hsplitB := roughDyson_concatenation B (L/2) (L/2) (by positivity) (by positivity) hB'
  have hsplitC := roughDyson_concatenation C (L/2) (L/2) (by positivity) (by positivity) hC'
  rw [show L/2+L/2 = L by ring] at hsplitB hsplitC
  rw [hBC] at hsplitB
  rw [hCB] at hsplitC
  change Matrix.trace (genericRoughMatrixDysonTsum32 C L) = _
  rw [hsplitC, hsplitB]
  exact Matrix.trace_mul_comm _ _

/-- Genuine AE coefficient equality on a physical period; the centered L²
pullback is of the SAME circle field, with its unnormalized physical volume. -/
theorem periodCentered_raw_coefficient_ae
    (L : ℝ) [Fact (0 < L)]
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) :
    (fun t => periodRawCoefficient L u z (t-L/2)) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) L)]
      (fun t => zsCoefficientComplex (transferIntervalPotential L u) z (t-L/2)) := by
  have hshift : Measure.QuasiMeasurePreserving (fun t : ℝ => t-L/2)
      (volume.restrict (Ioc (0 : ℝ) L)) (transferIntervalMeasure L) := by
    have h : Measure.QuasiMeasurePreserving (fun t : ℝ => t-L/2)
        (volume : Measure ℝ) (volume : Measure ℝ) := by
      simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right (volume : Measure ℝ) (-(L/2))).quasiMeasurePreserving
    apply h.restrict
    intro t ht
    change -L/2 ≤ t-L/2 ∧ t-L/2 ≤ L/2
    constructor <;> linarith [ht.1, ht.2]
  have hu : transferIntervalPotential L u =ᵐ[transferIntervalMeasure L]
      fun t : ℝ => u (t : AddCircle L) := circleToIntervalL2_coeFn L u
  have h := hshift.ae_eq_comp hu
  filter_upwards [h] with t ht
  change transferIntervalPotential L u (t-L/2) = u ((t-L/2 : ℝ) : AddCircle L) at ht
  change zsCoefficientComplex (periodRawPotential L u) z (t-L/2) =
    zsCoefficientComplex (transferIntervalPotential L u) z (t-L/2)
  simp only [zsCoefficientComplex, periodRawPotential]
  rw [ht]

/-- The two genuinely L¹ Dyson coefficients agree on the physical cell and
therefore define the same full normalized state, with no representative choice. -/
private theorem roughDyson_eq_of_ae_on_period
    (B C : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hB : ∀ i j, IntervalIntegrable (fun s => B s i j) volume 0 L)
    (hC : ∀ i j, IntervalIntegrable (fun s => C s i j) volume 0 L)
    (hBC : B =ᵐ[volume.restrict (Ioc (0 : ℝ) L)] C) :
    EqOn (genericRoughMatrixDysonTsum32 B) (genericRoughMatrixDysonTsum32 C)
      (Icc (0 : ℝ) L) := by
  have hX := roughDyson_continuousOn B L hL hB
  apply genericRoughMatrixVolterraSolution_eq_Dyson32 C L hL hC
    (genericRoughMatrixDysonTsum32 B) hX
  intro t ht i j
  rw [(genericRoughMatrixDysonTsum_wellPosed32 B L hL hB).2 t ht i j]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  have hAE := hBC.filter_mono (ae_mono
    (Measure.restrict_mono (show Ioc (0 : ℝ) t ⊆ Ioc (0 : ℝ) L from
      fun s hs => ⟨hs.1, hs.2.trans ht.2⟩) le_rfl))
  filter_upwards [hAE] with s hs
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
    (M * genericRoughMatrixDysonTsum32 B s) i j) hs

/-- The actual transfer Dyson trace equals the raw physical discriminant for
exactly the same field and source spectral parameter −ζ/2. -/
theorem periodTransferDysonTrace_eq_rawDiscriminant
    (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (ζ : ℂ) :
    transferDysonTrace L ζ u = periodRawDiscriminant L u (-ζ/2) := by
  let z : ℂ := -ζ/2
  let R := periodRawCoefficient L u z
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => R (t-L/2)
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t => zsCoefficientComplex (transferIntervalPotential L u) z (t-L/2)
  have hL : 0 < L := Fact.out
  have hperiod : Function.Periodic R L := by
    intro t
    simp only [R, periodRawCoefficient, zsCoefficientComplex,
      periodRawPotential, AddCircle.coe_add_period]
  have hR : ∀ i j, IntervalIntegrable (fun t => R t i j) volume 0 L := by
    intro i j
    simpa only [R, zero_add] using periodRawCoefficient_intervalIntegrable L u z 0 i j
  have hB : ∀ i j, IntervalIntegrable (fun t => B t i j) volume 0 L := by
    intro i j
    have h := (periodRawCoefficient_intervalIntegrable L u z (-(L/2)) i j).comp_add_right (-(L/2))
    change IntervalIntegrable (fun t => periodRawCoefficient L u z (t-L/2) i j) volume 0 L
    convert h using 1 <;> ring
  have hBC : B =ᵐ[volume.restrict (Ioc (0 : ℝ) L)] C :=
    periodCentered_raw_coefficient_ae L u z
  have hC : ∀ i j, IntervalIntegrable (fun t => C t i j) volume 0 L := by
    intro i j
    apply (hB i j).congr_ae
    rw [uIoc_of_le hL.le]
    filter_upwards [hBC] with t ht
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) ht
  have heq := roughDyson_eq_of_ae_on_period B C L hL.le hB hC hBC
  have hend := heq (x := L) ⟨hL.le, le_rfl⟩
  calc
    transferDysonTrace L ζ u = Matrix.trace (genericRoughMatrixDysonTsum32 C L) :=
      transferDysonTrace_eq_centered_zsDyson_trace L ζ u
    _ = Matrix.trace (genericRoughMatrixDysonTsum32 B L) := by rw [hend]
    _ = Matrix.trace (genericRoughMatrixDysonTsum32 R L) :=
      roughDyson_periodic_half_shift_trace_L R L hL hperiod hR hB
    _ = periodRawDiscriminant L u z := rfl
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
