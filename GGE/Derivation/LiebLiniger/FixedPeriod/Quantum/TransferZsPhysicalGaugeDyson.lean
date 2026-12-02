import LiebLiniger.FixedPeriod.Quantum.TransferZsPhysicalGaugeMatrix

/-! The actual normalized rough-L² transfer fundamental solution is the
constant source gauge of the actual ZS Dyson solution on the SAME centered
physical representative. This is not yet the raw-basepoint discriminant or
the infinite kernel-series identity. UNCOMPILED author source. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Quantum
open NlsGge.SpectralFoundations

/-- Conjugation by the monomial source gauge has one matrix entry per slot. -/
private theorem transferGauge_entries (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (!![0, Complex.I; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * M *
      (!![0, 1; -Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
    !![M 1 1, Complex.I * M 1 0; -Complex.I * M 0 1, M 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      mul_assoc, mul_comm, mul_left_comm, Complex.I_mul_I]
  all_goals simp only [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]

/-- The monomial constant gauge moves through each scalar interval integral.
No integrability or exchange of a sum of totalized integrals is assumed. -/
private theorem transferGauge_intervalIntegral (H : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (t : ℝ) (i j : Fin 2) :
    ((!![0, Complex.I; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.of (fun a b => ∫ s in (0 : ℝ)..t, H s a b) *
      (!![0, 1; -Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ)) i j =
        ∫ s in (0 : ℝ)..t,
          ((!![0, Complex.I; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * H s *
            (!![0, 1; -Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ)) i j := by
  rw [transferGauge_entries]
  simp_rw [transferGauge_entries]
  fin_cases i <;> fin_cases j <;>
    simp [intervalIntegral.integral_const_mul]

/-- Constant conjugation of the SAME actual rough-L² ZS Dyson matrix gives
exactly the normalized source transfer Dyson matrix throughout the interval. -/
theorem transferDysonShifted_eq_gauge_zsDyson (L : ℝ) [Fact (0 < L)]
    (ζ : ℂ) (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) L) :
    transferDysonShifted L ζ u t =
      (!![0, Complex.I; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
        genericRoughMatrixDysonTsum32
          (fun s => zsCoefficientComplex (transferIntervalPotential L u)
            (-ζ / 2) (s - L / 2)) t *
        (!![0, 1; -Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; 1, 0]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -Complex.I, 0]
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
    zsCoefficientComplex (transferIntervalPotential L u) (-ζ / 2) (s - L / 2)
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℂ := genericRoughMatrixDysonTsum32 B
  have hB : ∀ i j, IntervalIntegrable (fun s => B s i j) volume 0 L := by
    intro i j
    fin_cases i <;> fin_cases j
    · change IntervalIntegrable (fun _ : ℝ => -Complex.I * (-ζ / 2)) volume 0 L
      exact intervalIntegrable_const
    · change IntervalIntegrable (fun s => Complex.I * transferIntervalPotential L u (s - L / 2)) volume 0 L
      have h := shiftedTransferSystemCoefficient_intervalIntegrable L ζ u 1 0
      change IntervalIntegrable (fun s => transferIntervalPotential L u (s - L / 2)) volume 0 L at h
      exact h.const_mul Complex.I
    · change IntervalIntegrable (fun s => -Complex.I * star (transferIntervalPotential L u (s - L / 2))) volume 0 L
      have h := shiftedTransferSystemCoefficient_intervalIntegrable L ζ u 0 1
      change IntervalIntegrable (fun s => star (transferIntervalPotential L u (s - L / 2))) volume 0 L at h
      exact h.const_mul (-Complex.I)
    · change IntervalIntegrable (fun _ : ℝ => Complex.I * (-ζ / 2)) volume 0 L
      exact intervalIntegrable_const
  have hspec := genericRoughMatrixDysonTsum_wellPosed32 B L (Fact.out : 0 < L).le hB
  have hF : ContinuousOn F (Icc (0 : ℝ) L) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hspec.1 i j
  have hG : ContinuousOn (fun s => P * F s * Q) (Icc (0 : ℝ) L) := by
    fun_prop
  have hpq : P * Q = 1 := transferZsGauge_mul_inv
  have hqp : Q * P = 1 := transferZsGauge_inv_mul
  have hcoef (s : ℝ) : P * B s * Q = shiftedTransferSystemCoefficient L ζ u s := by
    exact transferSystemCoefficient_eq_gauge_zs L ζ u (s - L / 2)
  have hproduct (s : ℝ) : P * (B s * F s) * Q =
      shiftedTransferSystemCoefficient L ζ u s * (P * F s * Q) := by
    rw [← hcoef s]
    symm
    calc
      (P * B s * Q) * (P * F s * Q) = P * B s * (Q * P) * F s * Q := by noncomm_ring
      _ = P * (B s * F s) * Q := by rw [hqp]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hVolterra : ∀ v ∈ Icc (0 : ℝ) L, ∀ i j,
      (P * F v * Q) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        ∫ s in (0 : ℝ)..v,
          (shiftedTransferSystemCoefficient L ζ u s * (P * F s * Q)) i j := by
    intro v hv i j
    have hmat : F v = 1 + Matrix.of (fun a b => ∫ s in (0 : ℝ)..v, (B s * F s) a b) := by
      ext a b
      exact hspec.2 v hv a b
    rw [hmat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hpq, Matrix.add_apply]
    rw [transferGauge_intervalIntegral]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) (hproduct s)
  have h := transferDysonShifted_unique L ζ u (fun s => P * F s * Q) hG hVolterra t ht
  exact h.symm

/-- Trace-level consequence for the same centered L² representative and
normalized matrices; raw-basepoint discriminant identification is separate. -/
theorem transferDysonTrace_eq_centered_zsDyson_trace (L : ℝ) [Fact (0 < L)]
    (ζ : ℂ) (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    transferDysonTrace L ζ u = Matrix.trace (genericRoughMatrixDysonTsum32
      (fun s => zsCoefficientComplex (transferIntervalPotential L u) (-ζ / 2) (s - L / 2)) L) := by
  rw [transferDysonTrace, transferDysonShifted_eq_gauge_zsDyson L ζ u L
    ⟨(Fact.out : 0 < L).le, le_rfl⟩]
  exact transferZsGauge_trace _

end LiebLiniger.FixedPeriod.Quantum
