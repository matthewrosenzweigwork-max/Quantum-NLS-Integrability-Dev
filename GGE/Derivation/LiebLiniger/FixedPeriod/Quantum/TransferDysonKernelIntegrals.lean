import LiebLiniger.FixedPeriod.Quantum.TransferOrderedKernelIntegrals

/-! Actual finite even Dyson endpoints equal the literal two source kernels.
Every L¹ hypothesis of the generic ordered-product bridge is realized by the
SAME physical L² potential and the genuine interaction coefficient. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
open NlsGge.SpectralFoundations

/-- The second starting row has the reversed chronological pair. -/
theorem scalarOffDiagonalDyson_pair_centered11 (a b : ℝ → ℂ) (α : ℝ)
    (r : ℕ) (t : ℝ) :
    genericRoughMatrixDysonTerm32 (scalarOffDiagonalCoefficient a b α) (2*r+2) (t-α) 1 1 =
      ∫ s in α..t, a s * (∫ v in α..s, b v *
        genericRoughMatrixDysonTerm32 (scalarOffDiagonalCoefficient a b α) (2*r) (v-α) 1 1) := by
  have h := (genericOffDiagonalDyson_pair_recurrence32
    (scalarOffDiagonalCoefficient a b α)
    (fun s => by simp [scalarOffDiagonalCoefficient]) r (t-α)).2
  rw [h, integral_zero_lower_shift]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  have hsα : s - α + α = s := by ring
  change a (s-α+α) * _ = a s * _
  rw [hsα]
  apply congrArg (fun z : ℂ => a s * z)
  rw [integral_zero_lower_shift]
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only
  have hvα : v - α + α = v := by ring
  change b (v-α+α) * _ = b v * _
  rw [hvα]

theorem scalarOffDiagonalDyson_even11_eq_orderedIntegral (a b : ℝ → ℂ) (α β : ℝ)
    (ha : Integrable a (volume.restrict (Icc α β)))
    (hb : Integrable b (volume.restrict (Icc α β))) (r : ℕ) :
    ∀ t ∈ Icc α β,
      genericRoughMatrixDysonTerm32 (scalarOffDiagonalCoefficient a b α) (2*r) (t-α) 1 1 =
        orderedAlternatingIntegral (volume.restrict (Icc α β)) b a (2*r) t := by
  induction r with
  | zero =>
      intro t ht
      simp only [mul_zero, genericRoughMatrixDysonTerm32, orderedAlternatingIntegral_zero]
      rfl
  | succ r ih =>
      intro t ht
      rw [show 2*(r+1) = 2*r+2 by omega,
        scalarOffDiagonalDyson_pair_centered11,
        orderedAlternatingIntegral_pair_interval b a α β hb ha r t ht]
      apply intervalIntegral.integral_congr_Ioo_of_le ht.1
      intro s hs
      dsimp only
      apply congrArg (fun z : ℂ => a s * z)
      apply intervalIntegral.integral_congr_Ioo_of_le hs.1.le
      intro v hv
      dsimp only
      rw [ih v ⟨hv.1.le, hv.2.le.trans (hs.2.le.trans ht.2)⟩]

variable (L : ℝ) [Fact (0 < L)]

/-- The chronological first-switch function is genuinely L¹ on the source J. -/
theorem transferChronologicalA_integrable (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Integrable (transferChronologicalA L ζ u) (transferIntervalMeasure L) := by
  have h := (transferInteractionCoefficient_intervalIntegrable L ζ u 1 0).comp_add_right (L/2)
  have hi : IntervalIntegrable (transferChronologicalA L ζ u) volume (-L/2) (L/2) := by
    change IntervalIntegrable (fun x => transferInteractionCoefficient L ζ u (x+L/2) 1 0)
      volume (-L/2) (L/2)
    convert h using 1 <;> ring
  have hl : -L/2 ≤ L/2 := by linarith [Fact.out (p := 0 < L)]
  simpa only [transferIntervalMeasure, IntegrableOn] using
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mp hi

/-- The chronological second-switch function is genuinely L¹ on the same J. -/
theorem transferChronologicalB_integrable (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Integrable (transferChronologicalB L ζ u) (transferIntervalMeasure L) := by
  have h := (transferInteractionCoefficient_intervalIntegrable L ζ u 0 1).comp_add_right (L/2)
  have hi : IntervalIntegrable (transferChronologicalB L ζ u) volume (-L/2) (L/2) := by
    change IntervalIntegrable (fun x => transferInteractionCoefficient L ζ u (x+L/2) 0 1)
      volume (-L/2) (L/2)
    convert h using 1 <;> ring
  have hl : -L/2 ≤ L/2 := by linarith [Fact.out (p := 0 < L)]
  simpa only [transferIntervalMeasure, IntegrableOn] using
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mp hi

/-- The source interaction coefficient realizes the generic literal off-diagonal matrix. -/
theorem transferInteractionCoefficient_eq_scalarOffDiagonal (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    scalarOffDiagonalCoefficient (transferChronologicalA L ζ u) (transferChronologicalB L ζ u)
      (-L/2) = transferInteractionCoefficient L ζ u := by
  funext t
  have ht : t + (-L/2) + L/2 = t := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarOffDiagonalCoefficient, transferChronologicalA, transferChronologicalB,
      ht, transferInteractionCoefficient]

/-- No analytic provider premise remains in the actual row-one ordered identity. -/
theorem transferInteractionDyson_even00_eq_orderedIntegral (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (r : ℕ) :
    genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 0 0 =
      orderedAlternatingIntegral (transferIntervalMeasure L)
        (transferChronologicalA L ζ u) (transferChronologicalB L ζ u) (2*r) (L/2) := by
  have hl : -L/2 ≤ L/2 := by linarith [Fact.out (p := 0 < L)]
  have he : L/2 - (-L/2) = L := by ring
  have h := scalarOffDiagonalDyson_even_eq_orderedIntegral
    (transferChronologicalA L ζ u) (transferChronologicalB L ζ u) (-L/2) (L/2)
    (transferChronologicalA_integrable L ζ u) (transferChronologicalB_integrable L ζ u)
    r (L/2) ⟨hl, le_rfl⟩
  rw [transferInteractionCoefficient_eq_scalarOffDiagonal, he] at h
  exact h

/-- No analytic provider premise remains in the actual row-two ordered identity. -/
theorem transferInteractionDyson_even11_eq_orderedIntegral (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (r : ℕ) :
    genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 1 1 =
      orderedAlternatingIntegral (transferIntervalMeasure L)
        (transferChronologicalB L ζ u) (transferChronologicalA L ζ u) (2*r) (L/2) := by
  have hl : -L/2 ≤ L/2 := by linarith [Fact.out (p := 0 < L)]
  have he : L/2 - (-L/2) = L := by ring
  have h := scalarOffDiagonalDyson_even11_eq_orderedIntegral
    (transferChronologicalA L ζ u) (transferChronologicalB L ζ u) (-L/2) (L/2)
    (transferChronologicalA_integrable L ζ u) (transferChronologicalB_integrable L ζ u)
    r (L/2) ⟨hl, le_rfl⟩
  rw [transferInteractionCoefficient_eq_scalarOffDiagonal, he] at h
  exact h

/-- Actual finite row-one even Dyson endpoint equals the literal original KA integral. -/
theorem transferInteractionDyson_even00_eq_kernelA_integral (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (r : ℕ) :
    Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
      genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 0 0 =
      ∫ z, (∏ i, conj (transferIntervalPotential L u (z.1 i))) *
        transferKernelA L ζ r z * (∏ i, transferIntervalPotential L u (z.2 i))
        ∂transferKernelMeasure L r := by
  rw [transferInteractionDyson_even00_eq_orderedIntegral]
  exact transferOrderedIntegral_A_eq_kernelIntegral L ζ u r

/-- Actual finite row-two even Dyson endpoint equals the literal original KD integral. -/
theorem transferInteractionDyson_even11_eq_kernelD_integral (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (r : ℕ) :
    Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
      genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 1 1 =
      ∫ z, (∏ i, conj (transferIntervalPotential L u (z.1 i))) *
        transferKernelD L ζ r z * (∏ i, transferIntervalPotential L u (z.2 i))
        ∂transferKernelMeasure L r := by
  rw [transferInteractionDyson_even11_eq_orderedIntegral]
  exact transferOrderedIntegral_D_eq_kernelIntegral L ζ u r

end LiebLiniger.FixedPeriod.Quantum
