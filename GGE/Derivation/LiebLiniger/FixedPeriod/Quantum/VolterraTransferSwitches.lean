import LiebLiniger.FixedPeriod.Quantum.VolterraTransferInteraction
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Exact source interaction phases and actual even-switch regrouping. The
coefficient pairing with the literal separately symmetrized KA/KD operators is
not assumed and remains a separate finite-dimensional Fubini obligation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
open NlsGge.SpectralFoundations

theorem transferInverseFreeWeight_zero (ζ : ℂ) (t : ℝ) :
    transferInverseFreeWeight ζ t 0 = Complex.exp (Complex.I * ζ * (t : ℂ) / 2) := by
  unfold transferInverseFreeWeight
  congr 1
  simp [transferFreeRate, smul_eq_mul]
  ring

theorem transferInverseFreeWeight_one (ζ : ℂ) (t : ℝ) :
    transferInverseFreeWeight ζ t 1 = Complex.exp (-Complex.I * ζ * (t : ℂ) / 2) := by
  unfold transferInverseFreeWeight
  congr 1
  simp [transferFreeRate, smul_eq_mul]
  ring

variable (L : ℝ) [Fact (0 < L)]

/-- Row one switches with exp(+iζt) times the SAME conjugate potential. -/
theorem transferInteractionCoefficient_zero_one (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (t : ℝ) :
    transferInteractionCoefficient L ζ u t 0 1 =
      Complex.exp (Complex.I * ζ * (t : ℂ)) *
        conj (transferIntervalPotential L u (t - L / 2)) := by
  change transferInverseFreeWeight ζ t 0 *
    conj (transferIntervalPotential L u (t - L / 2)) / transferInverseFreeWeight ζ t 1 = _
  rw [transferInverseFreeWeight_zero, transferInverseFreeWeight_one]
  calc
    _ = (Complex.exp (Complex.I * ζ * (t : ℂ) / 2) /
        Complex.exp (-Complex.I * ζ * (t : ℂ) / 2)) *
          conj (transferIntervalPotential L u (t - L / 2)) := by ring
    _ = Complex.exp (Complex.I * ζ * (t : ℂ) / 2 -
        (-Complex.I * ζ * (t : ℂ) / 2)) *
          conj (transferIntervalPotential L u (t - L / 2)) := by rw [Complex.exp_sub]
    _ = _ := by congr 2 <;> ring

/-- Row two switches with exp(-iζt) times the SAME potential. -/
theorem transferInteractionCoefficient_one_zero (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (t : ℝ) :
    transferInteractionCoefficient L ζ u t 1 0 =
      Complex.exp (-Complex.I * ζ * (t : ℂ)) *
        transferIntervalPotential L u (t - L / 2) := by
  change transferInverseFreeWeight ζ t 1 *
    transferIntervalPotential L u (t - L / 2) / transferInverseFreeWeight ζ t 0 = _
  rw [transferInverseFreeWeight_zero, transferInverseFreeWeight_one]
  calc
    _ = (Complex.exp (-Complex.I * ζ * (t : ℂ) / 2) /
        Complex.exp (Complex.I * ζ * (t : ℂ) / 2)) *
          transferIntervalPotential L u (t - L / 2) := by ring
    _ = Complex.exp (-Complex.I * ζ * (t : ℂ) / 2 -
        Complex.I * ζ * (t : ℂ) / 2) *
          transferIntervalPotential L u (t - L / 2) := by rw [Complex.exp_sub]
    _ = _ := by congr 2 <;> ring

/-- The actual row-one two-switch phase has the source x-y sign. -/
theorem transferInteractionCoefficient_pair_A (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x y : ℝ) :
    transferInteractionCoefficient L ζ u (x + L / 2) 0 1 *
      transferInteractionCoefficient L ζ u (y + L / 2) 1 0 =
      Complex.exp (Complex.I * ζ * ((x - y : ℝ) : ℂ)) *
        conj (transferIntervalPotential L u x) * transferIntervalPotential L u y := by
  rw [transferInteractionCoefficient_zero_one, transferInteractionCoefficient_one_zero]
  have hx : x + L / 2 - L / 2 = x := by ring
  have hy : y + L / 2 - L / 2 = y := by ring
  rw [hx, hy]
  have he : Complex.exp (Complex.I * ζ * ((x + L / 2 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ζ * ((y + L / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ζ * ((x - y : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = (Complex.exp (Complex.I * ζ * ((x + L / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ζ * ((y + L / 2 : ℝ) : ℂ))) *
        conj (transferIntervalPotential L u x) * transferIntervalPotential L u y := by ring
    _ = _ := by rw [he]

/-- Row-two uses the same x-y sign when x is the earlier switch. -/
theorem transferInteractionCoefficient_pair_D (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x y : ℝ) :
    transferInteractionCoefficient L ζ u (y + L / 2) 1 0 *
      transferInteractionCoefficient L ζ u (x + L / 2) 0 1 =
      Complex.exp (Complex.I * ζ * ((x - y : ℝ) : ℂ)) *
        conj (transferIntervalPotential L u x) * transferIntervalPotential L u y := by
  rw [mul_comm]
  exact transferInteractionCoefficient_pair_A L ζ u x y

/-- The actual interaction series is summable before regrouping by switches. -/
theorem transferInteractionDyson_summable (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i j : Fin 2) :
    Summable (fun n => genericRoughMatrixDysonTerm32
      (transferInteractionCoefficient L ζ u) n L i j) := by
  let B := transferInteractionCoefficient L ζ u
  let q := genericRoughMatrixEntryMajorant32 B
  have hB := transferInteractionCoefficient_intervalIntegrable L ζ u
  exact summable_genericRoughMatrixDysonTerm32 B q L
    (intervalIntegrable_genericRoughMatrixEntryMajorant32 B L hB)
    (genericRoughMatrixEntryMajorant_nonneg32 B)
    (fun s _ => genericRoughMatrixEntrySup_le_majorant32 B s)
    L ⟨(Fact.out : 0 < L).le, le_rfl⟩ i j

/-- Odd diagonal terms are removed from the actual summable series. -/
theorem transferInteractionDyson_diagonal_tsum_even (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i : Fin 2) :
    genericRoughMatrixDysonTsum32 (transferInteractionCoefficient L ζ u) L i i =
      ∑' r, genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L i i := by
  let f : ℕ → ℂ := fun n =>
    genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) n L i i
  have he : Summable (fun k => f (2*k)) :=
    (transferInteractionDyson_summable L ζ u i i).comp_injective (by
      intro a b hab
      omega)
  have hozero (k : ℕ) : f (2*k+1) = 0 := by
    have h := transferInteractionDyson_odd_diagonal_zero L ζ u k L
    fin_cases i
    · exact h.1
    · exact h.2
  have ho : HasSum (fun k => f (2*k+1)) 0 := by
    simp only [hozero]
    exact hasSum_zero
  have h := he.hasSum.even_add_odd ho
  simpa only [add_zero, f, genericRoughMatrixDysonTsum32] using h.tsum_eq

/-- Actual free factors times even-switch series. This is not yet the literal
KA/KD operator pairing; that final finite-integral bridge remains separate. -/
theorem transferDysonTrace_eq_evenInteractionSeries (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    transferDysonTrace L ζ u =
      Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
        (∑' r, genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 0 0) +
      Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
        (∑' r, genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*r) L 1 1) := by
  have heq := transferInteractionState_eq_dyson L ζ u L ⟨(Fact.out : 0 < L).le, le_rfl⟩
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) heq
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) heq
  change transferInverseFreeWeight ζ L 0 * transferDysonShifted L ζ u L 0 0 = _ at h0
  change transferInverseFreeWeight ζ L 1 * transferDysonShifted L ζ u L 1 1 = _ at h1
  have hw0 : Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) * transferInverseFreeWeight ζ L 0 = 1 := by
    rw [transferInverseFreeWeight_zero, ← Complex.exp_add]
    convert Complex.exp_zero using 1 <;> ring
  have hw1 : Complex.exp (Complex.I * ζ * (L : ℂ) / 2) * transferInverseFreeWeight ζ L 1 = 1 := by
    rw [transferInverseFreeWeight_one, ← Complex.exp_add]
    convert Complex.exp_zero using 1 <;> ring
  have hX0 := congrArg (fun z => Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) * z) h0
  have hX1 := congrArg (fun z => Complex.exp (Complex.I * ζ * (L : ℂ) / 2) * z) h1
  rw [← mul_assoc, hw0, one_mul, transferInteractionDyson_diagonal_tsum_even] at hX0
  rw [← mul_assoc, hw1, one_mul, transferInteractionDyson_diagonal_tsum_even] at hX1
  simp only [transferDysonTrace, Matrix.trace_fin_two]
  rw [hX0, hX1]

end LiebLiniger.FixedPeriod.Quantum
