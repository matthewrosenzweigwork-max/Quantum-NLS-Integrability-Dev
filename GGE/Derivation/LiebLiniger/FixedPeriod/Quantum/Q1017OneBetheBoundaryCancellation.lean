import LiebLiniger.FixedPeriod.Quantum.Q1017OneBetheOneSlotAction

/-! Source one-particle transfer boundary cancellation. The A/D values are
exactly the evaluated one-slot source terms, and periodicity is the literal
N=1 Bethe equation. This is a scalar step toward the SAME physical transfer
operator, not an all-N Bethe eigenvalue or completeness theorem. SOURCE ONLY. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- After the literal A and D source one-slot integrations, the only boundary
residual cancels by the actual one-particle Bethe equation exp(i k L)=1.
Nonreal ζ is the original domain and earns the denominator. -/
theorem q1017OneBethe_source_boundary_cancellation (ε k x : ℝ) (ζ : ℂ)
    (hz : ζ.im ≠ 0) (hBethe : Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) = 1) :
    Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
      (q1017OneBetheIntervalWave L k x + (ε : ℂ) *
        (((Real.sqrt L : ℂ)⁻¹ * Complex.exp (Complex.I * ζ * (x : ℂ))) *
          ((Complex.exp (Complex.I * ((k : ℂ) - ζ) * (x : ℂ)) -
            Complex.exp (Complex.I * ((k : ℂ) - ζ) * ((-L / 2 : ℝ) : ℂ))) /
              (Complex.I * ((k : ℂ) - ζ))))) +
    Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
      (q1017OneBetheIntervalWave L k x + (ε : ℂ) *
        (((Real.sqrt L : ℂ)⁻¹ * Complex.exp (Complex.I * ζ * (x : ℂ))) *
          ((Complex.exp (Complex.I * ((k : ℂ) - ζ) * ((L / 2 : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((k : ℂ) - ζ) * (x : ℂ))) /
              (Complex.I * ((k : ℂ) - ζ))))) =
    (Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
        (1 + Complex.I * (ε : ℂ) / (ζ - (k : ℂ))) +
      Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
        (1 - Complex.I * (ε : ℂ) / (ζ - (k : ℂ)))) *
      q1017OneBetheIntervalWave L k x := by
  have hz' : ζ - (k : ℂ) ≠ 0 := by
    intro h
    have he : ζ = (k : ℂ) := sub_eq_zero.mp h
    apply hz
    rw [he, Complex.ofReal_im]
  have hd : Complex.I * ((k : ℂ) - ζ) ≠ 0 := by
    apply mul_ne_zero Complex.I_ne_zero
    intro h
    exact hz' (by linear_combination -h)
  let A := Complex.exp (-Complex.I * ζ * (L : ℂ) / 2)
  let D := Complex.exp (Complex.I * ζ * (L : ℂ) / 2)
  let X := Complex.exp (Complex.I * ζ * (x : ℂ))
  let P := Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))
  let Ex := Complex.exp (Complex.I * ((k : ℂ) - ζ) * (x : ℂ))
  let Ea := Complex.exp (Complex.I * ((k : ℂ) - ζ) * ((-L / 2 : ℝ) : ℂ))
  let Eb := Complex.exp (Complex.I * ((k : ℂ) - ζ) * ((L / 2 : ℝ) : ℂ))
  let q : ℂ := (Real.sqrt L : ℂ)⁻¹
  let δ : ℂ := Complex.I * ((k : ℂ) - ζ)
  have hp : X * Ex = P := by
    dsimp only [X, Ex, P]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hA : A * Ea = Complex.exp (Complex.I * ((k : ℂ) * ((-L / 2 : ℝ) : ℂ))) := by
    dsimp only [A, Ea]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hD : D * Eb = Complex.exp (Complex.I * ((k : ℂ) * ((L / 2 : ℝ) : ℂ))) := by
    dsimp only [D, Eb]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hperiod : Complex.exp (Complex.I * ((k : ℂ) * (L : ℂ))) = 1 := by
    simpa only [Complex.ofReal_mul] using hBethe
  have hshift : Complex.exp (Complex.I * ((k : ℂ) * ((L / 2 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((k : ℂ) * ((-L / 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((k : ℂ) * (L : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hboundary : D * Eb = A * Ea := by rw [hD, hA, hshift, hperiod, mul_one]
  have hkey : X * (A * (Ex - Ea) + D * (Eb - Ex)) = (A - D) * P := by
    calc
      _ = (A - D) * (X * Ex) + X * (D * Eb - A * Ea) := by ring
      _ = _ := by rw [hp, hboundary]; ring
  have hcoef : (ε : ℂ) / δ = Complex.I * (ε : ℂ) / (ζ - (k : ℂ)) := by
    have hkz : (k : ℂ) - ζ ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hz'))
    dsimp only [δ]
    field_simp [hkz, hz', Complex.I_ne_zero] <;> simp only [Complex.I_sq] <;> ring
  change A * (q * P + (ε : ℂ) * ((q * X) * ((Ex - Ea) / δ))) +
      D * (q * P + (ε : ℂ) * ((q * X) * ((Eb - Ex) / δ))) =
    (A * (1 + Complex.I * (ε : ℂ) / (ζ - (k : ℂ))) +
      D * (1 - Complex.I * (ε : ℂ) / (ζ - (k : ℂ)))) * (q * P)
  calc
    _ = (A + D) * (q * P) + (q * ((ε : ℂ) / δ)) *
        (X * (A * (Ex - Ea) + D * (Eb - Ex))) := by ring
    _ = (A + D) * (q * P) + (q * (Complex.I * (ε : ℂ) / (ζ - (k : ℂ)))) *
        ((A - D) * P) := by rw [hkey, hcoef]
    _ = _ := by ring
end LiebLiniger.FixedPeriod.Quantum
end
