import LiebLiniger.FixedPeriod.Quantum.Q1017OneBetheCoordinate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

 



set_option autoImplicit false
noncomputable section
open MeasureTheory intervalIntegral
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- The actual A/D one-slot phase acts on the explicit source N=1 wave by
an ordinary interval integral. Nonreal ζ makes the denominator nonzero; no
condition on the interval endpoints, coupling, root, or Bethe equation is
added. The formula covers either pair of source endpoints. -/
theorem q1017OneBethe_phase_integral (ζ : ℂ) (k x a b : ℝ) (hz : ζ.im ≠ 0) :
    (∫ y in a..b, Complex.exp (Complex.I * ζ * ((x - y : ℝ) : ℂ)) *
      q1017OneBetheIntervalWave L k y) =
    ((Real.sqrt L : ℂ)⁻¹ * Complex.exp (Complex.I * ζ * (x : ℂ))) *
      ((Complex.exp (Complex.I * ((k : ℂ) - ζ) * (b : ℂ)) -
        Complex.exp (Complex.I * ((k : ℂ) - ζ) * (a : ℂ))) /
        (Complex.I * ((k : ℂ) - ζ))) := by
  have hkz : (k : ℂ) - ζ ≠ 0 := by
    intro h
    have hζ : ζ = (k : ℂ) := (sub_eq_zero.mp h).symm
    apply hz
    rw [hζ, Complex.ofReal_im]
  have hc : Complex.I * ((k : ℂ) - ζ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hkz
  have hpoint (y : ℝ) :
      Complex.exp (Complex.I * ζ * ((x - y : ℝ) : ℂ)) * q1017OneBetheIntervalWave L k y =
        ((Real.sqrt L : ℂ)⁻¹ * Complex.exp (Complex.I * ζ * (x : ℂ))) *
          Complex.exp ((Complex.I * ((k : ℂ) - ζ)) * (y : ℂ)) := by
    unfold q1017OneBetheIntervalWave
    calc
      _ = (Real.sqrt L : ℂ)⁻¹ *
          (Complex.exp (Complex.I * ζ * ((x - y : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((k * y : ℝ) : ℂ))) := by ring
      _ = (Real.sqrt L : ℂ)⁻¹ * Complex.exp
          (Complex.I * ζ * ((x - y : ℝ) : ℂ) + Complex.I * ((k * y : ℝ) : ℂ)) := by
            rw [Complex.exp_add]
      _ = (Real.sqrt L : ℂ)⁻¹ * Complex.exp
          (Complex.I * ζ * (x : ℂ) + (Complex.I * ((k : ℂ) - ζ)) * (y : ℂ)) := by
            congr 1
            push_cast
            ring
      _ = _ := by rw [Complex.exp_add]; ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
end LiebLiniger.FixedPeriod.Quantum
end
