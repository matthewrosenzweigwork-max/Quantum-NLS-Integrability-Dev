import LiebLiniger.FixedPeriod.Quantum.Q2003PhysicalNestedFourierGaussian
import LiebLiniger.FixedPeriod.Quantum.Q2003PhysicalNestedFourierPointNorm
import LiebLiniger.FixedPeriod.Quantum.Q2003PhysicalNestedFourierNormalizedCoherent
import LiebLiniger.FixedPeriod.Quantum.IntrinsicPositiveHusimi
import LiebLiniger.FixedPeriod.Quantum.Q2003UnitaryTensorTransport

/-! LLFP-Q2-003: the source normalized coherent density
(π ε)^(-d) <v(z)|rho|v(z)> against ordinary complex volume. Each algebraic step
is an isolated leaf (the heartbeat budget is per declaration). Nothing about
partial traces or marginals appears here. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

-- Cache the closed complex Hilbert heads of the intrinsic Fock carrier, as in
-- the qualified physical-state provider.
private instance llfpQ2003DensityNormedSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    NormedSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance llfpQ2003DensityInnerProduct {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    InnerProductSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

/-- Abbreviation (no new mathematics): the normalized coherent vector
exp(-|u|^2/2) exp(u) in the intrinsic finite-mode Fock space, at the scaled
finite-mode point u of z. -/
abbrev llfpQ2003NormalizedCoherent {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (epsilon : ℝ)
    (z : Fin d → ℂ) : IntrinsicFiniteModeFock μ e :=
  ((Real.exp (-‖(scaledFiniteModePoint μ e epsilon z : Lp ℂ 2 μ)‖ ^ 2 / 2) : ℝ) : ℂ) •
    intrinsicModeExponentialVector μ e (scaledFiniteModePoint μ e epsilon z)

theorem llfpQ2003_normalizedCoherent_norm {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (epsilon : ℝ) (z : Fin d → ℂ) :
    ‖llfpQ2003NormalizedCoherent μ e epsilon z‖ = 1 :=
  q2003_intrinsicNormalizedCoherent_norm μ e epsilon z

theorem llfpQ2003_scaledGaussian_eq {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (z : Fin d → ℂ) :
    scaledCoherentGaussian epsilon z =
      ((Real.sqrt ((Real.pi * epsilon)⁻¹) ^ d : ℝ) : ℂ) *
        ((Real.exp (-‖(scaledFiniteModePoint μ e epsilon z : Lp ℂ 2 μ)‖ ^ 2 / 2) : ℝ) : ℂ) := by
  have hp := q2003_scaledFiniteModePoint_norm_sq μ e he epsilon hepsilon z
  have hexp : -(∑ i : Fin d, ‖z i‖ ^ 2) / (2 * epsilon) =
      -‖(scaledFiniteModePoint μ e epsilon z : Lp ℂ 2 μ)‖ ^ 2 / 2 := by
    rw [hp]
    field_simp
  rw [q2003_scaledCoherentGaussian_factor, hexp, Complex.ofReal_mul]

theorem llfpQ2003_scaledCoherent_eq {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (z : Fin d → ℂ) :
    intrinsicScaledCoherentVector μ e epsilon z =
      ((Real.sqrt ((Real.pi * epsilon)⁻¹) ^ d : ℝ) : ℂ) •
        llfpQ2003NormalizedCoherent μ e epsilon z := by
  unfold intrinsicScaledCoherentVector llfpQ2003NormalizedCoherent
  rw [llfpQ2003_scaledGaussian_eq μ e he epsilon hepsilon z]
  rw [mul_smul]

theorem llfpQ2003_inner_smul_left {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (a : ℂ)
    (x y : IntrinsicFiniteModeFock μ e) :
    inner ℂ (a • x) y = (starRingEnd ℂ) a * inner ℂ x y :=
  inner_smul_left (𝕜 := ℂ) _ _ _

theorem llfpQ2003_inner_smul_right {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (a : ℂ)
    (x y : IntrinsicFiniteModeFock μ e) :
    inner ℂ x (a • y) = a * inner ℂ x y :=
  inner_smul_right (𝕜 := ℂ) _ _ _

theorem llfpQ2003_clm_smul {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) (a : ℂ)
    (x : IntrinsicFiniteModeFock μ e) : rho (a • x) = a • rho x :=
  rho.map_smul a x

theorem llfpQ2003_re_real_mul_mul (c : ℝ) (z : ℂ) :
    ((c : ℂ) * ((c : ℂ) * z)).re = c ^ 2 * z.re := by
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← pow_two]

/-- Scaling both slots of a Born quadratic form by a real constant, at the
concrete intrinsic finite-mode Fock carrier. -/
theorem llfpQ2003_born_real_smul {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) (c : ℝ)
    (w : IntrinsicFiniteModeFock μ e) :
    (inner ℂ ((c : ℂ) • w) (rho ((c : ℂ) • w))).re = c ^ 2 * (inner ℂ w (rho w)).re := by
  have e1 := llfpQ2003_clm_smul μ e rho (c : ℂ) w
  have e2 := llfpQ2003_inner_smul_left μ e (c : ℂ) w (rho ((c : ℂ) • w))
  have e3 := llfpQ2003_inner_smul_right μ e (c : ℂ) w (rho w)
  have h1 : inner ℂ ((c : ℂ) • w) (rho ((c : ℂ) • w)) =
      (c : ℂ) * ((c : ℂ) * inner ℂ w (rho w)) := by
    refine e2.trans ?_
    refine (congrArg (fun t : ℂ => (starRingEnd ℂ) (c : ℂ) * t)
      ((congrArg (fun v => inner ℂ w v) e1).trans e3)).trans ?_
    rw [Complex.conj_ofReal]
  exact (congrArg Complex.re h1).trans (llfpQ2003_re_real_mul_mul c _)

theorem llfpQ2003_sqrt_pow_sq (epsilon : ℝ) (d : ℕ) (hepsilon : 0 < epsilon) :
    (Real.sqrt ((Real.pi * epsilon)⁻¹) ^ d) ^ 2 = ((Real.pi * epsilon)⁻¹) ^ d := by
  rw [← pow_mul, Nat.mul_comm d 2, pow_mul,
    Real.sq_sqrt (by positivity : 0 ≤ (Real.pi * epsilon)⁻¹)]

theorem llfpQ2003_coherentBorn_eq {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (rhoE : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) (z : Fin d → ℂ) :
    intrinsicCoherentBornDensity μ e epsilon rhoE z =
      ((Real.pi * epsilon)⁻¹) ^ d *
        (inner ℂ (llfpQ2003NormalizedCoherent μ e epsilon z)
          (rhoE (llfpQ2003NormalizedCoherent μ e epsilon z))).re := by
  unfold intrinsicCoherentBornDensity
  rw [llfpQ2003_scaledCoherent_eq μ e he epsilon hepsilon z]
  exact (llfpQ2003_born_real_smul μ e rhoE _ _).trans
    (congrArg (fun t : ℝ => t * _) (llfpQ2003_sqrt_pow_sq epsilon d hepsilon))

end LiebLiniger.FixedPeriod.Quantum
end
