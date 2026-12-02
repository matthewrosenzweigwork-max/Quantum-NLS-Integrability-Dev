import LiebLiniger.FixedPeriod.Conditional.F0007Chain
import LiebLiniger.FixedPeriod.Quantum.PeriodDiscriminantPoissonWhole

/-!
# LLFP-F0-014: the discriminant Poisson-commutes with each action

SUPPORT-ONLY, CONDITIONAL-CLOSED CANDIDATE (zero provider fields). This module does NOT change any coverage count by itself.

## Original statement (atomic record, source l.243-244)

For fixed complex `zeta` and each `n`, `{Delta(zeta), I_n} = 0` follows from the fixed-contour action derivative and pairwise
discriminant commutation, by interchanging the continuous linear Hamiltonian derivative with the compact contour integral.

## Reading

* Bracket: the repo's canonical physical bracket `q4001CanonicalRealPoisson` on `L^2(T_L; C)` (period `L`, physical volume);
  the same bracket as in F0-021 (`periodDiscriminant_poisson_transport_whole`).
* `Delta(zeta)` is `fun v => periodRawDiscriminant L v zeta` (F0-005 / F0-021 object).
* `I_n` is the period-`L` gap action of F0-007/F0-010, `periodGapAction L v n` cast to `C` (real valued).
* Proof (record skeleton): antisymmetry of the bracket turns `{Delta(zeta), I_n}` into `-{I_n, Delta(zeta)}`; the F0-010
  derivative formula `D I_n(u)[h] = -(1/pi) oint DDelta_u(lambda)[h]/sqrt(...) dlambda` is evaluated on the Hamiltonian
  directions `i grad Re Delta(zeta)` and `i grad Im Delta(zeta)`, whose combination under the bracket is, pointwise in `lambda`,
  `-2 {Delta(lambda), Delta(zeta)}(u) = 0` (F0-021); the circle integral is pulled out by linearity (`oint (i f) = i oint f`).
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.F0014

open MeasureTheory NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ComplexConjugate ClosedSubmodule

section generic

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

theorem LLFPCond_aux_F14_gradRe_inner (f : Lp ℂ 2 μ → ℂ) (u v : Lp ℂ 2 μ) :
    (inner ℂ (q4001RealGradientRe μ f u) v).re = (fderiv ℝ f u v).re := by
  unfold q4001RealGradientRe
  rw [q4001_rieszRe_literal]
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Lp ℂ 2 μ)

theorem LLFPCond_aux_F14_gradIm_inner (f : Lp ℂ 2 μ → ℂ) (u v : Lp ℂ 2 μ) :
    (inner ℂ (q4001RealGradientIm μ f u) v).re = (fderiv ℝ f u v).im := by
  unfold q4001RealGradientIm
  rw [q4001_rieszIm_literal]
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Lp ℂ 2 μ)

theorem LLFPCond_aux_F14_fderiv_split (f : Lp ℂ 2 μ → ℂ) (u v : Lp ℂ 2 μ) :
    fderiv ℝ f u v = (((inner ℂ (q4001RealGradientRe μ f u) v).re : ℝ) : ℂ) +
      Complex.I * (((inner ℂ (q4001RealGradientIm μ f u) v).re : ℝ) : ℂ) := by
  rw [LLFPCond_aux_F14_gradRe_inner, LLFPCond_aux_F14_gradIm_inner]
  apply Complex.ext <;> simp

/-- Multiplication by `i` is skew for the real inner product `Re ⟨·,·⟩`: `Re⟨x, i y⟩ = -Re⟨y, i x⟩`. -/
theorem LLFPCond_aux_F14_real_inner_I (x y : Lp ℂ 2 μ) :
    (inner ℂ x (Complex.I • y)).re = - (inner ℂ y (Complex.I • x)).re := by
  have h := inner_conj_symm (𝕜 := ℂ) y x
  rw [inner_smul_right, inner_smul_right, ← h]
  generalize inner ℂ x y = z
  simp

/-- Antisymmetry of the canonical physical bracket (no differentiability needed: `fderiv` is totalized). -/
theorem LLFPCond_aux_F14_poisson_antisymm (f g : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) :
    q4001CanonicalRealPoisson μ f g u = - q4001CanonicalRealPoisson μ g f u := by
  have hs := LLFPCond_aux_F14_real_inner_I μ
  unfold q4001CanonicalRealPoisson
  set a := q4001RealGradientRe μ f u
  set b := q4001RealGradientIm μ f u
  set c := q4001RealGradientRe μ g u
  set d := q4001RealGradientIm μ g u
  rw [LLFPCond_aux_F14_fderiv_split μ f u (Complex.I • c), LLFPCond_aux_F14_fderiv_split μ f u (Complex.I • d),
    LLFPCond_aux_F14_fderiv_split μ g u (Complex.I • a), LLFPCond_aux_F14_fderiv_split μ g u (Complex.I • b),
    hs c a, hs d a, hs c b, hs d b]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end generic

/-- **LLFP-F0-014** (Birkhoff-free; spectral/contour calculus; zero provider fields). For fixed complex `ζ`, every `n : ℤ`
and every physical potential `u ∈ L²(T_L; ℂ)`, the discriminant `Δ(ζ)` Poisson-commutes with the period-`L` gap action
`I_n` in the canonical physical bracket: `{Δ(ζ), I_n}(u) = 0`. -/
theorem LLFPF0014_discriminant_action_bracket (L : ℝ) [Fact (0 < L)] (n : ℤ) (ζ : ℂ) (u : PeriodL2 L) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
      (fun v : PeriodL2 L => periodRawDiscriminant L v ζ)
      (fun v : PeriodL2 L => (periodGapAction L v n : ℂ)) u = 0 := by
  rw [LLFPCond_aux_F14_poisson_antisymm, neg_eq_zero]
  obtain ⟨c, r, hn⟩ := LLFPF0010_local L u
  obtain ⟨_, _, hdiff, hDI⟩ := hn n
  have hC : HasFDerivAt (fun v : PeriodL2 L => (periodGapAction L v n : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun v : PeriodL2 L => periodGapAction L v n) u)) u :=
    Complex.ofRealCLM.hasFDerivAt.comp u hdiff.hasFDerivAt
  have hg : ∀ h : PeriodL2 L, fderiv ℝ (fun v : PeriodL2 L => (periodGapAction L v n : ℂ)) u h =
      ((fderiv ℝ (fun v : PeriodL2 L => periodGapAction L v n) u h : ℝ) : ℂ) := by
    intro h
    rw [hC.fderiv]
    rfl
  unfold q4001CanonicalRealPoisson
  set a := q4001RealGradientRe (volume : Measure (AddCircle L)) (fun v : PeriodL2 L => periodRawDiscriminant L v ζ) u
  set b := q4001RealGradientIm (volume : Measure (AddCircle L)) (fun v : PeriodL2 L => periodRawDiscriminant L v ζ) u
  -- pointwise in the spectral parameter: the F0-021 bracket `{Δ(z), Δ(ζ)} = 0` evaluated on the Hamiltonian directions
  have hpt : ∀ z : ℂ, periodDiscrimDeriv L u z (Complex.I • a) + Complex.I * periodDiscrimDeriv L u z (Complex.I • b) = 0 := by
    intro z
    have h0 := (periodDiscriminant_poisson_transport_whole L).2.2.2.1 u z ζ
    unfold q4001CanonicalRealPoisson at h0
    have h1 : (-(1 / 2 : ℂ)) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h0).resolve_left h1
  have hint : circleIntegral (fun z : ℂ => Complex.I * (periodDiscrimDeriv L u z (Complex.I • b) /
        periodCanonicalRoot L u z)) (c n) (r n) =
      -circleIntegral (fun z : ℂ => periodDiscrimDeriv L u z (Complex.I • a) /
        periodCanonicalRoot L u z) (c n) (r n) := by
    have e : (fun z : ℂ => Complex.I * (periodDiscrimDeriv L u z (Complex.I • b) / periodCanonicalRoot L u z)) =
        fun z : ℂ => (-1 : ℂ) * (periodDiscrimDeriv L u z (Complex.I • a) / periodCanonicalRoot L u z) := by
      funext z
      have := hpt z
      have h2 : Complex.I * periodDiscrimDeriv L u z (Complex.I • b) = - periodDiscrimDeriv L u z (Complex.I • a) :=
        by linear_combination this
      rw [← mul_div_assoc, h2]
      ring
    rw [e, circleIntegral.integral_const_mul]
    ring
  rw [hg, hg, hDI, hDI]
  have hI := circleIntegral.integral_const_mul Complex.I (fun z : ℂ => periodDiscrimDeriv L u z (Complex.I • b) /
    periodCanonicalRoot L u z) (c n) (r n)
  rw [hint] at hI
  linear_combination (-(1 / (2 * (Real.pi : ℂ)))) * hI

/-- The opposite order `{I_n, Δ(ζ)} = 0`. -/
theorem LLFPF0014_action_discriminant_bracket (L : ℝ) [Fact (0 < L)] (n : ℤ) (ζ : ℂ) (u : PeriodL2 L) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
      (fun v : PeriodL2 L => (periodGapAction L v n : ℂ))
      (fun v : PeriodL2 L => periodRawDiscriminant L v ζ) u = 0 := by
  rw [LLFPCond_aux_F14_poisson_antisymm, LLFPF0014_discriminant_action_bracket, neg_zero]

end LiebLiniger.FixedPeriod.Conditional.F0014
