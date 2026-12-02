import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseLpFourierInner
import Mathlib.MeasureTheory.Integral.Prod

/-!
Orthonormality of the actual product Fourier modes on the physical period-L
two-particle Hilbert space with unnormalized Lebesgue/Haar measure.
This is an ingredient for identifying the free fourth-derivative form domain;
it is not itself an original-node closure.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

open MeasureTheory AddCircle
open scoped InnerProductSpace

variable (L : ℝ) [Fact (0 < L)]

/-- One-dimensional Fourier orthogonality, with the physical total Haar
mass L rather than Mathlib's normalized probability Haar. -/
theorem physicalCircle_fourier_integral (m n : ℤ) :
    (∫ x : AddCircle L, fourier (-m) x * fourier n x) =
      if m = n then (L : ℂ) else 0 := by
  have h := congrArg (fun f : ℤ → ℂ => f m)
    (fourierCoeff_fourier (T := L) n)
  have hc :
      (∫ x : AddCircle L, fourier (-m) x * fourier n x
        ∂haarAddCircle) = if m = n then (1 : ℂ) else 0 := by
    simpa [fourierCoeff, Pi.single_apply, smul_eq_mul, eq_comm] using h
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
    ENNReal.toReal_ofReal (Fact.out : 0 < L).le]
  rw [hc]
  split_ifs <;> simp

/-- Inner products of the normalized Fourier modes on the actual
two-particle physical Hilbert space: no probability-Haar renormalization. -/
theorem physicalTwoParticleFourierModeLp_inner (p q : ℤ × ℤ) :
    ⟪physicalTwoParticleFourierModeLp L p,
      physicalTwoParticleFourierModeLp L q⟫_ℂ =
        if p = q then (1 : ℂ) else 0 := by
  rw [L2.inner_def]
  have hpoint (z : AddCircle L × AddCircle L) :
      ⟪physicalTwoParticleFourierMode L p z,
        physicalTwoParticleFourierMode L q z⟫_ℂ =
      (1 / (L : ℂ)) ^ 2 *
        ((fourier (-p.1) z.1 * fourier q.1 z.1) *
          (fourier (-p.2) z.2 * fourier q.2 z.2)) := by
    simp [physicalTwoParticleFourierMode, RCLike.inner_apply,
      pow_two, mul_comm, mul_left_comm, mul_assoc]
  rw [show
      (∫ z : AddCircle L × AddCircle L,
        ⟪(physicalTwoParticleFourierModeLp L p :
            AddCircle L × AddCircle L → ℂ) z,
          (physicalTwoParticleFourierModeLp L q :
            AddCircle L × AddCircle L → ℂ) z⟫_ℂ ∂volume.prod volume) =
      (∫ z : AddCircle L × AddCircle L,
        ⟪physicalTwoParticleFourierMode L p z,
          physicalTwoParticleFourierMode L q z⟫_ℂ ∂volume.prod volume) from by
        apply integral_congr_ae
        filter_upwards [physicalTwoParticleFourierModeLp_ae L p,
          physicalTwoParticleFourierModeLp_ae L q] with z hp hq
        rw [hp, hq]]
  simp_rw [hpoint]
  rw [integral_const_mul]
  have hprod := integral_prod_mul
    (μ := (volume : Measure (AddCircle L)))
    (ν := (volume : Measure (AddCircle L)))
    (fun x : AddCircle L => fourier (-p.1) x * fourier q.1 x)
    (fun y : AddCircle L => fourier (-p.2) y * fourier q.2 y)
  rw [hprod, physicalCircle_fourier_integral,
    physicalCircle_fourier_integral]
  have hL : (L : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fact.out : 0 < L))
  by_cases h1 : p.1 = q.1
  · by_cases h2 : p.2 = q.2
    · have hpq : p = q := Prod.ext h1 h2
      simp only [hpq, ite_true]
      field_simp
    · have hpq : p ≠ q := by
        intro hpq
        exact h2 (congrArg Prod.snd hpq)
      simp [h1, h2, hpq]
  · have hpq : p ≠ q := by
      intro hpq
      exact h1 (congrArg Prod.fst hpq)
    simp [h1, hpq]

/-- The Fourier modes indexed by all integer pairs are orthonormal on the
physical L² torus. Completeness as a Hilbert basis is not claimed here. -/
theorem physicalTwoParticleFourierModeLp_orthonormal :
    Orthonormal ℂ (physicalTwoParticleFourierModeLp L) := by
  rw [orthonormal_iff_ite]
  intro p q
  exact physicalTwoParticleFourierModeLp_inner L p q

end LLFP.A009Reuse
