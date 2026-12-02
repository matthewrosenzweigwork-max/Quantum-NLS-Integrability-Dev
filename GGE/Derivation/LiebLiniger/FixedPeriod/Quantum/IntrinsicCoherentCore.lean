import LiebLiniger.FixedPeriod.Quantum.FiniteModeExponentialExpansion
import LiebLiniger.FixedPeriod.Quantum.PhysicalModeObservables
import LiebLiniger.FixedPeriod.Quantum.HusimiMatrix

/-! Source-preserving extraction of complete existing coherent declarations.
Every declaration body below is copied byte-for-byte from its frozen source.
No new mathematical declaration or hypothesis; kernel NOT RUN. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

/-- Source coherent Gaussian prefactor, in literal product coordinates. -/
def scaledCoherentGaussian {d : ℕ} (ε : ℝ) (z : Fin d → ℂ) : ℂ :=
  ∏ j, ((Real.sqrt ((Real.pi * ε)⁻¹) * Real.exp (-‖z j‖ ^ 2 / (2 * ε)) : ℝ) : ℂ)

/-- Positive-ε square-root scaling commutes with every natural occupation power, including zero. -/
theorem sqrt_pos_power (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    Real.sqrt (ε ^ n) = (Real.sqrt ε) ^ n := by
  induction n with
  | zero => simp
  | succ n hn => rw [pow_succ, Real.sqrt_mul (pow_nonneg hε.le n), hn, pow_succ]

/-- Exact single-mode separation of Gaussian, factorial and scaled coordinate. -/
theorem coherentModeWave_scaled_factor (ε : ℝ) (hε : 0 < ε) (n : ℕ) (z : ℂ) :
    coherentModeWave ε n z =
      ((Real.sqrt ((Real.pi * ε)⁻¹) * Real.exp (-‖z‖ ^ 2 / (2 * ε)) : ℝ) : ℂ) *
        ((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ) * (z / (Real.sqrt ε : ℂ)) ^ n := by
  have hse : (Real.sqrt ε : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
  have hsf : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)).ne'
  unfold coherentModeWave
  rw [Real.sqrt_mul (pow_nonneg hε.le n), sqrt_pos_power ε hε]
  push_cast
  rw [div_pow]
  field_simp [hse, hsf] <;> ring

/-- The full literal occupation wave is the Gaussian prefactor times the established exponential-sector coefficient. -/
theorem occupationWave_scaled_factor {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α : Fin d → ℕ) (z : Fin d → ℂ) :
    occupationWave ε α z = scaledCoherentGaussian ε z *
      ((Real.sqrt (∏ j, (α j).factorial : ℝ))⁻¹ : ℂ) *
        ∏ j, (z j / (Real.sqrt ε : ℂ)) ^ α j := by
  have hs : Real.sqrt (∏ j, ((α j).factorial : ℝ)) =
      ∏ j, Real.sqrt ((α j).factorial : ℝ) :=
    Real.sqrt_prod Finset.univ (fun j hj => Nat.cast_nonneg _)
  have hp : (∏ j, ((Real.sqrt ((α j).factorial : ℝ))⁻¹ : ℂ)) =
      ((Real.sqrt (∏ j, (α j).factorial : ℝ))⁻¹ : ℂ) := by
    rw [hs]
    simp only [Complex.ofReal_inv, Complex.ofReal_prod, Finset.prod_inv_distrib]
  unfold occupationWave
  simp_rw [coherentModeWave_scaled_factor ε hε]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hp]
  rfl

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The actual one-particle scaled finite-mode point, with membership earned from its finite linear combination. -/
def scaledFiniteModePoint {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ) (z : Fin d → ℂ) :
    oneParticleModeSpace μ e :=
  ⟨∑ j, (z j / (Real.sqrt ε : ℂ)) • e j, by
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))⟩

/-- Literal scaled coordinates are verified against actual one-particle inner products. -/
theorem scaledFiniteModePoint_inner {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (z : Fin d → ℂ) (j : Fin d) :
    inner ℂ (e j) (scaledFiniteModePoint μ e ε z : Lp ℂ 2 μ) =
      z j / (Real.sqrt ε : ℂ) :=
  he.inner_right_fintype (fun i => z i / (Real.sqrt ε : ℂ)) j

/-- Membership in the intrinsic PH Fock space is earned BEFORE the coherent
vector is constructed, using the actual established spatial sector norm. -/
theorem intrinsicModeExponential_memℓp {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (u : oneParticleModeSpace μ e) :
    Memℓp (fun n : ℕ => exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) n u) 2 := by
  apply memℓp_gen
  convert Real.summable_pow_div_factorial (‖(u : Lp ℂ 2 μ)‖ ^ 2) using 1
  funext n
  rw [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num, Real.rpow_two]
  change ‖exponentialSector μ n (u : Lp ℂ 2 μ)‖ ^ 2 = _
  exact norm_exponentialSector_sq μ n (u : Lp ℂ 2 μ)

/-- Actual all-sector exponential on the actual intrinsic spatial PH Fock
factor, not an arbitrary occupation-sequence vector assumed to represent it. -/
def intrinsicModeExponentialVector {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (u : oneParticleModeSpace μ e) : IntrinsicFiniteModeFock μ e :=
  ⟨fun n => exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) n u,
    intrinsicModeExponential_memℓp μ e u⟩

@[simp] theorem intrinsicModeExponentialVector_apply {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (u : oneParticleModeSpace μ e) (n : ℕ) :
    intrinsicModeExponentialVector μ e u n =
      exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) n u := rfl

/-- The intrinsic physical coherent vector with the SAME source Gaussian and
scaled finite-mode point. Each real Gaussian component has variance ε/2. -/
def intrinsicScaledCoherentVector {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (ε : ℝ) (z : Fin d → ℂ) : IntrinsicFiniteModeFock μ e :=
  scaledCoherentGaussian ε z •
    intrinsicModeExponentialVector μ e (scaledFiniteModePoint μ e ε z)

end LiebLiniger.FixedPeriod.Quantum
