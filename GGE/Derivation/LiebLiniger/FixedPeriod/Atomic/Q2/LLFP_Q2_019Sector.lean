import LiebLiniger.FixedPeriod.Quantum.Q0005SectorGrowth

/-! # LLFP-Q2-019 (sector part): sharp particle-sector bounds for `a†(h) + a(h)`

For a vector `ψ` of the `N`-particle symmetric sector, the two neighbouring sector images of the
source field are `a†(h)ψ` (sector `N+1`) and `a(h)ψ` (sector `N-1`). They lie in distinct
coordinates of the `ℓ²` Fock space, hence are orthogonal, and their norms obey the exact Wick
sector bounds of the accepted chain (`sourceWickCreation_apply_norm_le_sqrt`,
`sourceWickAnnihilation_apply_norm_le_sqrt`, coefficient `√ε·√(n+1)` at `ε = 1`):

* `‖a†(h)ψ‖² ≤ (N+1)‖h‖²‖ψ‖²`,
* `‖a(h)ψ‖² ≤ N‖h‖²‖ψ‖²`,
* `‖(a†(h)+a(h))ψ‖² = ‖a†(h)ψ‖² + ‖a(h)ψ‖² ≤ (2N+1)‖h‖²‖ψ‖²`.

No commutator identity and no normalization is re-derived: the proofs use only the accepted
coefficient bounds and the coordinate orthogonality of `ℓ²`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Two components on distinct particle sectors are orthogonal in `ℓ²`, so their squared norms
add. -/
theorem llfpQ2019_sq_norm_single_add_single (i j : ℕ) (hij : i ≠ j)
    (a : SymmetricSector μ i) (b : SymmetricSector μ j) :
    ‖(lp.single 2 i a + lp.single 2 j b : FockSpace μ)‖ ^ 2 =
      ‖(lp.single 2 i a : FockSpace μ)‖ ^ 2 + ‖(lp.single 2 j b : FockSpace μ)‖ ^ 2 := by
  have hinner : inner ℂ (lp.single 2 i a : FockSpace μ) (lp.single 2 j b : FockSpace μ) = 0 := by
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hij]
    simp
  have key := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (lp.single 2 i a : FockSpace μ) (lp.single 2 j b : FockSpace μ) hinner
  rw [sq, sq, sq, ← key]

/-- The creation image `a†(h)ψ` of an `N`-particle vector lies in sector `N+1` with the exact
Wick bound `‖a†(h)ψ‖² ≤ (N+1)‖h‖²‖ψ‖²`. -/
theorem llfpQ2019_creation_sq_le (h : Lp ℂ 2 μ) (N : ℕ) (ψ : SymmetricSector μ N) :
    ‖(lp.single 2 (N + 1) (sourceWickCreation μ 1 h N ψ) : FockSpace μ)‖ ^ 2 ≤
      ((N : ℝ) + 1) * ‖h‖ ^ 2 * ‖ψ‖ ^ 2 := by
  rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  have hb := sourceWickCreation_apply_norm_le_sqrt μ 1 (by norm_num) h N ψ
  have he : sourceWickElementaryCoefficient 1 N ^ 2 = (N : ℝ) + 1 := by
    unfold sourceWickElementaryCoefficient
    rw [mul_pow, Real.sq_sqrt zero_le_one, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  calc
    _ ≤ (sourceWickElementaryCoefficient 1 N * ‖h‖ * ‖ψ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := by rw [mul_pow, mul_pow, he]

/-- The annihilation image `a(h)ψ` of an `N`-particle vector lies in sector `N-1` with the exact
Wick bound `‖a(h)ψ‖² ≤ N‖h‖²‖ψ‖²`; for `N = 0` the image is zero. -/
theorem llfpQ2019_annihilation_sq_le (h : Lp ℂ 2 μ) (N : ℕ) (ψ : SymmetricSector μ N) :
    ‖sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleAnnihilation μ 1 h
          (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) N ψ))‖ ^ 2 ≤
      (N : ℝ) * ‖h‖ ^ 2 * ‖ψ‖ ^ 2 := by
  cases N with
  | zero =>
      rw [sourceFiniteParticleAnnihilation_lof_zero, map_zero, norm_zero]
      simp
  | succ m =>
      rw [sourceFiniteParticleAnnihilation_lof_succ, sourceFiniteParticleFockEmbedding_lof,
        lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
      have hb := sourceWickAnnihilation_apply_norm_le_sqrt μ 1 (by norm_num) h m ψ
      have he : sourceWickElementaryCoefficient 1 m ^ 2 = (m : ℝ) + 1 := by
        unfold sourceWickElementaryCoefficient
        rw [mul_pow, Real.sq_sqrt zero_le_one, Real.sq_sqrt (by positivity)]
        push_cast
        ring
      calc
        _ ≤ (sourceWickElementaryCoefficient 1 m * ‖h‖ * ‖ψ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = _ := by rw [mul_pow, mul_pow, he, Nat.cast_succ]

/-- Sharp sector estimate for the source field `a†(h) + a(h)` on an `N`-particle vector:
`‖(a†(h)+a(h))ψ‖² ≤ (2N+1)‖h‖²‖ψ‖²`, the orthogonal creation and annihilation pieces
contributing `N+1` and `N`. -/
theorem llfpQ2019_field_sq_le (h : Lp ℂ 2 μ) (N : ℕ) (ψ : SymmetricSector μ N) :
    ‖sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ h
          (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) N ψ))‖ ^ 2 ≤
      (2 * (N : ℝ) + 1) * ‖h‖ ^ 2 * ‖ψ‖ ^ 2 := by
  have hsplit : sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleField μ h
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) N ψ)) =
      (lp.single 2 (N + 1) (sourceWickCreation μ 1 h N ψ) : FockSpace μ) +
        sourceFiniteParticleFockEmbedding μ
          (sourceFiniteParticleAnnihilation μ 1 h
            (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) N ψ)) := by
    rw [sourceFiniteParticleField_lof, map_add, sourceFiniteParticleFockEmbedding_lof]
  have hc := llfpQ2019_creation_sq_le μ h N ψ
  have ha := llfpQ2019_annihilation_sq_le μ h N ψ
  rw [hsplit]
  cases N with
  | zero =>
      rw [sourceFiniteParticleAnnihilation_lof_zero, map_zero, add_zero]
      simp only [Nat.cast_zero] at hc ⊢
      linarith
  | succ m =>
      have hann : sourceFiniteParticleFockEmbedding μ
          (sourceFiniteParticleAnnihilation μ 1 h
            (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) (m + 1) ψ)) =
          (lp.single 2 m (sourceWickAnnihilation μ 1 h m ψ) : FockSpace μ) := by
        rw [sourceFiniteParticleAnnihilation_lof_succ, sourceFiniteParticleFockEmbedding_lof]
      have hpyth := llfpQ2019_sq_norm_single_add_single μ (m + 1 + 1) m (by omega)
        (sourceWickCreation μ 1 h (m + 1) ψ) (sourceWickAnnihilation μ 1 h m ψ)
      rw [hann] at ha ⊢
      rw [hpyth]
      simp only [Nat.cast_add, Nat.cast_one] at hc ha ⊢
      linarith

end LiebLiniger.FixedPeriod.Quantum
