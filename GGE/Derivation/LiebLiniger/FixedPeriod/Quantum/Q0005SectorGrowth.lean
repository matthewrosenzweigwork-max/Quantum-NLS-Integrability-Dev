import LiebLiniger.FixedPeriod.Quantum.Q0005FiniteFieldWeakCriterion

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- Exact norm of each actual physical pure symmetric tensor. The vacuum
has norm one; no finite-dimensional truncation occurs. -/
theorem sourcePureSymmetricTensor_norm (n : ℕ) (u : H) :
    ‖pureSymmetricTensor μ n u‖ = ‖u‖ ^ n := by
  have h : ‖pureSymmetricTensor μ n u‖ ^ 2 = (‖u‖ ^ n) ^ 2 := by
    calc
      _ = (inner ℂ (pureSymmetricTensor μ n u)
        (pureSymmetricTensor μ n u)).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
      _ = ((inner ℂ u u) ^ n).re :=
        congrArg Complex.re (inner_pureSymmetricTensor μ n u u)
      _ = (‖u‖ ^ n) ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        norm_num
        ring_nf
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
  nlinarith [norm_nonneg (pureSymmetricTensor μ n u),
    pow_nonneg (norm_nonneg u) n]

/-- The source vacuum-to-one-particle creation kernel has exactly the
one-particle norm, including a non-probability reference measure. -/
theorem sourceCreationVacuumKernel_norm (f : H) :
    ‖wickCreationVacuumKernel μ f‖ = ‖f‖ := by
  simp only [wickCreationVacuumKernel, InnerProductSpace.norm_rankOne,
    sourcePureSymmetricTensor_norm, pow_one, pow_zero, mul_one]

/-- Same exact source norm for the opposite one-particle kernel. -/
theorem sourceAnnihilationVacuumKernel_norm (f : H) :
    ‖wickAnnihilationVacuumKernel μ f‖ = ‖f‖ := by
  simp only [wickAnnihilationVacuumKernel, InnerProductSpace.norm_rankOne,
    sourcePureSymmetricTensor_norm, pow_one, pow_zero, one_mul]

/-- Exact source coefficient bound for creation on every complete symmetric
sector, including the vacuum, at every nonnegative Planck parameter. -/
theorem sourceWickCreation_norm_le_sqrt (epsilon : ℝ) (he : 0 ≤ epsilon)
    (f : H) (n : ℕ) :
    ‖sourceWickCreation μ epsilon f n‖ ≤
      sourceWickElementaryCoefficient epsilon n * ‖f‖ := by
  calc
    _ ≤ LLFPSectorCandidate.wickCoefficient epsilon 0 1 n *
      ‖wickCreationVacuumKernel μ f‖ := by
        exact wickSectorMap_norm_le_coefficient μ epsilon
          (wickCreationVacuumKernel μ f) n he
    _ = _ := by
      rw [sourceCreationVacuumKernel_norm]
      rw [LLFPSectorCandidate.wickCoefficient_eq_falling epsilon 0 1 n
        (Nat.zero_le _)]
      norm_num [sourceWickElementaryCoefficient, ← Real.sqrt_eq_rpow]

/-- The adjoint annihilation has the same exact operator norm bound. -/
theorem sourceWickAnnihilation_norm_le_sqrt (epsilon : ℝ) (he : 0 ≤ epsilon)
    (f : H) (n : ℕ) :
    ‖sourceWickAnnihilation μ epsilon f n‖ ≤
      sourceWickElementaryCoefficient epsilon n * ‖f‖ := by
  calc
    _ ≤ LLFPSectorCandidate.wickCoefficient epsilon 1 0 (n + 1) *
      ‖wickAnnihilationVacuumKernel μ f‖ := by
        exact wickSectorMap_norm_le_coefficient μ epsilon
          (wickAnnihilationVacuumKernel μ f) (n + 1) he
    _ = _ := by
      rw [sourceAnnihilationVacuumKernel_norm]
      rw [LLFPSectorCandidate.wickCoefficient_eq_falling epsilon 1 0 (n + 1)
        (by omega : 1 ≤ n + 1)]
      norm_num [sourceWickElementaryCoefficient, ← Real.sqrt_eq_rpow]

/-- Operator growth of the literal creation action on each actual complete
symmetric tensor sector. -/
theorem sourceWickCreation_apply_norm_le_sqrt (epsilon : ℝ) (he : 0 ≤ epsilon)
    (f : H) (n : ℕ) (v : SymmetricSector μ n) :
    ‖sourceWickCreation μ epsilon f n v‖ ≤
      (sourceWickElementaryCoefficient epsilon n * ‖f‖) * ‖v‖ := by
  exact (sourceWickCreation μ epsilon f n).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right
      (sourceWickCreation_norm_le_sqrt μ epsilon he f n) (norm_nonneg v))

/-- Operator growth of the literal annihilation action on each actual complete
symmetric tensor sector. -/
theorem sourceWickAnnihilation_apply_norm_le_sqrt (epsilon : ℝ) (he : 0 ≤ epsilon)
    (f : H) (n : ℕ) (v : SymmetricSector μ (n + 1)) :
    ‖sourceWickAnnihilation μ epsilon f n v‖ ≤
      (sourceWickElementaryCoefficient epsilon n * ‖f‖) * ‖v‖ := by
  exact (sourceWickAnnihilation μ epsilon f n).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right
      (sourceWickAnnihilation_norm_le_sqrt μ epsilon he f n) (norm_nonneg v))

/-- Actual creation-plus-annihilation field has explicit square-root
particle-number growth on every positive complete symmetric sector. Both
neighboring sector contributions retain their original Wick normalization. -/
theorem sourceFiniteParticleField_succ_norm_le
    (f : H) (n : ℕ) (v : SymmetricSector μ (n + 1)) :
    ‖sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleField μ f
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) (n + 1) v))‖ ≤
      (sourceWickElementaryCoefficient 1 (n + 1) +
         sourceWickElementaryCoefficient 1 n) * ‖f‖ * ‖v‖ := by
  have hsplit : sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleField μ f
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) (n + 1) v)) =
      lp.single (E := fun j : ℕ => SymmetricSector μ j) 2 (n + 1 + 1) (sourceWickCreation μ 1 f (n + 1) v) +
      lp.single (E := fun j : ℕ => SymmetricSector μ j) 2 n (sourceWickAnnihilation μ 1 f n v) := by
    rw [sourceFiniteParticleField_lof, map_add,
      sourceFiniteParticleFockEmbedding_lof,
      sourceFiniteParticleAnnihilation_lof_succ,
      sourceFiniteParticleFockEmbedding_lof]
  have htriangle :
      ‖lp.single (E := fun j : ℕ => SymmetricSector μ j) 2 (n + 1 + 1) (sourceWickCreation μ 1 f (n + 1) v) +
        lp.single (E := fun j : ℕ => SymmetricSector μ j) 2 n (sourceWickAnnihilation μ 1 f n v)‖ ≤
       ‖sourceWickCreation μ 1 f (n + 1) v‖ +
       ‖sourceWickAnnihilation μ 1 f n v‖ := by
    convert norm_add_le
      (lp.single (E := fun j : ℕ => SymmetricSector μ j) 2 (n + 1 + 1) (sourceWickCreation μ 1 f (n + 1) v))
      (lp.single (E := fun j : ℕ => SymmetricSector μ j) 2 n (sourceWickAnnihilation μ 1 f n v)) using 1;
      simp only [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  rw [hsplit]
  calc
    _ ≤ ‖sourceWickCreation μ 1 f (n + 1) v‖ +
        ‖sourceWickAnnihilation μ 1 f n v‖ := htriangle
    _ ≤ (sourceWickElementaryCoefficient 1 (n + 1) * ‖f‖) * ‖v‖ +
        (sourceWickElementaryCoefficient 1 n * ‖f‖) * ‖v‖ :=
          add_le_add
            (sourceWickCreation_apply_norm_le_sqrt μ 1 (by norm_num) f (n + 1) v)
            (sourceWickAnnihilation_apply_norm_le_sqrt μ 1 (by norm_num) f n v)
    _ = _ := by ring

/-- The literal vacuum sector obeys the sharp, nonsingular field growth bound.
This includes arbitrary vacuum-sector inputs, not only the normalized vacuum. -/
theorem sourceFiniteParticleField_zero_norm_le
    (f : H) (v : SymmetricSector μ 0) :
    ‖sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleField μ f
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) 0 v))‖ ≤
       sourceWickElementaryCoefficient 1 0 * ‖f‖ * ‖v‖ := by
  have hsplit : sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleField μ f
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) 0 v)) =
      lp.single (E := fun j : ℕ => SymmetricSector μ j) 2 1 (sourceWickCreation μ 1 f 0 v) := by
    rw [sourceFiniteParticleField_lof, sourceFiniteParticleAnnihilation_lof_zero,
      add_zero, sourceFiniteParticleFockEmbedding_lof]
  rw [hsplit, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  simpa only [mul_assoc] using
    sourceWickCreation_apply_norm_le_sqrt μ 1 (by norm_num) f 0 v

/-- One uniform finite-particle sector estimate with the exact creation and
annihilation square-root weights, including particle number zero. -/
theorem sourceFiniteParticleField_lof_norm_le
    (f : H) (n : ℕ) (v : SymmetricSector μ n) :
    ‖sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleField μ f
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v))‖ ≤
      (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) * ‖f‖ * ‖v‖ := by
  cases n with
  | zero =>
      simpa [sourceWickElementaryCoefficient] using
        sourceFiniteParticleField_zero_norm_le μ f v
  | succ n =>
      simpa [sourceWickElementaryCoefficient, Nat.cast_add,
        add_assoc, add_comm, add_left_comm] using
        sourceFiniteParticleField_succ_norm_le μ f n v

/-- A direct finite-sum growth estimate for the original creation-plus-
annihilation field, without replacing the complete symmetric sectors by a
finite-dimensional approximation. This is the source finite-particle input
needed in attempts to prove analytic-vector and graph-core properties. -/
theorem sourceFiniteParticleField_finite_sum_norm_le
    (f : H) (s : Finset ℕ) (v : (n : ℕ) → SymmetricSector μ n) :
    ‖sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleField μ f
        (∑ n ∈ s, DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n (v n)))‖ ≤
      ∑ n ∈ s,
        (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) * ‖f‖ * ‖v n‖ := by
  simp only [map_sum]
  calc
    ‖∑ n ∈ s, sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleField μ f
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n (v n)))‖ ≤
      ∑ n ∈ s, ‖sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f
          (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n (v n)))‖ :=
        norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun n _ =>
      sourceFiniteParticleField_lof_norm_le μ f n (v n))

/-- The genuine finite support of a source algebraic finite-particle vector.
The classical decidability instance does not change the set of nonzero
particle-number coordinates. -/
noncomputable def sourceFiniteParticleSectorSupport
    (v : SourceFiniteParticleSpace μ) : Finset ℕ := by
  classical
  exact v.support

/-- Direct graph norm control for EVERY vector of the original complete-
sector algebraic finite-particle domain, with its genuine finite support.
Unlike an abstract finite sum, this statement applies to the literal source
field of any finite-particle vector without a chosen representation. -/
theorem sourceFiniteParticleField_norm_le_support
    (f : H) (v : SourceFiniteParticleSpace μ) :
    ‖sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleField μ f v)‖ ≤
      ∑ n ∈ sourceFiniteParticleSectorSupport μ v,
        (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) * ‖f‖ * ‖v n‖ := by
  classical
  unfold sourceFiniteParticleSectorSupport
  have h := sourceFiniteParticleField_finite_sum_norm_le μ f v.support
    (fun n => v n)
  simpa only [DirectSum.lof_eq_of, DirectSum.sum_support_of] using h

end LiebLiniger.FixedPeriod.Quantum
