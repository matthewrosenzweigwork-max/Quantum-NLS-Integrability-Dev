import LiebLiniger.FixedPeriod.Quantum.OneModeWickNormalOrder
import LiebLiniger.FixedPeriod.Quantum.BinomialSymmetricMultiplication

/-! Actual source creation intertwines physical mode/complement symmetrized
multiplication with the exact square-root binomial coefficient. This identity
holds on arbitrary complete symmetric blocks; a complement basis is unnecessary.
It is the physical tensor ingredient needed to lift Q2-014 occupation moments
back to the SAME original fixed-particle state. This successor consumes checked source creation pairings and complete-sector
totality directly; the original geometric-creation proof remains preserved.
SOURCE ONLY / UNCOMPILED. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

private theorem creation_factor_cast_pairing {a b : ℕ} (hab : a = b)
    (v : Lp ℂ 2 μ) (x : SymmetricSector μ a) :
    inner ℂ (pureSymmetricTensor μ b v) (symmetricSectorCast μ hab x) =
      inner ℂ (pureSymmetricTensor μ a v) x := by
  subst b
  rfl

/-- Actual source creation paired against a pure test, on an arbitrary complete
input, rather than just a pure input. -/
theorem sourceWickCreation_pure_left (ε : ℝ) (h v : Lp ℂ 2 μ) (n : ℕ)
    (x : SymmetricSector μ n) :
    inner ℂ (pureSymmetricTensor μ (n + 1) v) (sourceWickCreation μ ε h n x) =
      (sourceWickElementaryCoefficient ε n : ℂ) *
        (inner ℂ v h * inner ℂ (pureSymmetricTensor μ n v) x) := by
  let c : ℂ := (sourceWickElementaryCoefficient ε n : ℂ) * inner ℂ v h
  have hscalar (y : SymmetricSector μ n) :
      inner ℂ (conj c • pureSymmetricTensor μ n v) y =
        c * inner ℂ (pureSymmetricTensor μ n v) y := by
    change inner ℂ (conj c • (pureSymmetricTensor μ n v : ProductL2 μ (Fin n)))
      (y : ProductL2 μ (Fin n)) =
        c * inner ℂ (pureSymmetricTensor μ n v : ProductL2 μ (Fin n))
          (y : ProductL2 μ (Fin n))
    rw [inner_smul_left (𝕜 := ℂ), Complex.conj_conj]
  have hadj : (sourceWickCreation μ ε h n).adjoint (pureSymmetricTensor μ (n + 1) v) =
      conj c • pureSymmetricTensor μ n v := by
    apply sub_eq_zero.mp
    apply wickSymmetricSector_eq_zero_of_inner_pure μ n
    intro u
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
      hscalar, sourceWickCreation_pairing]
    change (sourceWickElementaryCoefficient ε n : ℂ) *
      (inner ℂ v h * inner ℂ v u ^ n) -
        c * inner ℂ (pureSymmetricTensor μ n v) (pureSymmetricTensor μ n u) = 0
    rw [inner_pureSymmetricTensor]
    dsimp only [c]
    ring
  have hp := congrArg (fun y : SymmetricSector μ n => inner ℂ y x) hadj
  rw [ContinuousLinearMap.adjoint_inner_left, hscalar] at hp
  change inner ℂ (pureSymmetricTensor μ (n + 1) v) (sourceWickCreation μ ε h n x) =
    (sourceWickElementaryCoefficient ε n : ℂ) *
      (inner ℂ v h * inner ℂ (pureSymmetricTensor μ n v) x)
  change inner ℂ (pureSymmetricTensor μ (n + 1) v) (sourceWickCreation μ ε h n x) =
    c * inner ℂ (pureSymmetricTensor μ n v) x at hp
  rw [hp]
  dsimp only [c]
  ring

/-- The actual binomial multiplication has its full mixed-block pure pairing. -/
theorem binomialSymmetricSectorMultiplication_pure_left (m k : ℕ)
    (v : Lp ℂ 2 μ) (x : SymmetricSector μ m) (y : SymmetricSector μ k) :
    inner ℂ (pureSymmetricTensor μ (m + k) v)
      (binomialSymmetricSectorMultiplication μ m k
        ((x ⊗ₜ[ℂ] y : SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k) :
          UniformSpace.Completion (SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k))) =
      (Real.sqrt (((m + k).choose m : ℕ) : ℝ) : ℂ) *
        (inner ℂ (pureSymmetricTensor μ m v) x *
          inner ℂ (pureSymmetricTensor μ k v) y) := by
  change inner ℂ (pureTensorL2 (ι := Fin (m + k)) μ v)
    ((Real.sqrt (((m + k).choose m : ℕ) : ℝ) : ℂ) •
      (symmetricSectorMultiplication μ m k
        ((x ⊗ₜ[ℂ] y : SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k) :
          UniformSpace.Completion (SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k)) :
            ProductL2 μ (Fin (m + k)))) = _
  rw [inner_smul_right, symmetricSectorMultiplication_tmul,
    wickPureTensor_inner_symmetrize, wickPureTensor_split μ m k v,
    (unregroupL2 μ m k).inner_map_map, separatedL2_inner]
  rfl

/-- The actual source binomial normalization supplies the required creation
factor, with every zero count retained. -/
theorem sourceCreation_binomial_coefficient (ε : ℝ) (m k : ℕ) :
    sourceWickElementaryCoefficient ε (m + k) *
        Real.sqrt (((m + k).choose m : ℕ) : ℝ) =
      Real.sqrt ((((m + 1) + k).choose (m + 1) : ℕ) : ℝ) *
        sourceWickElementaryCoefficient ε m := by
  have hnat : (m + k + 1) * (m + k).choose m =
      ((m + 1) + k).choose (m + 1) * (m + 1) := by
    simpa only [show m + k + 1 = (m + 1) + k by omega] using
      Nat.add_one_mul_choose_eq (m + k) m
  have hs : Real.sqrt (m + k + 1 : ℕ) *
      Real.sqrt (((m + k).choose m : ℕ) : ℝ) =
      Real.sqrt ((((m + 1) + k).choose (m + 1) : ℕ) : ℝ) *
        Real.sqrt (m + 1 : ℕ) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    exact_mod_cast hnat
  unfold sourceWickElementaryCoefficient
  calc
    _ = Real.sqrt ε * (Real.sqrt (m + k + 1 : ℕ) *
        Real.sqrt (((m + k).choose m : ℕ) : ℝ)) := by ring
    _ = _ := by rw [hs]; ring

/-- Genuine source creation acts on the first physical block under the SAME
binomial-normalized multiplication; the complete spectator block is untouched.
In the mode/complement application h is a mode vector and y is arbitrary in
Sym^k(K-perp). No factorization or intertwining hypothesis is supplied. -/
theorem sourceWickCreation_binomial_tmul (ε : ℝ) (h : Lp ℂ 2 μ) (m k : ℕ)
    (x : SymmetricSector μ m) (y : SymmetricSector μ k) :
    symmetricSectorCast μ (show m + k + 1 = (m + 1) + k by omega)
      (sourceWickCreation μ ε h (m + k)
        (binomialSymmetricSectorMultiplication μ m k
          ((x ⊗ₜ[ℂ] y : SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k) :
            UniformSpace.Completion (SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k)))) =
    binomialSymmetricSectorMultiplication μ (m + 1) k
      (((sourceWickCreation μ ε h m x) ⊗ₜ[ℂ] y :
        SymmetricSector μ (m + 1) ⊗[ℂ] SymmetricSector μ k) :
          UniformSpace.Completion (SymmetricSector μ (m + 1) ⊗[ℂ] SymmetricSector μ k)) := by
  apply sub_eq_zero.mp
  apply wickSymmetricSector_eq_zero_of_inner_pure μ ((m + 1) + k)
  intro v
  rw [inner_sub_left]
  apply sub_eq_zero.mpr
  have hc : (sourceWickElementaryCoefficient ε (m + k) : ℂ) *
      (Real.sqrt (((m + k).choose m : ℕ) : ℝ) : ℂ) =
      (Real.sqrt ((((m + 1) + k).choose (m + 1) : ℕ) : ℝ) : ℂ) *
        (sourceWickElementaryCoefficient ε m : ℂ) := by
    exact_mod_cast sourceCreation_binomial_coefficient ε m k
  have hp := congrArg conj (show
    inner ℂ (pureSymmetricTensor μ ((m + 1) + k) v)
      (symmetricSectorCast μ (show m + k + 1 = (m + 1) + k by omega)
        (sourceWickCreation μ ε h (m + k)
          (binomialSymmetricSectorMultiplication μ m k
            ((x ⊗ₜ[ℂ] y : SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k) :
              UniformSpace.Completion (SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k))))) =
      inner ℂ (pureSymmetricTensor μ ((m + 1) + k) v)
        (binomialSymmetricSectorMultiplication μ (m + 1) k
          (((sourceWickCreation μ ε h m x) ⊗ₜ[ℂ] y :
            SymmetricSector μ (m + 1) ⊗[ℂ] SymmetricSector μ k) :
              UniformSpace.Completion (SymmetricSector μ (m + 1) ⊗[ℂ] SymmetricSector μ k))) from by
    rw [creation_factor_cast_pairing, sourceWickCreation_pure_left,
      binomialSymmetricSectorMultiplication_pure_left,
      binomialSymmetricSectorMultiplication_pure_left, sourceWickCreation_pure_left]
    calc
      _ = ((sourceWickElementaryCoefficient ε (m + k) : ℂ) *
          (Real.sqrt (((m + k).choose m : ℕ) : ℝ) : ℂ)) *
        (inner ℂ v h * inner ℂ (pureSymmetricTensor μ m v) x *
          inner ℂ (pureSymmetricTensor μ k v) y) := by ring
      _ = _ := by rw [hc]; ring)
  simpa only [inner_conj_symm] using hp

end LiebLiniger.FixedPeriod.Quantum
