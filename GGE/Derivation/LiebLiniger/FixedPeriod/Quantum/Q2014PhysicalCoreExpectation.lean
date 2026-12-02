import LiebLiniger.FixedPeriod.Quantum.WickMatchingDerivativeKernel
import LiebLiniger.FixedPeriod.Quantum.Q4001ZerothCancellation
import LiebLiniger.FixedPeriod.Quantum.NormalOrderCorrections

/-! Actual fixed-N anti-normal word expectation and finite normal-order
expansion, extracted from the independently source-reviewed whole proof. The
actual balanced Husimi-moment binding is a separate consumer. -/
noncomputable section
open MeasureTheory
open scoped DirectSum InnerProductSpace BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

/-- Actual component pairing on the complete physical finite-particle core.
This is a linear functional of the actual operator, with no direct-sum norm. -/
def sourceFixedNFiniteParticleExpectation (N : ℕ) (ψ : SymmetricSector μ N) :
    Module.End ℂ (SourceFiniteParticleSpace μ) →ₗ[ℂ] ℂ where
  toFun T := inner ℂ ψ
    (DirectSum.component ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) N
      (T (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) N ψ)))
  map_add' T S := by simp only [LinearMap.add_apply, map_add, inner_add_right]
  map_smul' c T := by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    exact inner_smul_right (𝕜 := ℂ) (E := ↥(SymmetricSector μ N)) _ _ _

private theorem husimi_fock_single_component {a b : ℕ}
    (x : SymmetricSector μ a) (y : SymmetricSector μ b) :
    inner ℂ (lp.single (E := fun n => SymmetricSector μ n) 2 a x : FockSpace μ)
      (lp.single (E := fun n => SymmetricSector μ n) 2 b y : FockSpace μ) =
    inner ℂ x (DirectSum.component ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) a
      (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) b y)) := by
  classical
  by_cases hab : b = a
  · subst b
    rw [lp.inner_single_left, lp.single_apply_self, DirectSum.component.lof_self]
  · rw [lp.inner_single_left, lp.single_apply_ne (E := fun n => SymmetricSector μ n) 2 b y (Ne.symm hab),
      DirectSum.component.of, dif_neg hab]

/-- The physical core component equals the independently defined Hilbert-Fock
Wick expectation, all p/q/N and unavailable sectors retained. -/
theorem sourceFixedNFiniteParticleExpectation_wick (ε : ℝ) {p q : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (N : ℕ) (ψ : SymmetricSector μ N) :
    sourceFixedNFiniteParticleExpectation μ N ψ (sourceFiniteParticleWick μ ε A) =
      fixedNSectorWickExpectation μ ε A N ψ := by
  change inner ℂ ψ
    (DirectSum.component ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) N
      (sourceFiniteParticleWick μ ε A
        (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) N ψ))) = _
  rw [sourceFiniteParticleWick_lof]
  exact (husimi_fock_single_component μ ψ (wickSectorMap μ ε A N ψ)).symm

end LiebLiniger.FixedPeriod.Quantum
