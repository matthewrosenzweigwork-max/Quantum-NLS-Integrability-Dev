import NlsGge.InfiniteVolume.Hierarchy.Generators
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariational
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsJetPrincipal
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsZeroCurvature
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsBasic
import NlsGge.Hierarchy.Positive.Definitions
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
assembly (hard-chain, round 48).  The statement and the literal helper definitions `jetVal`, `derivCount`,

(sha 15dc26f52562, Terra r42).  Proof: clause (1) `generator_variational_normalization` (GeneratorsVariational),
clause (2) `principal_part` (GeneratorsJetPrincipal), clause (3) `zero_curvature` (GeneratorsZeroCurvature),
clause (4) `hiGenerator_zero` / `hiGenerator_one` (GeneratorsBasic). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.CP7GeneratorProbe

/-- jet variables: `(k, false) ↦ u^{(k)}(x)`, `(k, true) ↦ conj u^{(k)}(x)` -/
def jetVal (u : ℝ → ℂ) (x : ℝ) : ℕ × Bool → ℂ := fun v =>
  if v.2 then conj (iteratedDeriv v.1 u x) else iteratedDeriv v.1 u x

/-- total spatial derivative count of a monomial in the jet variables -/
def derivCount (m : (ℕ × Bool) →₀ ℕ) : ℕ := ∑ v ∈ m.support, v.1 * m v

/-- the local charge `∫_a^b ρ_{2j}(u)` on a bounded interval -/
def localCharge (j : ℕ) (a b : ℝ) (u : ℝ → ℂ) : ℝ := ∫ x in a..b, NlsGge.Hierarchy.Positive.density j u x

end NlsGge.InfiniteVolume.Hierarchy.CP7GeneratorProbe

namespace NlsGge.InfiniteVolume.Hierarchy
open CP7GeneratorProbe

/-- `prop:IN-HIERARCHY-GENERATOR`. -/
theorem generator_euler_and_zeroCurvature :
    ∀ j : ℕ,
      -- (1) variational normalization `P_j(u) = −i δQ_{2j}/δū`: for every smooth field and every smooth variation compactly
      --     supported in a bounded interval, the real first variation of the local charge is twice the real pairing with
      --     `δQ_{2j}/δū = i P_j(u)` (on the line; no finite whole-line charge, no period factor)
      (∀ (u φ : ℝ → ℂ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ φ → ∀ a b : ℝ, a < b → tsupport φ ⊆ Set.Ioo a b →
        HasDerivAt (fun ε : ℝ => localCharge j a b (fun x => u x + (ε : ℂ) * φ x))
          (2 * (∫ x in a..b, conj (φ x) * (Complex.I * hiGenerator j u x)).re) 0) ∧
      -- (2) principal part `(−1)^{j+1} i ∂^{2j} u` plus `N_j(u)`, every monomial of `N_j` of odd field degree `d ≥ 3` and
      --     total derivative count `2j + 1 − d` (hence ≤ 2j − 2: no variable-coefficient term of order 2j − 1)
      (∃ N : MvPolynomial (ℕ × Bool) ℂ,
        (∀ m ∈ N.support, Odd m.degree ∧ 3 ≤ m.degree ∧ derivCount m + m.degree = 2 * j + 1) ∧
        ∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → ∀ x : ℝ,
          hiGenerator j u x = (-1 : ℂ) ^ (j + 1) * Complex.I * iteratedDeriv (2 * j) u x +
            MvPolynomial.eval (jetVal u x) N) ∧
      -- (3) zero-curvature identity of the temporal matrix for the same vector field, at `z = iζ/2`:
      --     `U_t − (V_j)_x + [U, V_j] = 0`, `U = −izσ₃ + [[0,q],[r,0]]`, `q_t = −2^{2j}B_{2j+1}`, `r_t = 2^{2j}C_{2j+1}`
      (∀ (q r : ℝ → ℂ), ContDiff ℝ ∞ q → ContDiff ℝ ∞ r → ∀ (ζ : ℂ) (x : ℝ),
        let z : ℂ := Complex.I * ζ / 2
        let U : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I * z, q x; r x, Complex.I * z]
        let Ut : Matrix (Fin 2) (Fin 2) ℂ :=
          !![0, -((2 : ℂ) ^ (2 * j)) * (generatorABC q r (2 * j + 1)).2.1 x;
             (2 : ℂ) ^ (2 * j) * (generatorABC q r (2 * j + 1)).2.2 x, 0]
        let Vx : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i k => deriv (fun y => temporalMatrix q r j ζ y i k) x
        Ut - Vx + (U * temporalMatrix q r j ζ x - temporalMatrix q r j ζ x * U) = 0) ∧
      -- (4) the two lowest generators
      (∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → ∀ x : ℝ,
        hiGenerator 0 u x = -Complex.I * u x ∧
        hiGenerator 1 u x = Complex.I * iteratedDeriv 2 u x - 2 * Complex.I * (‖u x‖ ^ 2 : ℝ) * u x) := by
  intro j
  refine ⟨fun u φ hu hφ a b hab hs => generator_variational_normalization j u φ hu hφ a b hab hs,
    principal_part j, fun q r hq hr ζ x => zero_curvature (q := q) (r := r) (hq := hq) (hr := hr) (j := j) (ζ := ζ) (x := x),
    fun u hu x => ⟨hiGenerator_zero u x, hiGenerator_one u (hu.of_le (by norm_num)) x⟩⟩

end NlsGge.InfiniteVolume.Hierarchy
