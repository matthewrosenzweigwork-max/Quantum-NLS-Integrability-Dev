import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! LLFP-Q3-003 support (contract-free, generic): the two algebraic expansions of the variance.

* quantum: `⟪x - s ψ, x - s ψ⟫ = ⟪x,x⟫ - s conj⟪ψ,x⟫ - conj s ⟪ψ,x⟫ + conj s s` for a unit vector `ψ`;
* classical: for a probability measure and integrable symbols `b_i` with integrable products
  `conj b_i · b_k`,
  `∫ ‖Σ b_i - σ‖² = Σ_{i,k} ∫ conj b_i b_k - σ conj(Σ ∫ b_i) - conj σ Σ ∫ b_i + conj σ σ`
  (the hazard of the record: complex modulus squared, adjoint symbol = complex conjugate). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ3003

section Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem inner_sub_smul_self (x ψ : H) (s : ℂ) (hψ : ‖ψ‖ = 1) :
    inner ℂ (x - s • ψ) (x - s • ψ) =
      inner ℂ x x - s * conj (inner ℂ ψ x) - conj s * inner ℂ ψ x + conj s * s := by
  have h1 : inner ℂ x ψ = conj (inner ℂ ψ x) := (inner_conj_symm x ψ).symm
  have h2 : inner ℂ ψ ψ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, h1, h2]
  ring

theorem inner_sum_sum {ι : Type*} (S : Finset ι) (W : ι → H) :
    inner ℂ (∑ i ∈ S, W i) (∑ i ∈ S, W i) = ∑ i ∈ S, ∑ k ∈ S, inner ℂ (W i) (W k) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]

theorem inner_sum_right' {ι : Type*} (S : Finset ι) (ψ : H) (W : ι → H) :
    inner ℂ ψ (∑ i ∈ S, W i) = ∑ i ∈ S, inner ℂ ψ (W i) := inner_sum S W ψ

end Quantum

section Limits

/-- Pure complex-sequence algebra: the limit of the expanded variance. -/
theorem tendsto_variance_expansion {ι : Type*} (S : Finset ι) (a : ι → ι → ℕ → ℂ)
    (p : ι → ℕ → ℂ) (s : ℕ → ℂ) (J : ι → ι → ℂ) (P : ι → ℂ) (σ : ℂ)
    (ha : ∀ i k, Tendsto (a i k) atTop (𝓝 (J i k))) (hp : ∀ i, Tendsto (p i) atTop (𝓝 (P i)))
    (hs : Tendsto s atTop (𝓝 σ)) :
    Tendsto (fun l => ∑ i ∈ S, ∑ k ∈ S, a i k l - s l * conj (∑ i ∈ S, p i l) -
        conj (s l) * ∑ i ∈ S, p i l + conj (s l) * s l) atTop
      (𝓝 (∑ i ∈ S, ∑ k ∈ S, J i k - σ * conj (∑ i ∈ S, P i) - conj σ * ∑ i ∈ S, P i +
        conj σ * σ)) := by
  have hJ : Tendsto (fun l => ∑ i ∈ S, ∑ k ∈ S, a i k l) atTop (𝓝 (∑ i ∈ S, ∑ k ∈ S, J i k)) :=
    tendsto_finsetSum S fun i _ => tendsto_finsetSum S fun k _ => ha i k
  have hP : Tendsto (fun l => ∑ i ∈ S, p i l) atTop (𝓝 (∑ i ∈ S, P i)) :=
    tendsto_finsetSum S fun i _ => hp i
  have hPc : Tendsto (fun l => conj (∑ i ∈ S, p i l)) atTop (𝓝 (conj (∑ i ∈ S, P i))) :=
    (Complex.continuous_conj.tendsto _).comp hP
  have hsc : Tendsto (fun l => conj (s l)) atTop (𝓝 (conj σ)) :=
    (Complex.continuous_conj.tendsto _).comp hs
  exact ((hJ.sub (hs.mul hPc)).sub (hsc.mul hP)).add (hsc.mul hs)

end Limits

section Classical

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]

/-- Classical expansion of `∫ ‖Σ b_i - σ‖² dν` for integrable symbols with integrable products. -/
theorem integral_norm_sq_sum_sub {ι : Type*} (S : Finset ι) (b : ι → E → ℂ) (σ : ℂ)
    (hb : ∀ i, Integrable (b i) ν)
    (hbb : ∀ i k, Integrable (fun u => conj (b i u) * b k u) ν) :
    ((∫ u, ‖∑ i ∈ S, b i u - σ‖ ^ 2 ∂ν : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ k ∈ S, ∫ u, conj (b i u) * b k u ∂ν -
        σ * conj (∑ i ∈ S, ∫ u, b i u ∂ν) - conj σ * ∑ i ∈ S, ∫ u, b i u ∂ν + conj σ * σ := by
  set f : E → ℂ := fun u => ∑ i ∈ S, b i u with hf
  have hfi : Integrable f ν := integrable_finsetSum S fun i _ => hb i
  have hfci : Integrable (fun u => conj (f u)) ν :=
    ContinuousLinearMap.integrable_comp (Complex.conjCLE.toContinuousLinearMap) hfi
  have hffi : Integrable (fun u => conj (f u) * f u) ν := by
    have : (fun u => conj (f u) * f u) = fun u => ∑ i ∈ S, ∑ k ∈ S, conj (b i u) * b k u := by
      funext u
      simp only [hf, map_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [this]
    exact integrable_finsetSum S fun i _ => integrable_finsetSum S fun k _ => hbb i k
  have hpt : ∀ u, ((‖f u - σ‖ ^ 2 : ℝ) : ℂ) =
      conj (f u) * f u - σ * conj (f u) - conj σ * f u + conj σ * σ := by
    intro u
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub]
    ring
  rw [← integral_complex_ofReal]
  have e1 : (fun u => ((‖∑ i ∈ S, b i u - σ‖ ^ 2 : ℝ) : ℂ)) =
      fun u => conj (f u) * f u - σ * conj (f u) - conj σ * f u + conj σ * σ :=
    funext fun u => hpt u
  have hB : Integrable (fun u => σ * conj (f u)) ν := hfci.const_mul σ
  have hC : Integrable (fun u => conj σ * f u) ν := hfi.const_mul (conj σ)
  have hAB : Integrable (fun u => conj (f u) * f u - σ * conj (f u)) ν := hffi.sub hB
  have hABC : Integrable (fun u => conj (f u) * f u - σ * conj (f u) - conj σ * f u) ν := hAB.sub hC
  rw [e1, integral_add hABC (integrable_const _), integral_sub hAB hC, integral_sub hffi hB,
    integral_const_mul, integral_const_mul, integral_conj, integral_const]
  simp only [probReal_univ, one_smul, hf]
  rw [integral_finsetSum S fun i _ => hb i]
  have e2 : (fun u => conj (∑ i ∈ S, b i u) * ∑ i ∈ S, b i u) =
      fun u => ∑ i ∈ S, ∑ k ∈ S, conj (b i u) * b k u := by
    funext u
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [e2, integral_finset_sum S fun i _ => integrable_finsetSum S fun k _ => hbb i k]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ rfl) rfl) rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_finset_sum S fun k _ => hbb i k

end Classical

end LLFPQ3003

end LiebLiniger.FixedPeriod.Quantum
end
