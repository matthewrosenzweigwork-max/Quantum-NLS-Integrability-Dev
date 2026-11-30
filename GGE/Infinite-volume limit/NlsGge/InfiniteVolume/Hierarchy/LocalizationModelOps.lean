import NlsGge.InfiniteVolume.Hierarchy.LocalizationModel
import NlsGge.InfiniteVolume.Hierarchy.LocalizationCommutator

/-!
# HI-14 inner-product model: closure under `A_L` and `J₀` (hard-chain, round 63)

`SCSpace` (LocalizationModel.lean) is closed under static's operator `hiOperator j Cf` (`A = (−1)^j ∂^{2j} + ∑ C_ν ∂^ν`,
LocalizationBilinear.lean) when the coefficients `C_ν : ℝ → ℂ →L[ℝ] ℂ` are smooth, and under `J₀ = ·(−i)` (`J0fun`,
LocalizationCommutator.lean).  `opSC`, `J0SC` are the induced maps; `J0SC_skew` is the skewness hypothesis of
`modified_energy_deriv`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff ComplexConjugate RealInnerProductSpace

namespace NlsGge.InfiniteVolume.Hierarchy.LocalizationModel

open NlsGge.InfiniteVolume.Hierarchy

theorem hiOperator_smooth (j : ℕ) {Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ} (hCf : ∀ ν, ContDiff ℝ ∞ (Cf ν)) {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (hiOperator j Cf g) := by
  unfold hiOperator principalOp remainderOp
  refine (contDiff_const.mul (iteratedDeriv_smooth hg _)).add ?_
  exact ContDiff.sum fun ν _ => (hCf ν).clm_apply (iteratedDeriv_smooth hg ν)

theorem hasCompactSupport_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) : HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      funext x; simp [Finset.sum_insert ha]
    rw [this]; exact h1.add h2

theorem hiOperator_compact (j : ℕ) (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) {g : ℝ → ℂ} (hc : HasCompactSupport g) :
    HasCompactSupport (hiOperator j Cf g) := by
  unfold hiOperator principalOp remainderOp
  refine ((iteratedDeriv_compact hc _).mul_left).add ?_
  refine hasCompactSupport_finset_sum _ _ fun ν _ => ?_
  refine (iteratedDeriv_compact hc ν).mono fun x hx h0 => hx ?_
  simp [h0]

/-- `A` on the model space -/
def opSC (j : ℕ) (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) (hCf : ∀ ν, ContDiff ℝ ∞ (Cf ν)) (f : SCSpace) : SCSpace :=
  mk (hiOperator j Cf (fn f)) (hiOperator_smooth j hCf (fn_smooth f)) (hiOperator_compact j Cf (fn_cpt f))

@[simp] theorem fn_opSC (j : ℕ) (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) (hCf : ∀ ν, ContDiff ℝ ∞ (Cf ν)) (f : SCSpace) :
    fn (opSC j Cf hCf f) = hiOperator j Cf (fn f) := rfl

/-- `J₀ = ·(−i)` on the model space -/
def J0SC (f : SCSpace) : SCSpace :=
  mk (J0fun (fn f)) (contDiff_const.mul (fn_smooth f)) ((fn_cpt f).mul_left)

@[simp] theorem fn_J0SC (f : SCSpace) : fn (J0SC f) = J0fun (fn f) := rfl

/-- `J₀` is skew for `⟪φ,ψ⟫ = Re ∫ φ̄ ψ` -/
theorem J0SC_skew (u v : SCSpace) : ⟪J0SC u, v⟫ = -⟪u, J0SC v⟫ := by
  rw [inner_eq, inner_eq, fn_J0SC, fn_J0SC]
  unfold J0fun
  have h1 : (fun x => conj (-Complex.I * fn u x) * fn v x) = fun x => Complex.I * (conj (fn u x) * fn v x) := by
    funext x; simp [map_mul, Complex.conj_I]; ring
  have h2 : (fun x => conj (fn u x) * (-Complex.I * fn v x)) = fun x => -Complex.I * (conj (fn u x) * fn v x) := by
    funext x; ring
  rw [h1, h2, integral_const_mul, integral_const_mul]
  simp [Complex.mul_re]

end NlsGge.InfiniteVolume.Hierarchy.LocalizationModel
