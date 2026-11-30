import NlsGge.InfiniteVolume.PositiveEnergy.WeightedLimit

/-!
# MO-15 (W6c, part 6): smoothness of `R_j` on the weighted Hilbert space and the derivative as a
functional of the multiplier

`R_{j,φ} = integralCLM φ ∘ remainderPoly` with `remainderPoly` a polynomial in bounded linear maps, hence
`C¹` (`weightedRemainder_contDiff`); its derivative at `x` is `integralCLM φ ∘ D remainderPoly(x)`, linear
in the multiplier `φ` (`deriv_functional`).
-/

set_option autoImplicit false
open scoped ContDiff ENNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.InfiniteVolume NlsGge.Signed

noncomputable section

theorem contDiff_aeval {E B σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing B] [NormedAlgebra ℝ B] (A : σ → E →L[ℝ] B) (P : MvPolynomial σ ℝ) :
    ContDiff ℝ 1 (fun c : E => MvPolynomial.aeval (fun i => A i c) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.aeval_C]
      exact contDiff_const
  | add P Q hP hQ =>
      simp only [map_add]
      exact hP.add hQ
  | mul_X P v hP =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact hP.mul (A v).contDiff

variable {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc) (s : ℝ)
  {T : ℝ} (hT : 0 < T)

include hb hT in
theorem remainderPoly_contDiff (j : ℕ) : ContDiff ℝ 1 (remainderPoly hp hb hS s hT j) := by
  unfold remainderPoly
  exact ((contDiff_aeval (fun i : Fin (j + 1) × Bool => jetCLM hp hb hS s hT i.1 i.2) _).sub
    ((jetCLM hp hb hS s hT j false).contDiff.pow 2)).sub ((jetCLM hp hb hS s hT j true).contDiff.pow 2)

include hb hT in
theorem weightedRemainder_fun_eq (φ : ℝ → ℝ) (hφ : Continuous φ) (j : ℕ) :
    (fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
        weightedRemainder hp hb hS s hT j φ v) =
      fun c => integralCLM φ hφ hT (remainderPoly hp hb hS s hT j c) :=
  funext fun v => weightedRemainder_eq hp hb hS s hT φ hφ j v

include hb hT in
theorem weightedRemainder_contDiff (φ : ℝ → ℝ) (hφ : Continuous φ) (j : ℕ) :
    ContDiff ℝ 1 (fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
        weightedRemainder hp hb hS s hT j φ v) := by
  rw [weightedRemainder_fun_eq hp hb hS s hT φ hφ j]
  exact (integralCLM φ hφ hT).contDiff.comp (remainderPoly_contDiff hp hb hS s hT j)

include hb hT in
/-- the derivative of `R_{j,φ}` at `x`, as a functional of the multiplier `φ` -/
theorem deriv_functional (φ : ℝ → ℝ) (hφ : Continuous φ) (j : ℕ)
    (x : WeightedCircle (convexSobolevWeight hp hS s) T) :
    HasFDerivAt (𝕜 := ℝ) (fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
        weightedRemainder hp hb hS s hT j φ v)
      ((integralCLM φ hφ hT).comp (fderiv ℝ (remainderPoly hp hb hS s hT j) x)) x := by
  rw [weightedRemainder_fun_eq hp hb hS s hT φ hφ j]
  exact (integralCLM φ hφ hT).hasFDerivAt.comp x
    (((remainderPoly_contDiff hp hb hS s hT j).differentiable (by norm_num)) x).hasFDerivAt

/-- the multiplier functional is bounded by `∫₀ᵀ |φ|` -/
theorem norm_integralCLM_le (φ : ℝ → ℝ) (hφ : Continuous φ) (hT : 0 < T) (f : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ‖integralCLM φ hφ hT f‖ ≤ (∫ x in (0 : ℝ)..T, ‖φ x‖) * ‖f‖ := by
  rw [integralCLM_apply]
  refine (intervalIntegral.norm_integral_le_integral_norm hT.le).trans ?_
  have h1 : ∫ x in (0 : ℝ)..T, ‖φ x * f (Set.projIcc 0 T hT.le x)‖ ≤
      ∫ x in (0 : ℝ)..T, ‖φ x‖ * ‖f‖ := by
    refine intervalIntegral.integral_mono_on hT.le ?_ ?_ fun x _ => ?_
    · exact ((hφ.mul (f.continuous.comp continuous_projIcc)).norm).intervalIntegrable _ _
    · exact (hφ.norm.mul continuous_const).intervalIntegrable _ _
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_mul_const]

theorem integralCLM_sub (φ φ' : ℝ → ℝ) (hφ : Continuous φ) (hφ' : Continuous φ') (hT : 0 < T)
    (f : C(Set.Icc (0 : ℝ) T, ℝ)) :
    integralCLM φ hφ hT f - integralCLM φ' hφ' hT f =
      integralCLM (fun x => φ x - φ' x) (hφ.sub hφ') hT f := by
  simp only [integralCLM_apply]
  have hf : Continuous fun x : ℝ => φ x * f (Set.projIcc 0 T hT.le x) :=
    hφ.mul (f.continuous.comp continuous_projIcc)
  have hg : Continuous fun x : ℝ => φ' x * f (Set.projIcc 0 T hT.le x) :=
    hφ'.mul (f.continuous.comp continuous_projIcc)
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  congr 1; funext x; ring

end

end NlsGge.InfiniteVolume.PositiveEnergy
