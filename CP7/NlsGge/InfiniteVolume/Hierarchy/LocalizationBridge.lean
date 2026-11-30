import NlsGge.InfiniteVolume.Hierarchy.LocalizationStructure
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBilinear

/-! CP7 HI-14 (static): bridge from the linearization `D(iP_j)(u)` to `hiOperator j (linCoef N u)`: the real-linear matrix
coefficients `C_ν(x) z = a_ν(x) z + b_ν(x) z̄` are smooth in `x`, so the integration-by-parts bounds apply. -/
set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

/-- the real-linear map `z ↦ a z + b z̄` -/
def coefCLM (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => a * z + b * conj z
      map_add' := fun z w => by simp [mul_add]; ring
      map_smul' := fun (c : ℝ) z => by simp [Complex.real_smul]; ring }

theorem coefCLM_apply (a b z : ℂ) : coefCLM a b z = a * z + b * conj z := rfl

theorem coefCLM_contDiff : ∃ Λ : (ℂ × ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ), ∀ a b, Λ (a, b) = coefCLM a b := by
  let L : (ℂ × ℂ) →ₗ[ℝ] (ℂ →L[ℝ] ℂ) :=
    { toFun := fun p => coefCLM p.1 p.2
      map_add' := fun p q => by ext z; simp [coefCLM_apply, add_mul]; ring
      map_smul' := fun (c : ℝ) p => by ext z; simp [coefCLM_apply, Complex.real_smul]; ring }
  exact ⟨LinearMap.toContinuousLinearMap L, fun a b => rfl⟩

theorem contDiff_eval_jets {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (P : JetPoly) :
    ContDiff ℝ ∞ (fun x => eval (jets u (cf u) x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P v hP => simpa only [map_mul, eval_X] using hP.mul (contDiff_jets_x hu v)

/-- the coefficient family `C_ν` of the linearization at `u` -/
def linCoef (N : MvPolynomial (ℕ × Bool) ℂ) (u : ℝ → ℂ) (ν : ℕ) (x : ℝ) : ℂ →L[ℝ] ℂ :=
  coefCLM (Complex.I * eval (jets u (cf u) x) (pderiv (ν, false) N))
    (Complex.I * eval (jets u (cf u) x) (pderiv (ν, true) N))

theorem linCoef_smooth (N : MvPolynomial (ℕ × Bool) ℂ) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (ν : ℕ) :
    ContDiff ℝ ∞ (linCoef N u ν) := by
  obtain ⟨Λ, hΛ⟩ := coefCLM_contDiff
  have e : linCoef N u ν = fun x => Λ (Complex.I * eval (jets u (cf u) x) (pderiv (ν, false) N),
      Complex.I * eval (jets u (cf u) x) (pderiv (ν, true) N)) := by
    funext x; simp only [linCoef, hΛ]
  rw [e]
  exact Λ.contDiff.comp ((contDiff_const.mul (contDiff_eval_jets hu _)).prodMk
    (contDiff_const.mul (contDiff_eval_jets hu _)))

/-- **Bridge**: `D(iP_j)(u)[g] = (−1)^j g^{(2j)} + ∑_{ν ≤ 2j−2} C_ν g^{(ν)} = hiOperator j (linCoef N u) g`. -/
theorem linearizedGenerator_eq_hiOperator (j : ℕ) :
    ∃ N : MvPolynomial (ℕ × Bool) ℂ, NonlinSupport j N ∧
      (∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → ∀ ν, ContDiff ℝ ∞ (linCoef N u ν)) ∧
      ∀ u g : ℝ → ℂ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ g → ∀ x : ℝ,
        linearizedGenerator j u g x = hiOperator j (linCoef N u) g x := by
  obtain ⟨N, hN, h⟩ := linearizedGenerator_structure j
  refine ⟨N, hN, fun u hu ν => linCoef_smooth N hu ν, fun u g hu hg x => ?_⟩
  rw [h u g hu hg x]
  unfold hiOperator principalOp remainderOp linCoef
  simp only [coefCLM_apply]

#print axioms linearizedGenerator_eq_hiOperator

/-- **Bridge for every `N` realizing the generator formula**: `D(iP_j)(u)[g] = hiOperator j (linCoef N u) g`. -/
theorem linearizedGenerator_eq_hiOperator_of (j : ℕ) (N : MvPolynomial (ℕ × Bool) ℂ) (hNs : NonlinSupport j N)
    (hP : PjFormula j N) :
    (∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → ∀ ν, ContDiff ℝ ∞ (linCoef N u ν)) ∧
      ∀ u g : ℝ → ℂ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ g → ∀ x : ℝ,
        linearizedGenerator j u g x = hiOperator j (linCoef N u) g x := by
  refine ⟨fun u hu ν => linCoef_smooth N hu ν, fun u g hu hg x => ?_⟩
  rw [linearizedGenerator_structure_of j N hNs hP u g hu hg x]
  unfold hiOperator principalOp remainderOp linCoef
  simp only [coefCLM_apply]

#print axioms linearizedGenerator_eq_hiOperator_of

end NlsGge.InfiniteVolume.Hierarchy
