import NlsGge.InfiniteVolume.Hierarchy.LocalizationBilinear
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBridge
import NlsGge.InfiniteVolume.Hierarchy.LocalizationEvalBound

/-! CP7 HI-14 (static): the commutator `[J₀, A]` with `J₀ = ·(−i)` of `A = (−1)^j ∂^{2j} + R` is the order-`≤ 2j−2` operator with
coefficients `[J₀, C_ν] = J₀ C_ν − C_ν J₀`, whose `x`-derivatives are bounded by twice those of `C_ν`; hence it satisfies the same
integration-by-parts pairing bound as `R`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

/-- `J₀ z = −i z` as a real-linear map -/
def J0CLM : ℂ →L[ℝ] ℂ := coefCLM (-Complex.I) 0

theorem J0CLM_apply (z : ℂ) : J0CLM z = -Complex.I * z := by simp [J0CLM, coefCLM_apply]

theorem norm_J0CLM_le : ‖J0CLM‖ ≤ 1 := by simpa [J0CLM] using coefCLM_norm_le (-Complex.I) 0

/-- the coefficient commutator -/
def commCoef (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) (ν : ℕ) (x : ℝ) : ℂ →L[ℝ] ℂ :=
  J0CLM.comp (Cf ν x) - (Cf ν x).comp J0CLM

/-- `J₀ f` -/
def J0fun (f : ℝ → ℂ) : ℝ → ℂ := fun y => -Complex.I * f y

theorem commutator_eq_remainder (j : ℕ) (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    -Complex.I * hiOperator j Cf f x - hiOperator j Cf (J0fun f) x = remainderOp j (commCoef Cf) f x := by
  have hd : ∀ n, iteratedDeriv n (J0fun f) x = -Complex.I * iteratedDeriv n f x := fun n =>
    iteratedDeriv_const_mul (-Complex.I) ((hf.contDiffAt).of_le (by exact_mod_cast le_top))
  unfold hiOperator principalOp remainderOp
  simp only [hd, commCoef, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, J0CLM_apply,
    Finset.sum_sub_distrib]
  have h : -Complex.I * ∑ ν ∈ Finset.range (2 * j - 1), (Cf ν x) (iteratedDeriv ν f x) =
      ∑ ν ∈ Finset.range (2 * j - 1), -Complex.I * (Cf ν x) (iteratedDeriv ν f x) := Finset.mul_sum _ _ _
  have h2 : ∀ ν ∈ Finset.range (2 * j - 1), (Cf ν x) (-Complex.I * iteratedDeriv ν f x) =
      (Cf ν x) (-Complex.I * iteratedDeriv ν f x) := fun _ _ => rfl
  rw [mul_add, h]
  ring

#print axioms commutator_eq_remainder

theorem iteratedDeriv_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Λ : E →L[ℝ] F) (b : ℕ) :
    ∀ (C : ℝ → E), ContDiff ℝ ∞ C → ∀ x : ℝ, iteratedDeriv b (fun y => Λ (C y)) x = Λ (iteratedDeriv b C x) := by
  induction b with
  | zero => intro C _ x; simp
  | succ b ih =>
    intro C hC x
    have hd : deriv (fun y => Λ (C y)) = fun y => Λ (deriv C y) := funext fun y =>
      (Λ.hasFDerivAt.comp_hasDerivAt y (((hC.differentiable (by simp)) y).hasDerivAt)).deriv
    rw [iteratedDeriv_succ', hd, ih (deriv C) (contDiff_infty_iff_deriv.mp hC).2 x, iteratedDeriv_succ']

/-- the commutation map `T ↦ J₀ T − T J₀` as a continuous linear map -/
def commΛ : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.compL ℝ ℂ ℂ ℂ J0CLM - (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip J0CLM

theorem commΛ_apply (T : ℂ →L[ℝ] ℂ) : commΛ T = J0CLM.comp T - T.comp J0CLM := rfl

theorem norm_commΛ_le (T : ℂ →L[ℝ] ℂ) : ‖commΛ T‖ ≤ 2 * ‖T‖ := by
  rw [commΛ_apply]
  have h1 : ‖J0CLM.comp T‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_J0CLM_le, norm_nonneg T, norm_nonneg J0CLM])
  have h2 : ‖T.comp J0CLM‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_J0CLM_le, norm_nonneg T, norm_nonneg J0CLM])
  calc _ ≤ ‖J0CLM.comp T‖ + ‖T.comp J0CLM‖ := norm_sub_le _ _
    _ ≤ 2 * ‖T‖ := by linarith

theorem commCoef_eq (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) (ν : ℕ) : commCoef Cf ν = fun x => commΛ (Cf ν x) := rfl

theorem commCoef_smooth (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) (hC : ∀ ν, ContDiff ℝ ∞ (Cf ν)) (ν : ℕ) :
    ContDiff ℝ ∞ (commCoef Cf ν) := by
  rw [commCoef_eq]; exact commΛ.contDiff.comp (hC ν)

theorem commCoef_deriv_bound (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) (hC : ∀ ν, ContDiff ℝ ∞ (Cf ν)) (K : ℝ) (ν b : ℕ)
    (hb : ∀ x, ‖iteratedDeriv b (Cf ν) x‖ ≤ K) (x : ℝ) :
    ‖iteratedDeriv b (commCoef Cf ν) x‖ ≤ 2 * K := by
  rw [commCoef_eq, iteratedDeriv_clm_comp commΛ b (Cf ν) (hC ν) x]
  exact (norm_commΛ_le _).trans (by linarith [hb x])

/-- **`|⟨f, [J₀,A] f⟩| ≤ 2 C_j K ‖f‖²_{H^{j-1}}`**: the commutator is the order-`≤ 2j−2` operator with coefficients `[J₀,C_ν]`. -/
theorem commutator_pairing_bound (j : ℕ) (hj : 1 ≤ j) :
    ∃ Cj : ℝ, 0 < Cj ∧ ∀ K : ℝ, 0 ≤ K → ∀ Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ, (∀ ν, ContDiff ℝ ∞ (Cf ν)) →
      (∀ ν, ν + 2 ≤ 2 * j → ∀ b, b ≤ j - 1 → ∀ x, ‖iteratedDeriv b (Cf ν) x‖ ≤ K) →
      ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
        |∫ x, (starRingEnd ℂ (f x) * (-Complex.I * hiOperator j Cf f x - hiOperator j Cf (J0fun f) x)).re| ≤
          Cj * (2 * K) * lineSobolevNormSq (j - 1) f := by
  obtain ⟨Cj, hCj, h⟩ := remainder_pairing_bound j hj
  refine ⟨Cj, hCj, fun K hK Cf hC hb f hf hfc => ?_⟩
  have e : (fun x => (starRingEnd ℂ (f x) * (-Complex.I * hiOperator j Cf f x - hiOperator j Cf (J0fun f) x)).re) =
      fun x => (starRingEnd ℂ (f x) * remainderOp j (commCoef Cf) f x).re := by
    funext x; rw [commutator_eq_remainder j Cf f hf x]
  rw [e]
  exact h (2 * K) (by positivity) (commCoef Cf) (commCoef_smooth Cf hC)
    (fun ν hν b hbj x => commCoef_deriv_bound Cf hC K ν b (hb ν hν b hbj) x) f hf hfc

#print axioms commutator_pairing_bound


end NlsGge.InfiniteVolume.Hierarchy
