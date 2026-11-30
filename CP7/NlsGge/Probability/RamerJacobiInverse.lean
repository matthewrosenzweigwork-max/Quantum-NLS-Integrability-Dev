import NlsGge.Probability.RamerJacobiDivergence
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# H-C¹ regularity of the inverse displacement

For the same homeomorphism T=I+iK, the inverse displacement is literally
-K composed with T.symm. Its H derivative is constructed with the inverse of
I+D, using the inverse function theorem only on the genuine CM fibers.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace NlsGge.Probability.RamerJacobiInverse
open NlsGge.Analysis.RegularizedDeterminant

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The right ideal action is a continuous bilinear map for the genuine HS
norm and the operator norm. -/
def precomposition : HilbertSchmidt H H →L[ℝ] (H →L[ℝ] H) →L[ℝ] HilbertSchmidt H H :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun A R => HilbertSchmidt.precompose A R)
      (fun A B R => by apply HilbertSchmidt.ext; intro h; simp)
      (fun c A R => by apply HilbertSchmidt.ext; intro h; simp)
      (fun A R S => by apply HilbertSchmidt.ext; intro h; simp)
      (fun c A R => by apply HilbertSchmidt.ext; intro h; simp))
    1 (fun A R => by
      change ‖HilbertSchmidt.precompose A R‖ ≤ 1 * ‖A‖ * ‖R‖
      rw [one_mul]
      exact HilbertSchmidt.norm_precompose_le A R)

@[simp] theorem precomposition_apply (A : HilbertSchmidt H H) (R : H →L[ℝ] H) :
    precomposition A R = HilbertSchmidt.precompose A R := rfl

end Hilbert

local instance cmComplete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ] :
    CompleteSpace (CameronMartinSpace γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (gaussianDualToL2 γ))).topologicalClosure
  infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ]

/-- The inverse field has the original CM displacement and no new model. -/
def inverseDisplacement (T : E ≃ₜ E) (K : E → CameronMartinSpace γ) :
    E → CameronMartinSpace γ := fun y => -K (T.symm y)

/-- The derivative is a genuine HS operator; bounded invertibility is used
in the regularity theorem below, not built into a theorem-shaped definition. -/
def inverseDerivative (T : E ≃ₜ E)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
    (y : E) : HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ) :=
  -HilbertSchmidt.precompose (D (T.symm y))
    (Ring.inverse (1 + HilbertSchmidt.toCLM (D (T.symm y))))

/-- The inverse homeomorphism is the identity plus the SAME displacement. -/
theorem inverse_transform (T : E ≃ₜ E) {K : E → CameronMartinSpace γ}
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x)) (y : E) :
    T.symm y = y + cameronMartinInclusion γ (inverseDisplacement γ T K y) := by
  have h := hT (T.symm y)
  rw [T.apply_symm_apply] at h
  dsimp only [inverseDisplacement]
  rw [map_neg]
  calc
    T.symm y = (T.symm y + cameronMartinInclusion γ (K (T.symm y))) -
        cameronMartinInclusion γ (K (T.symm y)) := by abel
    _ = y + -cameronMartinInclusion γ (K (T.symm y)) := by rw [← h]; abel

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- The inverse displacement is continuous in the CM norm. -/
theorem continuous_inverseDisplacement (T : E ≃ₜ E)
    {K : E → CameronMartinSpace γ} (hK : Continuous K) :
    Continuous (inverseDisplacement γ T K) :=
  (hK.comp T.symm.continuous).neg

/-- The constructed inverse derivative is continuous in HS norm. -/
theorem continuous_inverseDerivative (T : E ≃ₜ E)
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hDc : Continuous D) (hinv : ∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))) :
    Continuous (inverseDerivative γ T D) := by
  have hA : Continuous (fun x => (1 : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ) +
      HilbertSchmidt.toCLM (D x)) :=
    continuous_const.add (HilbertSchmidt.toCLMContinuous.continuous.comp hDc)
  have hR : Continuous (fun x => Ring.inverse
      (1 + HilbertSchmidt.toCLM (D x))) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨u, hu⟩ := hinv x
    have hI := NormedRing.inverse_continuousAt u
    rw [hu] at hI
    exact hI.comp (f := fun z : E =>
      (1 : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ) + HilbertSchmidt.toCLM (D z))
      hA.continuousAt
  have hpair : Continuous (fun y => (D (T.symm y),
      Ring.inverse (1 + HilbertSchmidt.toCLM (D (T.symm y))))) :=
    (hDc.comp T.symm.continuous).prodMk (hR.comp T.symm.continuous)
  have hp := (precomposition (H := CameronMartinSpace γ)).continuous₂.comp hpair
  simp only [Function.comp_def, precomposition_apply] at hp
  exact hp.neg

/-- Pointwise invertibility transfers to I plus the inverse HS derivative. -/
theorem isUnit_inverseDerivative (T : E ≃ₜ E)
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hinv : ∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))) (y : E) :
    IsUnit (1 + HilbertSchmidt.toCLM (inverseDerivative γ T D y)) := by
  obtain ⟨u, hu⟩ := hinv (T.symm y)
  have he : 1 + HilbertSchmidt.toCLM (inverseDerivative γ T D y) =
      ((u⁻¹ : (CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)ˣ) :
        CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ) := by
    have hc := u.mul_inv
    rw [hu] at hc
    simp only [inverseDerivative, HilbertSchmidt.toCLM_neg, HilbertSchmidt.toCLM_precompose,
      ← hu, Ring.inverse_unit]
    apply ContinuousLinearMap.ext
    intro h
    have hh := DFunLike.congr_fun hc h
    simp only [mul_apply_eq_comp, add_apply, one_apply_eq_self] at hh
    simp only [add_apply, one_apply_eq_self, neg_apply,
      ContinuousLinearMap.comp_apply]
    have hh' := congrArg
      (fun z => z - HilbertSchmidt.toCLM (D (T.symm y))
        ((↑(u⁻¹) : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ) h)) hh
    simpa only [add_sub_cancel_right, sub_eq_add_neg, add_neg_cancel_right] using hh'.symm
  rw [he]
  exact Units.isUnit _

/-- The inverse field has precisely the H derivative dictated by the approved
root. The inverse-function theorem is applied to a CM-to-CM fiber map. -/
theorem hasFDerivAt_inverseDisplacement (T : E ≃ₜ E)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (hDc : Continuous D) (hinv : ∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))) (y : E) :
    HasFDerivAt
      (fun h : CameronMartinSpace γ => inverseDisplacement γ T K
        (y + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (inverseDerivative γ T D y)) 0 := by
  let x := T.symm y
  have hy : T x = y := T.apply_symm_apply y
  let F : CameronMartinSpace γ → CameronMartinSpace γ :=
    fun h => h + K (x + cameronMartinInclusion γ h) - K x
  let G : CameronMartinSpace γ → CameronMartinSpace γ :=
    fun h => h - K (T.symm (y + cameronMartinInclusion γ h)) + K x
  have hf : HasFDerivAt F
      (ContinuousLinearMap.id ℝ (CameronMartinSpace γ) + HilbertSchmidt.toCLM (D x)) 0 :=
    ((hasFDerivAt_id (0 : CameronMartinSpace γ)).add (hD x)).sub_const (K x)
  have hFc : ContDiff ℝ 1 F :=
    ((contDiff_id.add (RamerJacobiProbe.contDiff_one_cm_fiber γ hD hDc x)).sub contDiff_const)
  obtain ⟨u, hu⟩ := hinv x
  let L := ContinuousLinearEquiv.ofUnit u
  have hL : (L : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ) =
      ContinuousLinearMap.id ℝ (CameronMartinSpace γ) + HilbertSchmidt.toCLM (D x) := hu
  have hs : HasStrictFDerivAt F
      (L : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ) 0 := by
    rw [hL]
    exact hFc.contDiffAt.hasStrictFDerivAt' hf one_ne_zero
  have hleft : ∀ h, G (F h) = h := by
    intro h
    have he : y + cameronMartinInclusion γ (F h) = T (x + cameronMartinInclusion γ h) := by
      rw [← hy]
      simp only [F, hT, map_sub, map_add]
      abel
    simp only [G, he, T.symm_apply_apply, F]
    abel
  have hG : HasFDerivAt G
      (L.symm : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ) 0 := by
    have hi := (hs.to_local_left_inverse (Eventually.of_forall hleft)).hasFDerivAt
    simpa only [F, map_zero, add_zero, zero_add, sub_self] using hi
  have he : (fun h : CameronMartinSpace γ => (G h - h) - K x) =
      (fun h : CameronMartinSpace γ => inverseDisplacement γ T K
        (y + cameronMartinInclusion γ h)) := by
    funext h
    simp only [G, inverseDisplacement]
    abel
  have hInv : (L.symm : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ) =
      Ring.inverse (1 + HilbertSchmidt.toCLM (D x)) := by
    rw [← hu, Ring.inverse_unit]
    rfl
  have hder : (L.symm : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ) -
      ContinuousLinearMap.id ℝ (CameronMartinSpace γ) =
      HilbertSchmidt.toCLM (inverseDerivative γ T D y) := by
    rw [hInv]
    have hc := Ring.mul_inverse_cancel (1 + HilbertSchmidt.toCLM (D x)) (hinv x)
    apply ContinuousLinearMap.ext
    intro h
    have hh := DFunLike.congr_fun hc h
    simp only [mul_apply_eq_comp, add_apply, one_apply_eq_self] at hh
    simp only [sub_apply, ContinuousLinearMap.id_apply, inverseDerivative,
      HilbertSchmidt.toCLM_neg, HilbertSchmidt.toCLM_precompose, neg_apply,
      ContinuousLinearMap.comp_apply]
    change _ = -HilbertSchmidt.toCLM (D x) (Ring.inverse (1 + HilbertSchmidt.toCLM (D x)) h)
    calc
      _ = Ring.inverse (1 + HilbertSchmidt.toCLM (D x)) h -
          (Ring.inverse (1 + HilbertSchmidt.toCLM (D x)) h +
            HilbertSchmidt.toCLM (D x) (Ring.inverse (1 + HilbertSchmidt.toCLM (D x)) h)) := by
        rw [hh]
      _ = _ := by abel
  have hout := (hG.sub (hasFDerivAt_id (0 : CameronMartinSpace γ))).sub_const (K x)
  change HasFDerivAt (fun h => (G h - h) - K x) _ _ at hout
  rw [he, hder] at hout
  exact hout

end NlsGge.Probability.RamerJacobiInverse
