import NlsGge.InfiniteVolume.Hierarchy.Generators
import NlsGge.Hierarchy.Positive.Definitions

/-! CP7 HI-14 (static): named conditional helpers on IN-HIERARCHY-GENERATOR clause (1).

`GeneratorVariational j` is the approved clause (1) of `generator_euler_and_zeroCurvature` (probe

`tsupport φ ⊆ (a,b)`, `d/dε|₀ ∫_a^b ρ_{2j}(u + εφ) = 2 Re ∫_a^b φ̄ · (i P_j(u))`.  It is a HYPOTHESIS here (hard-chain is proving it).

`linearizedGenerator j u g = D(iP_j)(u)[g]` is the real derivative of `i P_j` in direction `g`.  Formal self-adjointness
(proof of HI-14: "the real first variation of a local integral of `Q_{2j}` is twice the real pairing with `H_j`; its two real
second variations commute") is derived from clause (1) plus two regularity facts (`ChargeTwoParamC2`, `PairingDerivative`), which
hold because `ρ_{2j}` and `P_j` are polynomial in the jets, and are stated as named premises. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy
open NlsGge.Hierarchy.Positive

/-- **Clause (1)** of IN-HIERARCHY-GENERATOR (literal approved statement). -/
def GeneratorVariational (j : ℕ) : Prop :=
  ∀ (u φ : ℝ → ℂ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ φ → ∀ a b : ℝ, a < b → tsupport φ ⊆ Set.Ioo a b →
    HasDerivAt (fun ε : ℝ => ∫ x in a..b, density j (fun x => u x + (ε : ℂ) * φ x) x)
      (2 * (∫ x in a..b, conj (φ x) * (Complex.I * hiGenerator j u x)).re) 0

/-- `D(iP_j)(u)[g]`: the real directional derivative of `x ↦ i P_j(u)(x)`. -/
def linearizedGenerator (j : ℕ) (u g : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv (fun ε : ℝ => Complex.I * hiGenerator j (fun y => u y + (ε : ℂ) * g y) x) 0

/-- Regularity premise 1: the local charge is `C²` in two real parameters (true: polynomial in the parameters). -/
def ChargeTwoParamC2 (j : ℕ) : Prop :=
  ∀ (u f g : ℝ → ℂ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ a b : ℝ, a < b →
    tsupport f ⊆ Set.Ioo a b → tsupport g ⊆ Set.Ioo a b →
    ContDiff ℝ 2 (fun p : ℝ × ℝ => ∫ x in a..b,
      density j (fun x => u x + (p.1 : ℂ) * f x + (p.2 : ℂ) * g x) x)

/-- Regularity premise 2: differentiation under the integral sign for the `i P_j` pairing (true: polynomial in `δ`). -/
def PairingDerivative (j : ℕ) : Prop :=
  ∀ (u f g : ℝ → ℂ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ a b : ℝ,
    HasDerivAt (fun δ : ℝ => ∫ x in a..b, conj (f x) * (Complex.I * hiGenerator j (fun y => u y + (δ : ℂ) * g y) x))
      (∫ x in a..b, conj (f x) * linearizedGenerator j u g x) 0

/-- **Formal self-adjointness of the linearization** `⟨f, L g⟩ = ⟨g, L f⟩` (real pairing on `(a,b)`), from clause (1). -/
theorem linearized_selfAdjoint (j : ℕ) (hvar : GeneratorVariational j) (hC2 : ChargeTwoParamC2 j)
    (hpd : PairingDerivative j) (u f g : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (a b : ℝ) (hab : a < b) (hfs : tsupport f ⊆ Set.Ioo a b)
    (hgs : tsupport g ⊆ Set.Ioo a b) :
    (∫ x in a..b, conj (f x) * linearizedGenerator j u g x).re =
      (∫ x in a..b, conj (g x) * linearizedGenerator j u f x).re := by
  set Q : ℝ × ℝ → ℝ := fun p => ∫ x in a..b, density j (fun x => u x + (p.1 : ℂ) * f x + (p.2 : ℂ) * g x) x
    with hQdef
  have hQ : ContDiff ℝ 2 Q := hC2 u f g hu hf hg a b hab hfs hgs
  have hQd : Differentiable ℝ Q := hQ.differentiable (by norm_num)
  have hQ1 : ContDiff ℝ 1 (fderiv ℝ Q) := hQ.fderiv_right (m := 1) (by norm_num)
  have hQ1d : Differentiable ℝ (fderiv ℝ Q) := hQ1.differentiable (by norm_num)
  -- partial derivatives from clause (1)
  have hP : ∀ e d : ℝ, fderiv ℝ Q (e, d) (1, 0) =
      2 * (∫ x in a..b, conj (f x) * (Complex.I * hiGenerator j (fun y => u y + (e : ℂ) * f y + (d : ℂ) * g y) x)).re := by
    intro e d
    have hu' : ContDiff ℝ ∞ (fun y => u y + (e : ℂ) * f y + (d : ℂ) * g y) :=
      (hu.add (contDiff_const.mul hf)).add (contDiff_const.mul hg)
    have hv := hvar _ f hu' hf a b hab hfs
    have hline : HasDerivAt (fun s : ℝ => ((e + s, d) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add e).prodMk (hasDerivAt_const (0 : ℝ) d)
    have hQline : HasDerivAt (fun s : ℝ => Q (e + s, d)) (fderiv ℝ Q (e, d) (1, 0)) 0 :=
      (hQd (e, d)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have hfun : (fun s : ℝ => Q (e + s, d)) = fun ε : ℝ => ∫ x in a..b,
        density j (fun x => (u x + (e : ℂ) * f x + (d : ℂ) * g x) + (ε : ℂ) * f x) x := by
      funext s
      have hF : (fun x => u x + ((e + s : ℝ) : ℂ) * f x + (d : ℂ) * g x) =
          (fun x => (u x + (e : ℂ) * f x + (d : ℂ) * g x) + (s : ℂ) * f x) := by
        funext x; push_cast; ring
      simp only [hQdef, hF]
    rw [hfun] at hQline
    exact hQline.unique hv
  have hR : ∀ e d : ℝ, fderiv ℝ Q (e, d) (0, 1) =
      2 * (∫ x in a..b, conj (g x) * (Complex.I * hiGenerator j (fun y => u y + (e : ℂ) * f y + (d : ℂ) * g y) x)).re := by
    intro e d
    have hu' : ContDiff ℝ ∞ (fun y => u y + (e : ℂ) * f y + (d : ℂ) * g y) :=
      (hu.add (contDiff_const.mul hf)).add (contDiff_const.mul hg)
    have hv := hvar _ g hu' hg a b hab hgs
    have hline : HasDerivAt (fun s : ℝ => ((e, d + s) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) 0 :=
      (hasDerivAt_const (0 : ℝ) e).prodMk ((hasDerivAt_id (0 : ℝ)).const_add d)
    have hQline : HasDerivAt (fun s : ℝ => Q (e, d + s)) (fderiv ℝ Q (e, d) (0, 1)) 0 :=
      (hQd (e, d)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have hfun : (fun s : ℝ => Q (e, d + s)) = fun ε : ℝ => ∫ x in a..b,
        density j (fun x => (u x + (e : ℂ) * f x + (d : ℂ) * g x) + (ε : ℂ) * g x) x := by
      funext s
      have hF : (fun x => u x + (e : ℂ) * f x + ((d + s : ℝ) : ℂ) * g x) =
          (fun x => (u x + (e : ℂ) * f x + (d : ℂ) * g x) + (s : ℂ) * g x) := by
        funext x; push_cast; ring
      simp only [hQdef, hF]
    rw [hfun] at hQline
    exact hQline.unique hv
  -- second derivatives
  have hD2 : ∀ p : ℝ × ℝ, ∀ v : ℝ × ℝ, ∀ w : ℝ × ℝ,
      HasDerivAt (fun s : ℝ => fderiv ℝ Q (p.1 + s * v.1, p.2 + s * v.2) w)
        (fderiv ℝ (fderiv ℝ Q) p v w) 0 := by
    intro p v w
    have hl : HasDerivAt (fun s : ℝ => ((p.1 + s * v.1, p.2 + s * v.2) : ℝ × ℝ)) v 0 := by
      have h1 : HasDerivAt (fun s : ℝ => p.1 + s * v.1) v.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
      have h2 : HasDerivAt (fun s : ℝ => p.2 + s * v.2) v.2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
      exact h1.prodMk h2
    have h3 := (hQ1d p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have h4 := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    exact h4
  have hsym : fderiv ℝ (fderiv ℝ Q) (0, 0) (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ Q) (0, 0) (1, 0) (0, 1) :=
    (hQ.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness])) (0, 1) (1, 0)
  -- first: ∂_δ of the f-pairing
  have hA : fderiv ℝ (fderiv ℝ Q) (0, 0) (0, 1) (1, 0) =
      2 * (∫ x in a..b, conj (f x) * linearizedGenerator j u g x).re := by
    have h1 := hD2 (0, 0) (0, 1) (1, 0)
    have hfun : (fun s : ℝ => fderiv ℝ Q ((0, 0).1 + s * (0, 1).1, (0, 0).2 + s * (0, 1).2) (1, 0)) =
        fun s : ℝ => 2 * (∫ x in a..b, conj (f x) *
          (Complex.I * hiGenerator j (fun y => u y + (s : ℂ) * g y) x)).re := by
      funext s
      simp only
      rw [hP]
      have hF : (fun y => u y + ((0 + s * 0 : ℝ) : ℂ) * f y + ((0 + s * 1 : ℝ) : ℂ) * g y) =
          (fun y => u y + (s : ℂ) * g y) := by funext y; push_cast; ring
      simp only [hF]
    rw [hfun] at h1
    have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hpd u f g hu hf hg a b)).const_mul 2
    exact h1.unique h2
  have hB : fderiv ℝ (fderiv ℝ Q) (0, 0) (1, 0) (0, 1) =
      2 * (∫ x in a..b, conj (g x) * linearizedGenerator j u f x).re := by
    have h1 := hD2 (0, 0) (1, 0) (0, 1)
    have hfun : (fun s : ℝ => fderiv ℝ Q ((0, 0).1 + s * (1, 0).1, (0, 0).2 + s * (1, 0).2) (0, 1)) =
        fun s : ℝ => 2 * (∫ x in a..b, conj (g x) *
          (Complex.I * hiGenerator j (fun y => u y + (s : ℂ) * f y) x)).re := by
      funext s
      simp only
      rw [hR]
      have hF : (fun y => u y + ((0 + s * 1 : ℝ) : ℂ) * f y + ((0 + s * 0 : ℝ) : ℂ) * g y) =
          (fun y => u y + (s : ℂ) * f y) := by funext y; push_cast; ring
      simp only [hF]
    rw [hfun] at h1
    have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hpd u g f hu hg hf a b)).const_mul 2
    exact h1.unique h2
  linarith [hsym, hA, hB]

#print axioms linearized_selfAdjoint

end NlsGge.InfiniteVolume.Hierarchy
