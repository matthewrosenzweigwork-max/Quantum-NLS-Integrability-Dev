import NlsGge.Probability.RamerJacobiDivergence
import NlsGge.Probability.CameronMartin
import NlsGge.Analysis.RegularizedDeterminant.Det2Product
import Mathlib.Data.Finset.Preimage
import NlsGge.Probability.FourierCameronMartin
import NlsGge.ThirdConsultation.PDE.BirkhoffRaw
import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.Measure.CountableGaussian
import NlsGge.Sobolev.RawCoordinateEvaluation
import Mathlib.Logic.Equiv.Nat
import NlsGge.Probability.RamerJacobiLimits
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import NlsGge.Probability.RamerJacobi
import NlsGge.Analysis.RegularizedDeterminant.IdealAndTransport
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.Normed.Operator.Basic

/-! hard-chain3 self-contained concatenation (frozen files copied verbatim, imports merged):
   sonnetA_step5b.lean, hc2_s5_c1.lean, sonnetA_step5d2.lean, hc3_s5_c2.lean, sonnetA_assembly_all.lean[179..]. -/

/-!
The following Ramer projection definitions are byte-identical to the revised
IN-RAMER packet (not yet independently admitted), copied to avoid importing its hole.
The direct projection-limit divergence definitions below are submitted
for independent definition review together with the statement. They introduce
no axioms and contain no provisional definition bodies.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

-- Completeness is proved from the admitted closed-subspace definition;
-- it is not an additional theorem hypothesis.
local instance cmCompleteSonnetA
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ] :
    CompleteSpace (NlsGge.Probability.CameronMartinSpace γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (NlsGge.Probability.gaussianDualToL2 γ))).topologicalClosure
  infer_instance

open NlsGge.Analysis.RegularizedDeterminant

-- RamerJacobiProbe definitions: imported from NlsGge.Probability.RamerJacobiDivergence (byte-identical bodies).


namespace NlsGge.Signed.Periodic.GaussianJacobianProbe
open NlsGge.Probability NlsGge.Analysis.RegularizedDeterminant

/-- Real h¹ coefficient model; equivalent to the manuscript bracket weight. -/
def h1Weight (n : ℤ) : ℝ := 1 + (n : ℝ) ^ 2
instance : Fact (∀ n, 0 < h1Weight n) := ⟨fun n => by unfold h1Weight; positivity⟩
abbrev H1 := NlsGge.Pilot.WeightedRealHilbert h1Weight

def coefficients {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E →L[ℝ] H1) (x : E) : ℤ → ℂ :=
  (show NlsGge.Pilot.WeightedHilbert h1Weight from e x)

/-- Compression evaluated at x_N=P_N x (the base point is explicit). -/
def compressionAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (P : E →L[ℝ] E) (x : E) :
    LinearMap.range P.toLinearMap →ₗ[ℝ] LinearMap.range P.toLinearMap :=
  P.toLinearMap.rangeRestrict.comp
    ((fderiv ℝ T (P x)).toLinearMap.comp (LinearMap.range P.toLinearMap).subtype)

/-- Only a finite sum is used: all arguments are actual finite sections. -/
def finiteDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℤ → ℝ) (c : E → ℤ → ℂ) (T : E → E)
    (P : ℕ → E →L[ℝ] E) (N : ℕ) (x : E) : ℝ :=
  |LinearMap.det (compressionAt T (P N) x)| *
    Real.exp (-(∑ n ∈ NlsGge.Pilot.symmetricModes N,
        q n * ‖c (P N (T (P N x))) n‖ ^ 2) +
      ∑ n ∈ NlsGge.Pilot.symmetricModes N, q n * ‖c (P N x) n‖ ^ 2)

end NlsGge.Signed.Periodic.GaussianJacobianProbe




/-! sonnet-a IN-GAUSSIAN-JACOBIAN step 1b: E-level centering.  Part 1 is a verbatim copy of the frozen reuse
step 1a (reuse_step1_coord_mean.lean); part 2 (new) derives `∀ ell, ∫ ell dγ = 0` from the coefficient law and
injectivity of `e`.  Uses the prelude (probe definitions `H1`, `coefficients`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory

namespace NlsGge.Signed.Periodic.ReuseStep1

theorem integral_re_complexGaussian (a : ℝ) :
    ∫ z : ℂ, RCLike.re z ∂(NlsGge.Measure.complexGaussian a) = 0 := by
  unfold NlsGge.Measure.complexGaussian
  rw [integral_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
    (show Continuous (fun z : ℂ => RCLike.re z) from Complex.continuous_re).aestronglyMeasurable]
  have hfun : (fun p : ℝ × ℝ => RCLike.re (Complex.measurableEquivRealProd.symm p)) = fun p => p.1 := rfl
  rw [hfun, integral_fun_fst (fun x : ℝ => x)]
  simp

theorem integral_im_complexGaussian (a : ℝ) :
    ∫ z : ℂ, RCLike.im z ∂(NlsGge.Measure.complexGaussian a) = 0 := by
  unfold NlsGge.Measure.complexGaussian
  rw [integral_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
    (show Continuous (fun z : ℂ => RCLike.im z) from Complex.continuous_im).aestronglyMeasurable]
  have hfun : (fun p : ℝ × ℝ => RCLike.im (Complex.measurableEquivRealProd.symm p)) = fun p => p.2 := rfl
  rw [hfun, integral_fun_snd (fun x : ℝ => x)]
  simp

theorem integral_complexGaussian_id (a : ℝ) :
    ∫ z : ℂ, z ∂(NlsGge.Measure.complexGaussian a) = 0 := by
  have hint : Integrable (fun z : ℂ => z) (NlsGge.Measure.complexGaussian a) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (NlsGge.Measure.integrable_complexGaussian_sqNorm a))
      (show Continuous (fun z : ℂ => z) from continuous_id).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [Pi.add_apply]
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1/2)]
  apply Complex.ext
  · rw [Complex.zero_re, show (∫ z : ℂ, z ∂(NlsGge.Measure.complexGaussian a)).re =
      RCLike.re (∫ z : ℂ, z ∂(NlsGge.Measure.complexGaussian a)) from rfl, ← integral_re hint]
    exact integral_re_complexGaussian a
  · rw [Complex.zero_im, show (∫ z : ℂ, z ∂(NlsGge.Measure.complexGaussian a)).im =
      RCLike.im (∫ z : ℂ, z ∂(NlsGge.Measure.complexGaussian a)) from rfl, ← integral_im hint]
    exact integral_im_complexGaussian a

theorem integral_countableComplexGaussian_coord (q : ℤ → ℝ) (n : ℤ) :
    ∫ z : ℤ → ℂ, z n ∂(NlsGge.Measure.countableComplexGaussian q) = 0 := by
  have h := integral_map (μ := NlsGge.Measure.countableComplexGaussian q)
    (φ := fun z : ℤ → ℂ => z n) (measurable_pi_apply n).aemeasurable
    (show Continuous (fun w : ℂ => w) from continuous_id).aestronglyMeasurable
  rw [NlsGge.Measure.countableComplexGaussian_map_eval q n] at h
  rw [← h]
  exact integral_complexGaussian_id (q n)

end NlsGge.Signed.Periodic.ReuseStep1

namespace NlsGge.Signed.Periodic.SonnetAStep1b
open NlsGge.Signed.Periodic.GaussianJacobianProbe NlsGge.Signed.Periodic.ReuseStep1

/-- The n-th coefficient of `e x` is a continuous real-linear functional of `x`. -/
def coordCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E →L[ℝ] H1) (n : ℤ) : E →L[ℝ] ℂ :=
  (NlsGge.Pilot.rawCoordinateCLM h1Weight n).comp e

theorem coordCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E →L[ℝ] H1) (n : ℤ) (x : E) :
    coordCLM e n x = coefficients e x n :=
  NlsGge.Pilot.rawCoordinateCLM_apply h1Weight n (e x)

/-- Step 1b: the Gaussian `γ` is centered, hence every continuous functional integrates to zero. -/
theorem gaussian_centered {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (e : E →L[ℝ] H1) (he : Function.Injective e) (q : ℤ → ℝ)
    (γ : Measure E) [IsGaussian γ]
    (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q) :
    ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0 := by
  intro ell
  have hint : Integrable id γ := IsGaussian.integrable_id
  have hmeas : Measurable (coefficients e) := by
    refine Measurable.of_eval fun n => ?_
    have : (fun x => coefficients e x n) = fun x => coordCLM e n x :=
      funext fun x => (coordCLM_apply e n x).symm
    rw [this]
    exact (coordCLM e n).continuous.measurable
  have hcoord : ∀ n, coefficients e (∫ x, x ∂γ) n = 0 := by
    intro n
    calc coefficients e (∫ x, x ∂γ) n = coordCLM e n (∫ x, x ∂γ) := (coordCLM_apply e n _).symm
      _ = ∫ x, coordCLM e n x ∂γ := ((coordCLM e n).integral_comp_comm hint).symm
      _ = ∫ x, coefficients e x n ∂γ := by simp_rw [coordCLM_apply]
      _ = ∫ z : ℤ → ℂ, z n ∂(γ.map (coefficients e)) :=
        (integral_map hmeas.aemeasurable (measurable_pi_apply n).aestronglyMeasurable).symm
      _ = 0 := by rw [hproduct]; exact integral_countableComplexGaussian_coord q n
  have hm : (∫ x, x ∂γ) = 0 := by
    have he0 : e (∫ x, x ∂γ) = 0 := by
      apply Subtype.ext
      funext n
      exact hcoord n
    exact he (he0.trans (map_zero e).symm)
  have h2 : (∫ x, ell x ∂γ) = ell (∫ x, x ∂γ) := IsGaussian.integral_dual ell
  rw [h2, hm, map_zero]

end NlsGge.Signed.Periodic.SonnetAStep1b



/-! sonnet-a IN-GAUSSIAN-JACOBIAN step 5a: the coordinate Cameron--Martin orthonormal (Ramer) basis.  Adapted from the
proved physical template `FourierCameronMartin.cmPhysicalChaosBasis`.  Parts prelude and step 1b are in scope. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Signed.Periodic.SonnetAStep5a
open NlsGge.Probability NlsGge.Signed.Periodic.GaussianJacobianProbe NlsGge.Signed.Periodic.SonnetAStep1b

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Real coordinate functionals in the orthonormal `1, I` convention. -/
def compFun (e : E →L[ℝ] H1) (p : ℤ × Fin 2) : E →L[ℝ] ℝ :=
  (innerSL ℝ (Complex.orthonormalBasisOneI p.2)).comp (coordCLM e p.1)

theorem compFun_apply (e : E →L[ℝ] H1) (p : ℤ × Fin 2) (x : E) :
    compFun e p x = inner ℝ (Complex.orthonormalBasisOneI p.2) (coefficients e x p.1) := by
  rw [compFun, ContinuousLinearMap.comp_apply, coordCLM_apply]
  rfl

theorem measurable_coefficients (e : E →L[ℝ] H1) : Measurable (coefficients e) := by
  refine Measurable.of_eval fun n => ?_
  have : (fun x => coefficients e x n) = fun x => coordCLM e n x :=
    funext fun x => (coordCLM_apply e n x).symm
  rw [this]
  exact (coordCLM e n).continuous.measurable

section Law
variable (e : E →L[ℝ] H1) (q : ℤ → ℝ) (hq : ∀ n, 0 < q n) (γ : Measure E) [IsGaussian γ]
  (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)

include hq hproduct

omit [IsGaussian γ] in
theorem map_coordinate (n : ℤ) :
    γ.map (fun x => coefficients e x n) = NlsGge.Measure.complexGaussian (q n) := by
  rw [← NlsGge.Measure.countableComplexGaussian_map_eval q n, ← hproduct,
    Measure.map_map (measurable_pi_apply n) (measurable_coefficients e)]
  rfl

theorem iIndepFun_coordinates : iIndepFun (fun n x => coefficients e x n) γ := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun n x => coefficients e x n)
    (fun n => (measurable_pi_apply n).comp (measurable_coefficients e))).mpr
  simp_rw [map_coordinate e q hq γ hproduct]
  exact hproduct

theorem integral_component_mul (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0) (p r : ℤ × Fin 2) :
    (∫ x, compFun e p x * compFun e r x ∂γ) = if p = r then 1 / (2 * q p.1) else 0 := by
  classical
  rcases p with ⟨n, j⟩
  rcases r with ⟨m, k⟩
  by_cases hnm : n = m
  · subst m
    let A : ℂ →L[ℝ] ℝ := innerSL ℝ (Complex.orthonormalBasisOneI j)
    let B : ℂ →L[ℝ] ℝ := innerSL ℝ (Complex.orthonormalBasisOneI k)
    have hi := complexGaussian_integral_dual_mul (q n) A B
    rw [← map_coordinate e q hq γ hproduct n,
      integral_map (show AEMeasurable (fun x => coefficients e x n) γ from
        ((measurable_pi_apply n).comp (measurable_coefficients e)).aemeasurable)
        (show AEStronglyMeasurable (fun z => A z * B z) _ from by fun_prop),
      NlsGge.Measure.componentVariance_coe _ (hq _)] at hi
    simp_rw [compFun_apply]
    change (∫ x, A (coefficients e x n) * B (coefficients e x n) ∂γ) = _
    rw [hi]
    fin_cases j <;> fin_cases k <;>
      simp [A, B, Complex.coe_orthonormalBasisOneI, innerSL_apply_apply, Complex.inner]
  · have hind := ((iIndepFun_coordinates e q hq γ hproduct).indepFun hnm).comp
      (φ := innerSL ℝ (Complex.orthonormalBasisOneI j))
      (ψ := innerSL ℝ (Complex.orthonormalBasisOneI k)) (by fun_prop) (by fun_prop)
    have hi := hind.integral_mul_eq_mul_integral
      ((innerSL ℝ (Complex.orthonormalBasisOneI j)).continuous.measurable.comp
        ((measurable_pi_apply n).comp (measurable_coefficients e))).aestronglyMeasurable
      ((innerSL ℝ (Complex.orthonormalBasisOneI k)).continuous.measurable.comp
        ((measurable_pi_apply m).comp (measurable_coefficients e))).aestronglyMeasurable
    have heq : (n, j) ≠ (m, k) := fun h => hnm (congrArg Prod.fst h)
    rw [ite_eq_right heq]
    change (∫ x, (compFun e (n, j)) x * (compFun e (m, k)) x ∂γ) = 0
    simp only [Function.comp_apply, Pi.mul_apply, innerSL_apply_apply] at hi
    have hm1 : (∫ x, inner ℝ (Complex.orthonormalBasisOneI j) (coefficients e x n) ∂γ) = 0 := by
      simpa only [compFun_apply] using hcenter (compFun e (n, j))
    rw [hm1, zero_mul] at hi
    simpa only [compFun_apply] using hi

end Law

section Chaos
variable (e : E →L[ℝ] H1) (q : ℤ → ℝ) (γ : Measure E) [IsGaussian γ]

/-- Standardized coordinate scores, elements of the intrinsic first chaos. -/
def chaosVector (p : ℤ × Fin 2) : CameronMartinSpace γ :=
  Real.sqrt (2 * q p.1) • gaussianDualInFirstChaos γ (compFun e p)

theorem chaosVector_inner (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0) (p : ℤ × Fin 2)
    (h : CameronMartinSpace γ) :
    inner ℝ (chaosVector e q γ p) h = Real.sqrt (2 * q p.1) * compFun e p (cameronMartinInclusion γ h) := by
  let v : CameronMartinSpace γ := gaussianDualInFirstChaos γ (compFun e p)
  change inner ℝ (Real.sqrt (2 * q p.1) • v) h = _
  calc _ = Real.sqrt (2 * q p.1) * inner ℝ v h := real_inner_smul_left v h _
    _ = _ := congrArg (Real.sqrt (2 * q p.1) * ·)
      (cameronMartinInclusion_dual γ hcenter h (compFun e p)).symm

theorem chaosVector_orthonormal (hq : ∀ n, 0 < q n)
    (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0) : Orthonormal ℝ (chaosVector e q γ) := by
  classical
  rw [orthonormal_iff_ite]
  intro p r
  let u : CameronMartinSpace γ := gaussianDualInFirstChaos γ (compFun e p)
  let v : CameronMartinSpace γ := gaussianDualInFirstChaos γ (compFun e r)
  let a := Real.sqrt (2 * q p.1)
  let b := Real.sqrt (2 * q r.1)
  change inner ℝ (a • u) (b • v) = _
  have hs : inner ℝ (a • u) (b • v) = a * (b * inner ℝ u v) :=
    (real_inner_smul_left u (b • v) a).trans (congrArg (a * ·) (real_inner_smul_right u v b))
  apply hs.trans
  have hi : inner ℝ u v = ∫ x, compFun e p x * compFun e r x ∂γ := by
    change inner ℝ (gaussianDualToL2 γ (compFun e p)) (gaussianDualToL2 γ (compFun e r)) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [gaussianDualToL2_ae γ (compFun e p), gaussianDualToL2_ae γ (compFun e r)] with x hp hr
    simp only [Real.inner_apply, hp, hr, hcenter, sub_zero]
  have huv : inner ℝ u v = if p = r then 1 / (2 * q p.1) else 0 :=
    hi.trans (integral_component_mul e q hq γ hproduct hcenter p r)
  rw [huv]
  dsimp only [a, b]
  by_cases hpr : p = r
  · subst r
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hpos : 0 < 2 * q p.1 := mul_pos (by norm_num) (hq _)
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt hpos.le]
    exact mul_one_div_cancel hpos.ne'
  · simp only [ite_eq_right hpr, mul_zero]

theorem chaosVector_orthogonal_eq_bot (he : Function.Injective e) (hq : ∀ n, 0 < q n)
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0) :
    (Submodule.span ℝ (Set.range (chaosVector e q γ)))ᗮ = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro h hh
  rw [Submodule.mem_bot]
  change ∀ v ∈ Submodule.span ℝ (Set.range (chaosVector e q γ)), inner ℝ v h = 0 at hh
  have hcomp (n : ℤ) (j : Fin 2) : compFun e (n, j) (cameronMartinInclusion γ h) = 0 := by
    have hz := hh (chaosVector e q γ (n, j)) (Submodule.subset_span ⟨(n, j), rfl⟩)
    rw [chaosVector_inner e q γ hcenter] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Real.sqrt_pos.mpr (mul_pos (by norm_num) (hq _))).ne'
  have hzero : cameronMartinInclusion γ h = 0 := by
    apply he
    rw [map_zero e]
    apply Subtype.ext
    funext n
    have heq : Complex.orthonormalBasisOneI.repr (coefficients e (cameronMartinInclusion γ h) n) = 0 := by
      ext j
      rw [OrthonormalBasis.repr_apply_apply]
      simpa only [compFun_apply, PiLp.zero_apply] using hcomp n j
    have hz := Complex.orthonormalBasisOneI.repr.injective (heq.trans (map_zero _).symm)
    exact hz
  apply cameronMartinInclusion_injective γ hcenter
  exact hzero.trans (cameronMartinInclusion γ).map_zero.symm

end Chaos

/-- The zigzag bijection `ℤ ≃ ℕ` numbering the modes `0, -1, 1, -2, 2, …`. -/
def zz : ℤ ≃ ℕ where
  toFun m := if 0 ≤ m then 2 * m.toNat else 2 * (-m).toNat - 1
  invFun k := if k % 2 = 0 then ((k / 2 : ℕ) : ℤ) else -(((k + 1) / 2 : ℕ) : ℤ)
  left_inv m := by
    by_cases h : 0 ≤ m <;> simp only [h, ite_true, ite_false] <;> split_ifs <;> omega
  right_inv k := by
    by_cases h : k % 2 = 0 <;> simp only [h, ite_true, ite_false] <;> split_ifs <;> omega

theorem zz_lt_iff (N : ℕ) (m : ℤ) : zz m < 2 * N + 1 ↔ -(N : ℤ) ≤ m ∧ m ≤ N := by
  simp only [zz, Equiv.coe_fn_mk]
  split_ifs <;> omega

/-- Numbering of (mode, real/imaginary component) pairs: component index `j = 2 * zz m + c`. -/
def sigma : ℤ × Fin 2 ≃ ℕ where
  toFun p := 2 * zz p.1 + p.2.val
  invFun j := (zz.symm (j / 2), ⟨j % 2, Nat.mod_lt _ (by norm_num)⟩)
  left_inv p := by
    obtain ⟨m, c⟩ := p
    have hc := c.isLt
    refine Prod.ext ?_ (Fin.ext ?_)
    · simp only
      have : (2 * zz m + c.val) / 2 = zz m := by omega
      rw [this]; exact zz.symm_apply_apply m
    · simp only; omega
  right_inv j := by
    simp only
    rw [zz.apply_symm_apply]; omega

theorem sigma_symm_lt_iff (N : ℕ) (j : ℕ) :
    (sigma.symm j).1 ∈ NlsGge.Pilot.symmetricModes N ↔ j < 2 * (2 * N + 1) := by
  show _ ∈ Finset.Icc (-(N : ℤ)) N ↔ _
  rw [Finset.mem_Icc]
  show -(N : ℤ) ≤ zz.symm (j / 2) ∧ zz.symm (j / 2) ≤ N ↔ _
  rw [← zz_lt_iff, zz.apply_symm_apply]
  omega

theorem gaussianDualInFirstChaos_smul (γ : Measure E) [IsGaussian γ] (c : ℝ) (L : E →L[ℝ] ℝ) :
    gaussianDualInFirstChaos γ (c • L) = c • gaussianDualInFirstChaos γ L := by
  apply Subtype.ext
  exact (gaussianDualToL2Linear γ).map_smul c L

/-- The reindexed standardized coordinate vectors. -/
def ramerVec (e : E →L[ℝ] H1) (q : ℤ → ℝ) (γ : Measure E) [IsGaussian γ] (j : ↥(Set.univ : Set ℕ)) :
    CameronMartinSpace γ :=
  chaosVector e q γ (sigma.symm j.1)

theorem ramerVec_orthonormal (e : E →L[ℝ] H1) (q : ℤ → ℝ) (hq : ∀ n, 0 < q n) (γ : Measure E) [IsGaussian γ]
    (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0) : Orthonormal ℝ (ramerVec e q γ) := by
  have h := chaosVector_orthonormal e q γ hq hproduct hcenter
  exact h.comp (fun j : ↥(Set.univ : Set ℕ) => sigma.symm j.1)
    (fun a b hab => Subtype.ext (sigma.symm.injective hab))

theorem ramerVec_orthogonal_eq_bot (e : E →L[ℝ] H1) (he : Function.Injective e) (q : ℤ → ℝ)
    (hq : ∀ n, 0 < q n) (γ : Measure E) [IsGaussian γ]
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0) :
    (Submodule.span ℝ (Set.range (ramerVec e q γ)))ᗮ = ⊥ := by
  have hr : Set.range (ramerVec e q γ) = Set.range (chaosVector e q γ) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨⟨sigma p, Set.mem_univ _⟩, by simp [ramerVec]⟩
  rw [hr]
  exact chaosVector_orthogonal_eq_bot e q γ he hq hcenter

/-- The coordinate Ramer basis (indexed by all of `ℕ`). -/
def coordinateRamerBasis (e : E →L[ℝ] H1) (he : Function.Injective e) (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
    (γ : Measure E) [IsGaussian γ]
    (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0) : RamerJacobiProbe.RamerProjectionBasis γ where
  indices := Set.univ
  basis := HilbertBasis.mkOfOrthogonalEqBot (ramerVec_orthonormal e q hq γ hproduct hcenter)
    (ramerVec_orthogonal_eq_bot e he q hq γ hcenter)
  dual := fun j => Real.sqrt (2 * q (sigma.symm j.1).1) • compFun e (sigma.symm j.1)
  dual_eq := fun j => by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot, gaussianDualInFirstChaos_smul]
    rfl

section Main
variable (e : E →L[ℝ] H1) (he : Function.Injective e) (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
  (γ : Measure E) [IsGaussian γ]
  (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
  (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)

include he hq hproduct hcenter

theorem coordinateRamerBasis_indices :
    (coordinateRamerBasis e he q hq γ hproduct hcenter).indices = Set.univ := rfl

theorem coordinateRamerBasis_dual (j : ↥(Set.univ : Set ℕ)) :
    (coordinateRamerBasis e he q hq γ hproduct hcenter).dual j =
      Real.sqrt (2 * q (sigma.symm j.1).1) • compFun e (sigma.symm j.1) := rfl

theorem coordinateRamerBasis_basis (j : ↥(Set.univ : Set ℕ)) :
    (coordinateRamerBasis e he q hq γ hproduct hcenter).basis j =
      gaussianDualInFirstChaos γ ((coordinateRamerBasis e he q hq γ hproduct hcenter).dual j) :=
  ((coordinateRamerBasis e he q hq γ hproduct hcenter).dual_eq j).symm

/-- The `2(2N+1)`-section of the basis is exactly the set of components of the modes `|m| ≤ N`. -/
theorem coordinateRamerBasis_section (N : ℕ) (j : ↥(Set.univ : Set ℕ)) :
    j ∈ (coordinateRamerBasis e he q hq γ hproduct hcenter).section γ (2 * (2 * N + 1)) ↔
      (sigma.symm j.1).1 ∈ NlsGge.Pilot.symmetricModes N := by
  rw [sigma_symm_lt_iff]
  unfold RamerJacobiProbe.RamerProjectionBasis.section
  exact Finset.mem_preimage.trans Finset.mem_range

/-- Step 5a summary. -/
theorem exists_coordinate_ramer_basis :
    ∃ b : RamerJacobiProbe.RamerProjectionBasis γ, b.indices = Set.univ ∧
      (∀ j : b.indices, b.dual j =
        Real.sqrt (2 * q (sigma.symm j.1).1) • compFun e (sigma.symm j.1)) ∧
      (∀ j : b.indices, b.basis j = gaussianDualInFirstChaos γ (b.dual j)) ∧
      ∀ (N : ℕ) (j : b.indices), j ∈ b.section γ (2 * (2 * N + 1)) ↔
        (sigma.symm j.1).1 ∈ NlsGge.Pilot.symmetricModes N :=
  ⟨coordinateRamerBasis e he q hq γ hproduct hcenter, rfl, fun j => rfl,
    fun j => coordinateRamerBasis_basis e he q hq γ hproduct hcenter j,
    fun N j => coordinateRamerBasis_section e he q hq γ hproduct hcenter N j⟩

end Main

end NlsGge.Signed.Periodic.SonnetAStep5a



/-! sonnet-a IN-GAUSSIAN-JACOBIAN step 5b-i: the exponent identity ("completing the square") for the coordinate
Ramer basis.  Scope: prelude, step 1b and step 5a are in scope. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Signed.Periodic.SonnetAStep5b
open NlsGge.Probability NlsGge.Signed.Periodic.GaussianJacobianProbe NlsGge.Signed.Periodic.SonnetAStep1b
  NlsGge.Signed.Periodic.SonnetAStep5a NlsGge.Probability.RamerJacobiProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem coefficients_add (e : E →L[ℝ] H1) (u v : E) (n : ℤ) :
    coefficients e (u + v) n = coefficients e u n + coefficients e v n := by
  simp only [coefficients, map_add, Submodule.coe_add]
  rfl

theorem compFun_zero (e : E →L[ℝ] H1) (m : ℤ) (y : E) : compFun e (m, 0) y = (coefficients e y m).re := by
  rw [compFun_apply]
  simp [Complex.coe_orthonormalBasisOneI, Complex.inner]

theorem compFun_one (e : E →L[ℝ] H1) (m : ℤ) (y : E) : compFun e (m, 1) y = (coefficients e y m).im := by
  rw [compFun_apply]
  simp [Complex.coe_orthonormalBasisOneI, Complex.inner]

theorem sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

section Basis
variable (e : E →L[ℝ] H1) (he : Function.Injective e) (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
  (γ : Measure E) [IsGaussian γ]
  (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
  (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)

include he hq hproduct hcenter

theorem basis_eq (j : ↥(Set.univ : Set ℕ)) :
    (coordinateRamerBasis e he q hq γ hproduct hcenter).basis j = chaosVector e q γ (sigma.symm j.1) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (ramerVec_orthonormal e q hq γ hproduct hcenter)
    (ramerVec_orthogonal_eq_bot e he q hq γ hcenter)) j

theorem inner_basis_right (j : ↥(Set.univ : Set ℕ)) (k : CameronMartinSpace γ) :
    inner ℝ k ((coordinateRamerBasis e he q hq γ hproduct hcenter).basis j) =
      Real.sqrt (2 * q (sigma.symm j.1).1) * compFun e (sigma.symm j.1) (cameronMartinInclusion γ k) := by
  rw [basis_eq e he q hq γ hproduct hcenter, real_inner_comm]
  exact chaosVector_inner e q γ hcenter _ k

theorem dual_apply (j : ↥(Set.univ : Set ℕ)) (x : E) :
    (coordinateRamerBasis e he q hq γ hproduct hcenter).dual j x =
      Real.sqrt (2 * q (sigma.symm j.1).1) * compFun e (sigma.symm j.1) x := rfl

/-- Reindexing of the `2(2N+1)`-section sum by (mode, component) pairs. -/
theorem sum_section (N : ℕ) (g : ℤ × Fin 2 → ℝ) :
    (∑ j : ↥((coordinateRamerBasis e he q hq γ hproduct hcenter).section γ (2 * (2 * N + 1))),
        g (sigma.symm j.1.1)) =
      ∑ m ∈ NlsGge.Pilot.symmetricModes N, ∑ c : Fin 2, g (m, c) := by
  rw [Finset.sum_coe_sort ((coordinateRamerBasis e he q hq γ hproduct hcenter).section γ (2 * (2 * N + 1)))
    (fun j => g (sigma.symm j.1)), ← Finset.sum_product' (f := fun m c => g (m, c))]
  refine Finset.sum_nbij' (fun j => sigma.symm j.1)
    (fun p => (⟨sigma p, Set.mem_univ _⟩ : ↥(Set.univ : Set ℕ))) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_product.mpr
      ⟨(coordinateRamerBasis_section e he q hq γ hproduct hcenter N j).mp hj, Finset.mem_univ _⟩
  · intro p hp
    refine (coordinateRamerBasis_section e he q hq γ hproduct hcenter N _).mpr ?_
    simpa using (Finset.mem_product.mp hp).1
  · intro j _; exact Subtype.ext (sigma.apply_symm_apply j.1)
  · intro p _; exact sigma.symm_apply_apply p
  · intro j _; rfl

end Basis

section Exponent
variable (e : E →L[ℝ] H1) (he : Function.Injective e) (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
  (γ : Measure E) [IsGaussian γ]
  (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
  (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)
  (P : ℕ → E →L[ℝ] E)
  (hPcoord : ∀ N x n, coefficients e (P N x) n =
      if n ∈ NlsGge.Pilot.symmetricModes N then coefficients e x n else 0)

local notation "𝔟" => coordinateRamerBasis e he q hq γ hproduct hcenter

include he hq hproduct hcenter hPcoord

/-- Step 5b-i: completing the square. -/
theorem exponent_identity (N : ℕ) (x : E) (k : CameronMartinSpace γ) :
    (∑ m ∈ NlsGge.Pilot.symmetricModes N,
        q m * ‖coefficients e (P N (P N x + cameronMartinInclusion γ k)) m‖ ^ 2) -
      ∑ m ∈ NlsGge.Pilot.symmetricModes N, q m * ‖coefficients e (P N x) m‖ ^ 2 =
    (∑ j : ↥((𝔟).section γ (2 * (2 * N + 1))),
        inner ℝ k ((𝔟).basis j.1) *
          (𝔟).dual j.1 x) +
      ‖analysis (fun j : ↥((𝔟).section γ
          (2 * (2 * N + 1))) => (𝔟).basis j.1) k‖ ^ 2 / 2 := by
  have hnorm : ‖analysis (fun j : ↥((𝔟).section γ (2 * (2 * N + 1))) => (𝔟).basis j.1) k‖ ^ 2 =
      ∑ j : ↥((𝔟).section γ (2 * (2 * N + 1))), (inner ℝ k ((𝔟).basis j.1)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [analysis_apply, real_inner_comm]
  have hg : ∀ j : ↥((𝔟).section γ (2 * (2 * N + 1))),
      inner ℝ k ((𝔟).basis j.1) * (𝔟).dual j.1 x + (inner ℝ k ((𝔟).basis j.1)) ^ 2 / 2 =
      (fun r : ℤ × Fin 2 => 2 * q r.1 * compFun e r (cameronMartinInclusion γ k) * compFun e r x +
        q r.1 * (compFun e r (cameronMartinInclusion γ k)) ^ 2) (sigma.symm j.1.1) := by
    intro j
    have hpos : 0 ≤ 2 * q (sigma.symm j.1.1).1 := (mul_pos (by norm_num) (hq _)).le
    have hsq := Real.mul_self_sqrt hpos
    have h1 : inner ℝ k ((𝔟).basis j.1) = Real.sqrt (2 * q (sigma.symm j.1.1).1) *
        compFun e (sigma.symm j.1.1) (cameronMartinInclusion γ k) :=
      inner_basis_right e he q hq γ hproduct hcenter j.1 k
    have h2 : (𝔟).dual j.1 x = Real.sqrt (2 * q (sigma.symm j.1.1).1) * compFun e (sigma.symm j.1.1) x :=
      dual_apply e he q hq γ hproduct hcenter j.1 x
    rw [h1, h2]
    simp only
    generalize compFun e (sigma.symm j.1.1) (cameronMartinInclusion γ k) = A
    generalize compFun e (sigma.symm j.1.1) x = B
    generalize Real.sqrt (2 * q (sigma.symm j.1.1).1) = s at hsq ⊢
    linear_combination (A * B + A ^ 2 / 2) * hsq
  rw [hnorm, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hg j,
    sum_section e he q hq γ hproduct hcenter N
      (fun r => 2 * q r.1 * compFun e r (cameronMartinInclusion γ k) * compFun e r x +
        q r.1 * (compFun e r (cameronMartinInclusion γ k)) ^ 2), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : coefficients e (P N (P N x + cameronMartinInclusion γ k)) m =
      coefficients e x m + coefficients e (cameronMartinInclusion γ k) m := by
    rw [hPcoord, if_pos hm, coefficients_add, hPcoord, if_pos hm]
  have h2 : coefficients e (P N x) m = coefficients e x m := by rw [hPcoord, if_pos hm]
  rw [h1, h2, Fin.sum_univ_two, compFun_zero, compFun_one, compFun_zero, compFun_one,
    ← mul_sub, sq_norm_eq, sq_norm_eq, Complex.add_re, Complex.add_im]
  ring

end Exponent

end NlsGge.Signed.Periodic.SonnetAStep5b



/-! sonnet-a IN-GAUSSIAN-JACOBIAN step 5b-ii: the determinant identity.  Scope: prelude, step 1b, step 5a, 5b-i. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Signed.Periodic.SonnetAStep5b
open NlsGge.Probability NlsGge.Signed.Periodic.GaussianJacobianProbe NlsGge.Signed.Periodic.SonnetAStep1b
  NlsGge.Signed.Periodic.SonnetAStep5a NlsGge.Probability.RamerJacobiProjection
  NlsGge.Probability.RamerJacobiBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

section Det
variable (e : E →L[ℝ] H1) (he : Function.Injective e) (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
  (γ : Measure E) [IsGaussian γ]
  (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
  (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)
  (P : ℕ → E →L[ℝ] E)
  (hPcoord : ∀ N x n, coefficients e (P N x) n =
      if n ∈ NlsGge.Pilot.symmetricModes N then coefficients e x n else 0)

local notation "𝔟" => coordinateRamerBasis e he q hq γ hproduct hcenter

include he hq hproduct hcenter

/-- The section basis vectors, as a family indexed by the section. -/
def secVec (N : ℕ) (j : ↥((𝔟).section γ (2 * (2 * N + 1)))) : CameronMartinSpace γ := (𝔟).basis j.1

theorem comp_incl (r : ℤ × Fin 2) (h : CameronMartinSpace γ) :
    compFun e r (cameronMartinInclusion γ h) =
      inner ℝ (chaosVector e q γ r) h / Real.sqrt (2 * q r.1) := by
  have hs : Real.sqrt (2 * q r.1) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (by norm_num) (hq _))).ne'
  rw [chaosVector_inner e q γ hcenter, mul_div_cancel_left₀ _ hs]

theorem inner_chaos_secVec (N : ℕ) (r : ℤ × Fin 2) (j : ↥((𝔟).section γ (2 * (2 * N + 1)))) :
    inner ℝ (chaosVector e q γ r) (secVec e he q hq γ hproduct hcenter N j) =
      if r = sigma.symm j.1.1 then 1 else 0 := by
  have hon := chaosVector_orthonormal e q γ hq hproduct hcenter
  have hb : secVec e he q hq γ hproduct hcenter N j = chaosVector e q γ (sigma.symm j.1.1) :=
    basis_eq e he q hq γ hproduct hcenter j.1
  rw [hb]
  exact (orthonormal_iff_ite.mp hon) r _

theorem eq_of_comp (u v : E) (h : ∀ r, compFun e r u = compFun e r v) : u = v := by
  apply he
  apply Subtype.ext
  funext n
  apply Complex.ext
  · change (coefficients e u n).re = (coefficients e v n).re
    rw [← compFun_zero, ← compFun_zero]; exact h (n, 0)
  · change (coefficients e u n).im = (coefficients e v n).im
    rw [← compFun_one, ← compFun_one]; exact h (n, 1)

omit he hq hproduct hcenter in
include hPcoord in
theorem comp_P (N : ℕ) (r : ℤ × Fin 2) (y : E) :
    compFun e r (P N y) = if r.1 ∈ NlsGge.Pilot.symmetricModes N then compFun e r y else 0 := by
  obtain ⟨n, c⟩ := r
  fin_cases c
  · simp only [Fin.zero_eta, compFun_zero, hPcoord]
    split_ifs <;> simp
  · simp only [Fin.mk_one, compFun_one, hPcoord]
    split_ifs <;> simp

include hPcoord in
/-- Key intertwining: the coordinate projection is the CM section projection transported by `i`. -/
theorem P_incl (N : ℕ) (h : CameronMartinSpace γ) :
    P N (cameronMartinInclusion γ h) = cameronMartinInclusion γ
      (finiteProjection (secVec e he q hq γ hproduct hcenter N) h) := by
  refine eq_of_comp e he q hq γ hproduct hcenter _ _ ?_
  intro r
  rw [comp_P e P hPcoord N r, comp_incl e he q hq γ hproduct hcenter, comp_incl e he q hq γ hproduct hcenter,
    finiteProjection_apply, inner_sum]
  simp only [real_inner_smul_right, inner_chaos_secVec e he q hq γ hproduct hcenter N r]
  by_cases hr : r.1 ∈ NlsGge.Pilot.symmetricModes N
  · rw [if_pos hr]
    have hmem : sigma r ∈ (𝔟).indices := Set.mem_univ _
    have hj : (⟨sigma r, hmem⟩ : ↥(𝔟).indices) ∈ (𝔟).section γ (2 * (2 * N + 1)) :=
      (coordinateRamerBasis_section e he q hq γ hproduct hcenter N _).mpr (by simpa using hr)
    have h0 : secVec e he q hq γ hproduct hcenter N ⟨⟨sigma r, hmem⟩, hj⟩ = chaosVector e q γ r := by
      exact (basis_eq e he q hq γ hproduct hcenter ⟨sigma r, hmem⟩).trans
        (congrArg (chaosVector e q γ) (sigma.symm_apply_apply r))
    rw [Finset.sum_eq_single_of_mem (⟨⟨sigma r, hmem⟩, hj⟩ : ↥((𝔟).section γ (2 * (2 * N + 1))))
      (Finset.mem_univ _)]
    · simp only [sigma.symm_apply_apply, if_true, mul_one]
      rw [h0, real_inner_comm]
    · intro j _ hne
      have : r ≠ sigma.symm j.1.1 := by
        intro hrj; apply hne; apply Subtype.ext; apply Subtype.ext
        exact ((congrArg sigma hrj).trans (sigma.apply_symm_apply _)).symm
      simp [this]
  · rw [if_neg hr]
    have hz : ∀ j : ↥((𝔟).section γ (2 * (2 * N + 1))),
        inner ℝ (secVec e he q hq γ hproduct hcenter N j) h * (if r = sigma.symm j.1.1 then 1 else 0) = 0 := by
      intro j
      have hmem := (coordinateRamerBasis_section e he q hq γ hproduct hcenter N j.1).mp j.2
      have : r ≠ sigma.symm j.1.1 := fun hrj => hr (hrj ▸ hmem)
      simp [this]
    simp only [hz, Finset.sum_const_zero, zero_div]

omit he hq hproduct hcenter in
theorem analysis_synthesis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
    (v : ι → H) (hv : Orthonormal ℝ v) (u : EuclideanSpace ℝ ι) : analysis v (synthesis v u) = u := by
  classical
  ext i
  rw [analysis_apply, RamerJacobiProjection.synthesis_apply, inner_sum]
  simp only [real_inner_smul_right, orthonormal_iff_ite.mp hv]
  simp

omit he hq hproduct hcenter in
theorem finiteProjection_synthesis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
    [Fintype ι] (v : ι → H) (hv : Orthonormal ℝ v) (u : EuclideanSpace ℝ ι) :
    finiteProjection v (synthesis v u) = synthesis v u := by
  unfold finiteProjection
  simp only [ContinuousLinearMap.comp_apply, analysis_synthesis v hv]

/-- The section basis is orthonormal. -/
theorem secVec_orthonormal (N : ℕ) : Orthonormal ℝ (secVec e he q hq γ hproduct hcenter N) :=
  (𝔟).basis.orthonormal.comp _ Subtype.val_injective

include hPcoord in
theorem P_incl_synthesis (N : ℕ) (u : EuclideanSpace ℝ ↥((𝔟).section γ (2 * (2 * N + 1)))) :
    P N (cameronMartinInclusion γ (synthesis (secVec e he q hq γ hproduct hcenter N) u)) =
      cameronMartinInclusion γ (synthesis (secVec e he q hq γ hproduct hcenter N) u) := by
  rw [P_incl e he q hq γ hproduct hcenter P hPcoord, finiteProjection_synthesis _
    (secVec_orthonormal e he q hq γ hproduct hcenter N)]

include hPcoord in
theorem exists_synthesis_preimage (N : ℕ) (v : E) (hv : ∃ w, P N w = v) :
    ∃ u : EuclideanSpace ℝ ↥((𝔟).section γ (2 * (2 * N + 1))),
      cameronMartinInclusion γ (synthesis (secVec e he q hq γ hproduct hcenter N) u) = v := by
  obtain ⟨w, rfl⟩ := hv
  have hs : ∀ r : ℤ × Fin 2, Real.sqrt (2 * q r.1) ≠ 0 :=
    fun r => (Real.sqrt_pos.mpr (mul_pos (by norm_num) (hq _))).ne'
  refine ⟨WithLp.toLp 2 (fun j : ↥((𝔟).section γ (2 * (2 * N + 1))) =>
    Real.sqrt (2 * q (sigma.symm j.1.1).1) * compFun e (sigma.symm j.1.1) (P N w)), ?_⟩
  refine eq_of_comp e he q hq γ hproduct hcenter _ _ fun r => ?_
  rw [comp_incl e he q hq γ hproduct hcenter, RamerJacobiProjection.synthesis_apply, inner_sum]
  simp only [real_inner_smul_right, inner_chaos_secVec e he q hq γ hproduct hcenter N r]
  by_cases hr : r.1 ∈ NlsGge.Pilot.symmetricModes N
  · have hmem : sigma r ∈ (𝔟).indices := Set.mem_univ _
    have hj : (⟨sigma r, hmem⟩ : ↥(𝔟).indices) ∈ (𝔟).section γ (2 * (2 * N + 1)) :=
      (coordinateRamerBasis_section e he q hq γ hproduct hcenter N _).mpr (by simpa using hr)
    rw [Finset.sum_eq_single_of_mem (⟨⟨sigma r, hmem⟩, hj⟩ : ↥((𝔟).section γ (2 * (2 * N + 1))))
      (Finset.mem_univ _)]
    · simp only [sigma.symm_apply_apply, ite_true, mul_one]
      change Real.sqrt (2 * q r.1) * compFun e r (P N w) / Real.sqrt (2 * q r.1) = _
      exact mul_div_cancel_left₀ _ (hs r)
    · intro j _ hne
      have : r ≠ sigma.symm j.1.1 := by
        intro hrj; apply hne; apply Subtype.ext; apply Subtype.ext
        exact ((congrArg sigma hrj).trans (sigma.apply_symm_apply _)).symm
      simp [this]
  · have hz : ∀ j : ↥((𝔟).section γ (2 * (2 * N + 1))),
        (WithLp.toLp 2 (fun j : ↥((𝔟).section γ (2 * (2 * N + 1))) =>
          Real.sqrt (2 * q (sigma.symm j.1.1).1) * compFun e (sigma.symm j.1.1) (P N w))).ofLp j *
          (if r = sigma.symm j.1.1 then 1 else 0) = 0 := by
      intro j
      have hmem := (coordinateRamerBasis_section e he q hq γ hproduct hcenter N j.1).mp j.2
      have : r ≠ sigma.symm j.1.1 := fun hrj => hr (hrj ▸ hmem)
      simp [this]
    simp only [hz, Finset.sum_const_zero, zero_div]
    rw [comp_P e P hPcoord N r, if_neg hr]

section Det2
variable (T : E → E) (K : E → CameronMartinSpace γ)
  (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
  (hKd : ∀ y, DifferentiableAt ℝ K y)
  (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
  (hDt : ∀ y, HilbertSchmidt.toCLM (D y) = (fderiv ℝ K y).comp (cameronMartinInclusion γ))

include hPcoord in
/-- Coordinates `ℝ^section ≅ range (P N)`, `u ↦ i (Σ u_j e_j)`. -/
def Rlin (N : ℕ) : EuclideanSpace ℝ ↥((𝔟).section γ (2 * (2 * N + 1))) →ₗ[ℝ]
    ↥(LinearMap.range (P N).toLinearMap) where
  toFun u := ⟨cameronMartinInclusion γ (synthesis (secVec e he q hq γ hproduct hcenter N) u),
    ⟨_, P_incl_synthesis e he q hq γ hproduct hcenter P hPcoord N u⟩⟩
  map_add' u v := Subtype.ext (by simp only [map_add, Submodule.coe_add])
  map_smul' c u := Subtype.ext (by simp only [map_smul, RingHom.id_apply, Submodule.coe_smul])

include hPcoord in
theorem Rlin_bijective (N : ℕ) : Function.Bijective (Rlin e he q hq γ hproduct hcenter P hPcoord N) := by
  constructor
  · intro u v huv
    have h1 := congrArg Subtype.val huv
    have h2 := cameronMartinInclusion_injective γ hcenter h1
    have h3 := congrArg (analysis (secVec e he q hq γ hproduct hcenter N)) h2
    rwa [analysis_synthesis _ (secVec_orthonormal e he q hq γ hproduct hcenter N),
      analysis_synthesis _ (secVec_orthonormal e he q hq γ hproduct hcenter N)] at h3
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := hv
    obtain ⟨u, hu⟩ := exists_synthesis_preimage e he q hq γ hproduct hcenter P hPcoord N v ⟨w, hw⟩
    exact ⟨u, Subtype.ext hu⟩

include hPcoord hT hKd hDt in
theorem compression_Rlin (N : ℕ) (x : E)
    (u : EuclideanSpace ℝ ↥((𝔟).section γ (2 * (2 * N + 1)))) :
    compressionAt T (P N) x (Rlin e he q hq γ hproduct hcenter P hPcoord N u) =
      Rlin e he q hq γ hproduct hcenter P hPcoord N
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ↥((𝔟).section γ (2 * (2 * N + 1)))) +
          RamerJacobiFiniteChange.compressedDerivative γ
          (secVec e he q hq γ hproduct hcenter N) (fun y => D (P N y)) x) u) := by
  have hTd : ∀ y, HasFDerivAt T (ContinuousLinearMap.id ℝ E +
      (cameronMartinInclusion γ).comp (fderiv ℝ K y)) y := fun y => by
    have : T = fun z => z + cameronMartinInclusion γ (K z) := funext hT
    rw [this]
    exact (hasFDerivAt_id y).add ((cameronMartinInclusion γ).hasFDerivAt.comp y (hKd y).hasFDerivAt)
  apply Subtype.ext
  change P N (fderiv ℝ T (P N x)
      (cameronMartinInclusion γ (synthesis (secVec e he q hq γ hproduct hcenter N) u))) =
    cameronMartinInclusion γ (synthesis (secVec e he q hq γ hproduct hcenter N)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ↥((𝔟).section γ (2 * (2 * N + 1)))) +
          RamerJacobiFiniteChange.compressedDerivative γ
          (secVec e he q hq γ hproduct hcenter N) (fun y => D (P N y)) x) u))
  have hD : ∀ s : CameronMartinSpace γ, (fderiv ℝ K (P N x)) (cameronMartinInclusion γ s) =
      HilbertSchmidt.toCLM (D (P N x)) s := fun s => by rw [hDt]; rfl
  rw [(hTd (P N x)).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  rw [hD, ← map_add, P_incl e he q hq γ hproduct hcenter P hPcoord]
  congr 1
  simp only [RamerJacobiFiniteChange.compressedDerivative, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_add]
  rw [finiteProjection_synthesis _ (secVec_orthonormal e he q hq γ hproduct hcenter N)]
  rfl

include hPcoord hT hKd hDt in
/-- Step 5b-ii: `det L_N = det (I + compressed D_H K)` on the CM section coordinates. -/
theorem det_compression (N : ℕ) (x : E) :
    LinearMap.det (compressionAt T (P N) x) =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ↥((𝔟).section γ (2 * (2 * N + 1)))) +
        RamerJacobiFiniteChange.compressedDerivative γ (secVec e he q hq γ hproduct hcenter N)
          (fun y => D (P N y)) x).det := by
  let Rb := LinearEquiv.ofBijective (Rlin e he q hq γ hproduct hcenter P hPcoord N)
    (Rlin_bijective e he q hq γ hproduct hcenter P hPcoord N)
  let F : EuclideanSpace ℝ ↥((𝔟).section γ (2 * (2 * N + 1))) →ₗ[ℝ]
      EuclideanSpace ℝ ↥((𝔟).section γ (2 * (2 * N + 1))) :=
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ↥((𝔟).section γ (2 * (2 * N + 1)))) +
        RamerJacobiFiniteChange.compressedDerivative γ (secVec e he q hq γ hproduct hcenter N)
          (fun y => D (P N y)) x : _ →L[ℝ] _) : _ →ₗ[ℝ] _)
  have hconj : compressionAt T (P N) x =
      (Rb : _ →ₗ[ℝ] _) ∘ₗ F ∘ₗ (Rb.symm : _ →ₗ[ℝ] _) := by
    apply LinearMap.ext
    intro v
    obtain ⟨u, rfl⟩ := Rb.surjective v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact compression_Rlin e he q hq γ hproduct hcenter P hPcoord T K hT hKd D hDt N x u
  rw [hconj, LinearMap.det_conj F Rb]

include hPcoord hT hKd hDt in
/-- Step 5b-iii: the finite density of the abstract statement is the finite Ramer section Jacobian of the
coordinate Ramer basis, with `K`, `D` evaluated at `P N x`. -/
theorem finiteDensity_eq_sectionJacobian (N : ℕ) (x : E) :
    finiteDensity q (coefficients e) T P N x =
      RamerJacobiFiniteChange.sectionJacobian γ (secVec e he q hq γ hproduct hcenter N)
        (fun j => (𝔟).dual j.1) (fun y => K (P N y)) (fun y => D (P N y)) x := by
  have hexp := exponent_identity e he q hq γ hproduct hcenter P hPcoord N x (K (P N x))
  have hT' : T (P N x) = P N x + cameronMartinInclusion γ (K (P N x)) := hT _
  unfold finiteDensity RamerJacobiFiniteChange.sectionJacobian
  rw [det_compression e he q hq γ hproduct hcenter P hPcoord T K hT hKd D hDt N x, hT']
  congr 2
  beta_reduce
  simp only [secVec] at *
  have hA : ‖(analysis (secVec e he q hq γ hproduct hcenter N)) (K (P N x))‖ =
      ‖(analysis fun j : ↥((𝔟).section γ (2 * (2 * N + 1))) => (𝔟).basis j.1) (K (P N x))‖ := rfl
  rw [hA]
  linarith

include hPcoord hT hKd hDt in
/-- Step 5b (spec form): `|det L_N| e^{-A_q(P_N T P_N x)+A_q(P_N x)} = |det₂(I+D_H K_N)| e^{-δK_N-‖K_N‖²/2}`,
with `δK_N` the Ramer projection divergence of the section of size `2(2N+1)`, `K_N = P_N K(P_N ·)`. -/
theorem finiteDensity_eq_projectionDivergence_form (N : ℕ) (x : E) :
    finiteDensity q (coefficients e) T P N x =
      |NlsGge.Ramer.finiteDet2 (RamerJacobiFiniteChange.compressedDerivative γ
          (secVec e he q hq γ hproduct hcenter N) (fun y => D (P N y)) x)| *
        Real.exp (-(RamerJacobiProbe.projectionDivergence γ (𝔟) (fun y => K (P N y))
            (fun y => D (P N y)) (2 * (2 * N + 1)) x) -
          ‖analysis (secVec e he q hq γ hproduct hcenter N) (K (P N x))‖ ^ 2 / 2) := by
  rw [finiteDensity_eq_sectionJacobian e he q hq γ hproduct hcenter P hPcoord T K hT hKd D hDt N x,
    RamerJacobiFiniteChange.sectionJacobian_eq_det2_form]
  congr 3
  unfold RamerJacobiProbe.projectionDivergence
  refine congrArg Neg.neg ?_
  exact Finset.sum_coe_sort ((𝔟).section γ (2 * (2 * N + 1)))
    (fun j => inner ℝ (K (P N x)) ((𝔟).basis j) * (𝔟).dual j x -
      inner ℝ (HilbertSchmidt.toCLM (D (P N x)) ((𝔟).basis j)) ((𝔟).basis j))

end Det2

end Det

end NlsGge.Signed.Periodic.SonnetAStep5b



/-! IN-GAUSSIAN-JACOBIAN step 5c-1 (hard-chain2, after ownership transfer from sonnet-a; sonnetA_* files frozen).
Generic pointwise parts along MOVING sections `n_N → ∞` and MOVING arguments (the `K(P_N x)`, `D(P_N x)` of
`finiteDensity_eq_projectionDivergence_form`):
(i)  `‖analysis(section n_N)(k_N)‖² → ‖k‖²` when `k_N → k` in CM space;
(ii) `det₂(postcompose (basisProjection n_N) A_N) → det₂ A` when `A_N → A` in HS norm; with
     `det2_finiteProjection` this is `finiteDet2(compressedDerivative … (D∘P_N) x) → det₂(D x)`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Signed.Periodic.HC2Step5
open NlsGge.Probability NlsGge.Analysis.RegularizedDeterminant RamerJacobiProjection RamerJacobiBasis
  RamerJacobiLimits

local instance cmCompleteHC2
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

theorem orthonormal_section (b : RamerJacobiProbe.RamerProjectionBasis γ) (n : ℕ) :
    Orthonormal ℝ (fun j : ↥(b.section γ n) => b.basis j) :=
  b.basis.orthonormal.comp _ Subtype.val_injective

theorem opNorm_basisProjection_le (b : RamerJacobiProbe.RamerProjectionBasis γ) (n : ℕ) :
    ‖basisProjection γ b n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, basisProjection]; exact norm_finiteProjection_le (orthonormal_section γ b n) x

/-- moving section, moving argument: `P_{n_N} k_N → k` -/
theorem tendsto_basisProjection_moving (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {k : ℕ → CameronMartinSpace γ} {k0 : CameronMartinSpace γ}
    (hk : Tendsto k atTop (𝓝 k0)) :
    Tendsto (fun N => basisProjection γ b (m N) (k N)) atTop (𝓝 k0) := by
  have h0 : Tendsto (fun N => basisProjection γ b (m N) k0) atTop (𝓝 k0) := by
    have hp : Tendsto (fun n => basisProjection γ b n k0) atTop (𝓝 k0) := by
      simpa only [basisProjection_apply] using b.tendsto_sum_repr γ k0
    exact hp.comp hm
  rw [tendsto_iff_norm_sub_tendsto_zero] at hk h0 ⊢
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) (by rw [show (0 : ℝ) = 0 + 0 by simp]; exact hk.add h0)
  have e : basisProjection γ b (m N) (k N) - k0 =
      basisProjection γ b (m N) (k N - k0) + (basisProjection γ b (m N) k0 - k0) := by
    rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [basisProjection]
  exact norm_finiteProjection_le (orthonormal_section γ b (m N)) _

/-- 5c-1 (i) -/
theorem tendsto_norm_analysis_sq_moving (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {k : ℕ → CameronMartinSpace γ} {k0 : CameronMartinSpace γ}
    (hk : Tendsto k atTop (𝓝 k0)) :
    Tendsto (fun N => ‖analysis (fun j : ↥(b.section γ (m N)) => b.basis j) (k N)‖ ^ 2) atTop (𝓝 (‖k0‖ ^ 2)) := by
  have he : ∀ n h, ‖analysis (fun j : ↥(b.section γ n) => b.basis j) h‖ ^ 2 =
      ‖basisProjection γ b n h‖ ^ 2 := by
    intro n h
    rw [basisProjection, norm_finiteProjection_sq (orthonormal_section γ b n),
      EuclideanSpace.real_norm_sq_eq]
    simp only [analysis_apply]
  simp_rw [he]
  exact ((tendsto_basisProjection_moving γ b hm hk).norm).pow 2

/-- 5c-1 (ii), HS part: `postcompose P_{n_N} A_N → A` -/
theorem tendsto_postcompose_moving (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {A : ℕ → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    {A0 : HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)} (hA : Tendsto A atTop (𝓝 A0)) :
    Tendsto (fun N => HilbertSchmidt.postcompose (basisProjection γ b (m N)) (A N)) atTop (𝓝 A0) := by
  have h0 := (tendsto_basisProjection_hs γ b A0).comp hm
  rw [tendsto_iff_norm_sub_tendsto_zero] at hA h0 ⊢
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) (by rw [show (0 : ℝ) = 0 + 0 by simp]; exact hA.add h0)
  have e : HilbertSchmidt.postcompose (basisProjection γ b (m N)) (A N) - A0 =
      HilbertSchmidt.postcomposeContinuous (basisProjection γ b (m N)) (A N - A0) +
        (HilbertSchmidt.postcompose (basisProjection γ b (m N)) A0 - A0) := by
    rw [map_sub]
    show _ = HilbertSchmidt.postcompose _ (A N) - HilbertSchmidt.postcompose _ A0 + _
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (HilbertSchmidt.norm_postcompose_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (opNorm_basisProjection_le γ b (m N)))

/-- 5c-1 (ii): `det₂(postcompose P_{n_N} A_N) → det₂ A` -/
theorem tendsto_det2_moving (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {A : ℕ → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    {A0 : HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)} (hA : Tendsto A atTop (𝓝 A0)) :
    Tendsto (fun N => det2 (HilbertSchmidt.postcompose (basisProjection γ b (m N)) (A N))) atTop
      (𝓝 (det2 A0)) :=
  (continuous_det2.tendsto A0).comp (tendsto_postcompose_moving γ b hm hA)

/-- 5c-1 (ii) in the finite-determinant form of `finiteDensity_eq_projectionDivergence_form` -/
theorem tendsto_finiteDet2_moving (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {A : ℕ → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    {A0 : HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)} (hA : Tendsto A atTop (𝓝 A0)) :
    Tendsto (fun N => NlsGge.Ramer.finiteDet2
      ((analysis (fun j : ↥(b.section γ (m N)) => b.basis j)).comp
        ((HilbertSchmidt.toCLM (A N)).comp (synthesis (fun j : ↥(b.section γ (m N)) => b.basis j)))))
      atTop (𝓝 (det2 A0)) := by
  refine (tendsto_det2_moving γ b hm hA).congr fun N => ?_
  rw [basisProjection, det2_finiteProjection]

end NlsGge.Signed.Periodic.HC2Step5



/-! sonnet-a IN-GAUSSIAN-JACOBIAN step 5d-2 (generic, no Gaussian content): convergence in measure is preserved by a
continuous two-variable function when the first argument converges in measure and the second a.e. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology

namespace NlsGge.Signed.Periodic.SonnetAStep5d

theorem tendstoInMeasure_comp_continuous {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (δ : ℕ → Ω → ℝ) (δ' : Ω → ℝ) (b : ℕ → Ω → ℝ) (b' : Ω → ℝ) (F : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F))
    (hδm : ∀ n, AEStronglyMeasurable (δ n) μ) (hbm : ∀ n, AEStronglyMeasurable (b n) μ)
    (hδ : TendstoInMeasure μ δ atTop δ')
    (hb : ∀ᵐ x ∂μ, Tendsto (fun n => b n x) atTop (𝓝 (b' x))) :
    TendstoInMeasure μ (fun n x => F (δ n x) (b n x)) atTop (fun x => F (δ' x) (b' x)) := by
  have hm : ∀ n, AEStronglyMeasurable (fun x => F (δ n x) (b n x)) μ :=
    fun n => hF.comp_aestronglyMeasurable ((hδm n).prodMk (hbm n))
  refine (exists_seq_tendstoInMeasure_atTop_iff hm).mpr ?_
  intro ns hns
  obtain ⟨ns', hns', hae⟩ := (hδ.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  filter_upwards [hae, hb] with x h1 h2
  have h2' := h2.comp (hns.tendsto_atTop.comp hns'.tendsto_atTop)
  exact (hF.tendsto (δ' x, b' x)).comp (h1.prodMk_nhds h2')

end NlsGge.Signed.Periodic.SonnetAStep5d


/-! IN-GAUSSIAN-JACOBIAN step 5c-2 / 5d-1 (hard-chain3; sonnetA_* and hc2_* frozen).
Generic part: for a Ramer basis `b`, moving sections `m N → ∞` and continuous linear maps `P N` with
`P N ∘ i = i ∘ basisProjection (m N)`, `‖P N‖ ≤ 1`, `P N → id` strongly, the projection divergences of
`K ∘ P N`, `D ∘ P N` (field and derivative evaluated at `P N x`, as in `finiteDensity`) converge in
measure to ANY local Gaussian divergence `d` of `K`, `D`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace NlsGge.Signed.Periodic.HC3Step5
open NlsGge.Probability NlsGge.Analysis.RegularizedDeterminant RamerJacobiProjection RamerJacobiBasis
  RamerJacobiLocalization

local instance cmCompleteHC3
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ] :
    CompleteSpace (CameronMartinSpace γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (gaussianDualToL2 γ))).topologicalClosure
  infer_instance

section HS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem precompose_sub (S T : HilbertSchmidt H H) (A : H →L[ℝ] H) :
    HilbertSchmidt.precompose (S - T) A =
      HilbertSchmidt.precompose S A - HilbertSchmidt.precompose T A := by
  apply HilbertSchmidt.ext
  intro x
  simp only [HilbertSchmidt.toCLM_precompose, HilbertSchmidt.toCLM_sub,
    ContinuousLinearMap.comp_apply, sub_apply]

theorem continuous_precompose_left {X : Type*} [TopologicalSpace X] {B : X → HilbertSchmidt H H}
    (hB : Continuous B) (A : H →L[ℝ] H) :
    Continuous (fun x => HilbertSchmidt.precompose (B x) A) := by
  have hL : LipschitzWith ‖A‖₊ (fun T : HilbertSchmidt H H => HilbertSchmidt.precompose T A) := by
    refine LipschitzWith.of_dist_le_mul fun S T => ?_
    have h := HilbertSchmidt.norm_precompose_le (S - T) A
    rw [coe_nnnorm, dist_eq_norm, dist_eq_norm, ← precompose_sub, mul_comm]
    exact h
  exact hL.continuous.comp hB

end HS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ]

/-- Copy of `RamerJacobiLocalization.exists_bounded_local_extension`, exposing the uniform bounds that its
proof establishes (`hGb`, `hBb`). -/
theorem exists_bounded_local_extension_bound
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt (fun h : CameronMartinSpace γ =>
      K (x + cameronMartinInclusion γ h)) (HilbertSchmidt.toCLM (D x)) 0)
    (hDc : Continuous D) (x₀ : E) :
    ∃ r : ℝ, 0 < r ∧ ∃ (G : E → CameronMartinSpace γ)
      (B : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)) (MG MB : ℝ),
      Continuous G ∧ Continuous B ∧
      (∀ x, HasFDerivAt (fun h : CameronMartinSpace γ =>
        G (x + cameronMartinInclusion γ h)) (HilbertSchmidt.toCLM (B x)) 0) ∧
      (∀ x, ‖G x‖ ≤ MG) ∧ (∀ x, ‖B x‖ ≤ MB) ∧
      EqOn G K (Metric.ball x₀ r) ∧ EqOn B D (Metric.ball x₀ r) := by
  have h1 : ∀ᶠ x in 𝓝 x₀, ‖K x‖ < ‖K x₀‖ + 1 :=
    hK.continuousAt.norm.eventually (gt_mem_nhds (by linarith only [norm_nonneg (K x₀)]))
  have h2 : ∀ᶠ x in 𝓝 x₀, ‖D x‖ < ‖D x₀‖ + 1 :=
    hDc.continuousAt.norm.eventually (gt_mem_nhds (by linarith only [norm_nonneg (D x₀)]))
  obtain ⟨ρ, hρ, hρb⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and h2)
  let r : ℝ := ρ / 4
  have hr : 0 < r := by positivity
  obtain ⟨χ, A, hχc, hχb, hχ1, hχ0, hAc, ⟨M, hM⟩, hχD⟩ :=
    RamerJacobiSmoothing.exists_bounded_hC1_cutoff γ hcenter x₀ hr
  let G : E → CameronMartinSpace γ := fun x => χ x • K x
  let B := cutoffDerivative γ χ A K D
  have hGc : Continuous G := hχc.smul hK
  have hBc : Continuous B := continuous_cutoffDerivative γ hχc hAc hK hDc
  have hBD := hasFDerivAt_cutoff_product γ hχD hD
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg (A x₀)).trans (hM x₀)
  have hGb (x : E) : ‖G x‖ ≤ ‖K x₀‖ + 1 := by
    by_cases hx : x ∈ Metric.ball x₀ (3 * r)
    · have hxρ : x ∈ Metric.ball x₀ ρ := by
        have hx' : dist x x₀ < 3 * r := hx
        change dist x x₀ < ρ
        dsimp only [r] at hx'
        linarith only [hx', hρ]
      calc
        ‖G x‖ = χ x * ‖K x‖ := by
          dsimp only [G]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχb x).1]
        _ ≤ 1 * (‖K x₀‖ + 1) := mul_le_mul (hχb x).2 (hρb x hxρ).1.le (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · have hχz : χ x = 0 := hχ0 (fun h => hx (Metric.ball_subset_ball (by linarith only [hr]) h))
      simp only [G, hχz, zero_smul, norm_zero]
      positivity
  have hBb (x : E) : ‖B x‖ ≤ ‖D x₀‖ + 1 + (‖K x₀‖ + 1) * M := by
    by_cases hx : x ∈ Metric.ball x₀ (3 * r)
    · have hxρ : x ∈ Metric.ball x₀ ρ := by
        have hx' : dist x x₀ < 3 * r := hx
        change dist x x₀ < ρ
        dsimp only [r] at hx'
        linarith only [hx', hρ]
      calc
        ‖B x‖ ≤ ‖χ x • D x‖ + ‖rankOneHS (K x) (A x)‖ := norm_add_le _ _
        _ ≤ χ x * ‖D x‖ + ‖K x‖ * ‖A x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχb x).1]
          exact add_le_add le_rfl (norm_rankOneHS_le _ _)
        _ ≤ (‖D x₀‖ + 1) + (‖K x₀‖ + 1) * M := by
          apply add_le_add
          · simpa only [one_mul] using mul_le_mul (hχb x).2 (hρb x hxρ).2.le (norm_nonneg _) zero_le_one
          · exact mul_le_mul (hρb x hxρ).1.le (hM x) (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
    · have hχz : χ x = 0 := hχ0 (fun h => hx (Metric.ball_subset_ball (by linarith only [hr]) h))
      have hAz := cutoff_hDerivative_eq_zero_off_larger_ball γ hr hχ0 hχD hx
      have hBz : B x = 0 := by
        apply HilbertSchmidt.ext
        intro h
        simp only [B, cutoffDerivative, hχz, hAz, zero_smul, zero_add,
          rankOneHS_apply, zero_apply, HilbertSchmidt.toCLM_zero]
      rw [hBz, norm_zero]
      positivity
  have hGK : EqOn G K (Metric.ball x₀ r) := fun x hx => by
    dsimp only [G]; rw [hχ1 hx, one_smul]
  exact ⟨r, hr, G, B, _, _, hGc, hBc, hBD, hGb, hBb, hGK,
    RamerJacobiProbe.hDerivative_eqOn γ Metric.isOpen_ball hGK (fun x _ => hBD x) (fun x _ => hD x)⟩

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem integrable_sq_of_bound {f : E → ℝ} (hf : Continuous f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    Integrable (fun x => f x ^ 2) γ := by
  apply Integrable.mono' (integrable_const (M ^ 2)) (hf.pow 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2

/-- (c2-1) one section, one map `Q` intertwining with the section projection. -/
theorem integral_moving_sub_sq_le
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    (b : RamerJacobiProbe.RamerProjectionBasis γ) (n : ℕ) (Q : E →L[ℝ] E)
    (hQ : ∀ h, Q (cameronMartinInclusion γ h) = cameronMartinInclusion γ (basisProjection γ b n h))
    {G : E → CameronMartinSpace γ}
    {B : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hG : Continuous G)
    (hBD : ∀ x, HasFDerivAt (fun h : CameronMartinSpace γ =>
      G (x + cameronMartinInclusion γ h)) (HilbertSchmidt.toCLM (B x)) 0)
    (hBc : Continuous B) {MG MB : ℝ} (hGb : ∀ x, ‖G x‖ ≤ MG) (hBb : ∀ x, ‖B x‖ ≤ MB) :
    Integrable (fun x => (RamerJacobiProbe.projectionDivergence γ b (fun y => G (Q y)) (fun y => B (Q y)) n x -
        RamerJacobiProbe.projectionDivergence γ b G B n x) ^ 2) γ ∧
      (∫ x, (RamerJacobiProbe.projectionDivergence γ b (fun y => G (Q y)) (fun y => B (Q y)) n x -
        RamerJacobiProbe.projectionDivergence γ b G B n x) ^ 2 ∂γ) ≤
        (∫ x, ‖G (Q x) - G x‖ ^ 2 ∂γ) + ∫ x, ‖B (Q x) - B x‖ ^ 2 ∂γ := by
  classical
  set Pr := basisProjection γ b n with hPr
  let e : ↥(b.section γ n) → CameronMartinSpace γ := fun j => b.basis j.val
  let ell : ↥(b.section γ n) → E →L[ℝ] ℝ := fun j => b.dual j.val
  have he : Orthonormal ℝ e := b.basis.orthonormal.comp _ Subtype.val_injective
  have hell : ∀ j, gaussianDualInFirstChaos γ (ell j) = e j := fun j => b.dual_eq j.val
  have hPre : ∀ j, Pr (e j) = e j := fun j => finiteProjection_basis he j
  let F : E → CameronMartinSpace γ := fun x => G (Q x) - G x
  let A : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ) :=
    fun x => HilbertSchmidt.precompose (B (Q x)) Pr - B x
  have hF : Continuous F := (hG.comp Q.continuous).sub hG
  have hA : Continuous A := (continuous_precompose_left (hBc.comp Q.continuous) Pr).sub hBc
  have hFD : ∀ x, HasFDerivAt (fun h : CameronMartinSpace γ => F (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (A x)) 0 := by
    intro x
    have hg : HasFDerivAt (fun k : CameronMartinSpace γ => G (Q x + cameronMartinInclusion γ k))
        (HilbertSchmidt.toCLM (B (Q x))) (Pr 0) := by
      rw [map_zero]; exact hBD (Q x)
    have h1 := (hg.comp (0 : CameronMartinSpace γ) Pr.hasFDerivAt).sub (hBD x)
    have hfun : (fun h : CameronMartinSpace γ => F (x + cameronMartinInclusion γ h)) =
        (fun h => ((fun k : CameronMartinSpace γ => G (Q x + cameronMartinInclusion γ k)) ∘ Pr) h -
          G (x + cameronMartinInclusion γ h)) := by
      funext h
      simp only [F, Function.comp_apply, map_add, hQ]
    have hder : HilbertSchmidt.toCLM (A x) =
        (HilbertSchmidt.toCLM (B (Q x))).comp Pr - HilbertSchmidt.toCLM (B x) := by
      simp only [A, HilbertSchmidt.toCLM_sub, HilbertSchmidt.toCLM_precompose]
    rw [hfun, hder]
    exact h1
  have hFb : ∀ x, ‖F x‖ ≤ MG + MG := fun x =>
    (norm_sub_le _ _).trans (add_le_add (hGb _) (hGb _))
  have hAb : ∀ x, ‖A x‖ ≤ MB * ‖Pr‖ + MB := fun x =>
    (norm_sub_le _ _).trans (add_le_add ((HilbertSchmidt.norm_precompose_le _ _).trans
      (mul_le_mul_of_nonneg_right (hBb _) (norm_nonneg _))) (hBb _))
  have hIF : Integrable (fun x => ‖F x‖ ^ 2) γ :=
    integrable_sq_of_bound γ hF.norm (fun x => by rw [abs_norm]; exact hFb x)
  have hIA : Integrable (fun x => ‖A x‖ ^ 2) γ :=
    integrable_sq_of_bound γ hA.norm (fun x => by rw [abs_norm]; exact hAb x)
  obtain ⟨hI, hle⟩ := integral_finite_divergence_sq_le_columns γ hcenter he hell hF hFD hA hIF hIA
  have hδ : ∀ x, (∑ j, (inner ℝ (F x) (e j) * ell j x -
      inner ℝ (HilbertSchmidt.toCLM (A x) (e j)) (e j))) =
      RamerJacobiProbe.projectionDivergence γ b (fun y => G (Q y)) (fun y => B (Q y)) n x -
        RamerJacobiProbe.projectionDivergence γ b G B n x := by
    intro x
    rw [projectionDivergence_eq_finiteDivergence, projectionDivergence_eq_finiteDivergence]
    simp only [finiteDivergence, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := hPre j
    simp only [F, A, e, ell, HilbertSchmidt.toCLM_sub, HilbertSchmidt.toCLM_precompose,
      sub_apply, ContinuousLinearMap.comp_apply, inner_sub_left] at hj ⊢
    rw [hj]
    ring
  have hcol : ∀ x, (∑ j, ‖HilbertSchmidt.toCLM (A x) (e j)‖ ^ 2) ≤ ‖B (Q x) - B x‖ ^ 2 := by
    intro x
    have hc : ∀ j, HilbertSchmidt.toCLM (A x) (e j) = HilbertSchmidt.toCLM (B (Q x) - B x) (e j) := by
      intro j
      have hj := hPre j
      simp only [A, HilbertSchmidt.toCLM_sub, HilbertSchmidt.toCLM_precompose,
        sub_apply, ContinuousLinearMap.comp_apply] at hj ⊢
      rw [hj]
    simp only [hc]
    exact sum_norm_sq_orthonormal_le (B (Q x) - B x) e he
  have hBdiff : Continuous (fun x => ‖B (Q x) - B x‖) := ((hBc.comp Q.continuous).sub hBc).norm
  have hIB : Integrable (fun x => ‖B (Q x) - B x‖ ^ 2) γ :=
    integrable_sq_of_bound γ hBdiff (fun x => by
      rw [abs_norm]; exact (norm_sub_le _ _).trans (add_le_add (hBb _) (hBb _)))
  simp only [hδ] at hI hle
  refine ⟨hI, hle.trans (add_le_add ?_ ?_)⟩
  · exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hIF
      (Eventually.of_forall fun x => norm_analysis_sq_le he (F x))
  · exact integral_mono_of_nonneg
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hIB
      (Eventually.of_forall hcol)

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem tendsto_integral_sq_moving {X : Type*} [NormedAddCommGroup X] {f : E → X} (hf : Continuous f)
    {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) (P : ℕ → E →L[ℝ] E)
    (hPstrong : ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x)) :
    Tendsto (fun N => ∫ x, ‖f (P N x) - f x‖ ^ 2 ∂γ) atTop (𝓝 0) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := γ)
    (F := fun N x => ‖f (P N x) - f x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => (M + M) ^ 2)
    (fun N => (((hf.comp (P N).continuous).sub hf).norm.pow 2).aestronglyMeasurable)
    (integrable_const _) (fun N => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _))) 2)
    (Eventually.of_forall fun x => by
      have h1 : Tendsto (fun N => f (P N x)) atTop (𝓝 (f x)) := (hf.tendsto x).comp (hPstrong x)
      simpa only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
        ((h1.sub_const (f x)).norm.pow 2))
  simpa only [integral_zero] using ht

/-- (c2-2) -/
theorem tendsto_eLpNorm_moving_sub
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    (b : RamerJacobiProbe.RamerProjectionBasis γ) (m : ℕ → ℕ) (P : ℕ → E →L[ℝ] E)
    (hPstrong : ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x))
    (hPi : ∀ N h, P N (cameronMartinInclusion γ h) =
      cameronMartinInclusion γ (basisProjection γ b (m N) h))
    {G : E → CameronMartinSpace γ}
    {B : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hG : Continuous G)
    (hBD : ∀ x, HasFDerivAt (fun h : CameronMartinSpace γ =>
      G (x + cameronMartinInclusion γ h)) (HilbertSchmidt.toCLM (B x)) 0)
    (hBc : Continuous B) {MG MB : ℝ} (hGb : ∀ x, ‖G x‖ ≤ MG) (hBb : ∀ x, ‖B x‖ ≤ MB) :
    Tendsto (fun N => eLpNorm
      (RamerJacobiProbe.projectionDivergence γ b (fun y => G (P N y)) (fun y => B (P N y)) (m N) -
        RamerJacobiProbe.projectionDivergence γ b G B (m N)) 2 γ) atTop (𝓝 0) := by
  have hbound (N : ℕ) := integral_moving_sub_sq_le γ hcenter b (m N) (P N) (hPi N) hG hBD hBc hGb hBb
  apply tendsto_eLpNorm_of_integral_sq_tendsto_zero
    (fun N => ((RamerJacobiProbe.continuous_projectionDivergence γ b (hG.comp (P N).continuous)
      (hBc.comp (P N).continuous) (m N)).sub
      (RamerJacobiProbe.continuous_projectionDivergence γ b hG hBc (m N))).aestronglyMeasurable)
    (fun N => by simpa only [Pi.sub_apply, Function.comp_def] using (hbound N).1)
  refine squeeze_zero (fun N => integral_nonneg fun _ => sq_nonneg _)
    (fun N => by simpa only [Pi.sub_apply, Function.comp_def] using (hbound N).2) ?_
  simpa only [add_zero] using
    (tendsto_integral_sq_moving γ hG hGb P hPstrong).add (tendsto_integral_sq_moving γ hBc hBb P hPstrong)

/-- (c2-3) = 5c-2: local L² convergence of the moving projection divergences to `d`. -/
theorem tendsto_local_l2_moving
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    (b : RamerJacobiProbe.RamerProjectionBasis γ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (P : ℕ → E →L[ℝ] E) (hPnorm : ∀ N y, ‖P N y‖ ≤ ‖y‖)
    (hPstrong : ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x))
    (hPi : ∀ N h, P N (cameronMartinInclusion γ h) =
      cameronMartinInclusion γ (basisProjection γ b (m N) h))
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt (fun h : CameronMartinSpace γ =>
      K (x + cameronMartinInclusion γ h)) (HilbertSchmidt.toCLM (D x)) 0)
    (hDc : Continuous D) {d : E → ℝ}
    (hd : RamerJacobiProbe.LocalGaussianDivergence γ K D univ d) (x₀ : E) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun N => eLpNorm
      (RamerJacobiProbe.projectionDivergence γ b (fun y => K (P N y)) (fun y => D (P N y)) (m N) - d)
        2 (γ.restrict (Metric.ball x₀ r))) atTop (𝓝 0) := by
  obtain ⟨r, hr, G, B, MG, MB, hGc, hBc, hBD, hGb, hBb, hGK, hBDeq⟩ :=
    exists_bounded_local_extension_bound γ hcenter hK hD hDc x₀
  have hGI : Integrable (fun x => ‖G x‖ ^ 2) γ :=
    integrable_sq_of_bound γ hGc.norm (fun x => by rw [abs_norm]; exact hGb x)
  have hBI : Integrable (fun x => ‖B x‖ ^ 2) γ :=
    integrable_sq_of_bound γ hBc.norm (fun x => by rw [abs_norm]; exact hBb x)
  obtain ⟨d₀, -, hd₀, -⟩ :=
    exists_localGaussianDivergence_of_integrable γ hcenter hGc hBD hBc hGI hBI
  have hU : MeasurableSet (Metric.ball x₀ r) := Metric.isOpen_ball.measurableSet
  -- `d = d₀` a.e. on the ball, by uniqueness of the projection limit
  have hdd : d =ᵐ[γ.restrict (Metric.ball x₀ r)] d₀ := by
    have h1 := hd.2 (Metric.ball x₀ r) Metric.isOpen_ball (subset_univ _) b
    have h2 : RamerJacobiProbe.ProjectionLimit γ (RamerJacobiProbe.projectionDivergence γ b K D)
        (Metric.ball x₀ r) d₀ := by
      apply RamerJacobiProbe.ProjectionLimit.of_tendstoInMeasure γ
        (fun n => (RamerJacobiProbe.continuous_projectionDivergence γ b hK hDc n).aestronglyMeasurable)
      apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      have hres : Tendsto (fun n => eLpNorm
          (RamerJacobiProbe.projectionDivergence γ b G B n - d₀) 2
          (γ.restrict (Metric.ball x₀ r))) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hd₀ b)
          (Eventually.of_forall fun _ => zero_le)
          (Eventually.of_forall fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
      apply hres.congr'
      apply Eventually.of_forall
      intro n
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hU] with x hx
      simp only [Pi.sub_apply, RamerJacobiProbe.projectionDivergence, hGK hx, hBDeq hx]
    exact h1.ae_unique γ h2
  have hr2 : 0 < r / 2 := half_pos hr
  have hball : Metric.ball x₀ (r / 2) ⊆ Metric.ball x₀ r :=
    Metric.ball_subset_ball (by linarith only [hr])
  have hU2 : MeasurableSet (Metric.ball x₀ (r / 2)) := Metric.isOpen_ball.measurableSet
  have hev : ∀ᶠ N in atTop, P N x₀ ∈ Metric.ball x₀ (r / 2) :=
    (hPstrong x₀).eventually (Metric.ball_mem_nhds x₀ hr2)
  refine ⟨r / 2, hr2, ?_⟩
  have hlim : Tendsto (fun N => eLpNorm
      (RamerJacobiProbe.projectionDivergence γ b (fun y => G (P N y)) (fun y => B (P N y)) (m N) -
        RamerJacobiProbe.projectionDivergence γ b G B (m N)) 2 γ +
      eLpNorm (RamerJacobiProbe.projectionDivergence γ b G B (m N) - d₀) 2 γ) atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_apply] using
      (tendsto_eLpNorm_moving_sub γ hcenter b m P hPstrong hPi hGc hBD hBc hGb hBb).add
        ((hd₀ b).comp hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with N hN
  have hae : (RamerJacobiProbe.projectionDivergence γ b (fun y => K (P N y)) (fun y => D (P N y)) (m N) - d)
      =ᵐ[γ.restrict (Metric.ball x₀ (r / 2))]
      (RamerJacobiProbe.projectionDivergence γ b (fun y => G (P N y)) (fun y => B (P N y)) (m N) -
        RamerJacobiProbe.projectionDivergence γ b G B (m N)) +
      (RamerJacobiProbe.projectionDivergence γ b G B (m N) - d₀) := by
    filter_upwards [ae_restrict_mem hU2, ae_restrict_of_ae_restrict_of_subset hball hdd] with x hx hdx
    have hPx : P N x ∈ Metric.ball x₀ r := by
      have hN' : dist (P N x₀) x₀ < r / 2 := hN
      have hx' : dist x x₀ < r / 2 := hx
      rw [Metric.mem_ball, dist_eq_norm] at *
      have hsplit : P N x - x₀ = P N (x - x₀) + (P N x₀ - x₀) := by rw [map_sub]; abel
      rw [hsplit]
      calc ‖P N (x - x₀) + (P N x₀ - x₀)‖ ≤ ‖P N (x - x₀)‖ + ‖P N x₀ - x₀‖ := norm_add_le _ _
        _ ≤ ‖x - x₀‖ + ‖P N x₀ - x₀‖ := add_le_add (hPnorm N _) le_rfl
        _ < r / 2 + r / 2 := add_lt_add hx hN
        _ = r := add_halves r
    have hKG : RamerJacobiProbe.projectionDivergence γ b (fun y => K (P N y)) (fun y => D (P N y)) (m N) x =
        RamerJacobiProbe.projectionDivergence γ b (fun y => G (P N y)) (fun y => B (P N y)) (m N) x := by
      simp only [RamerJacobiProbe.projectionDivergence, hGK hPx, hBDeq hPx]
    simp only [Pi.sub_apply, Pi.add_apply, hKG, hdx]
    ring
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add ?_ ?_)
  · exact eLpNorm_mono_measure _ Measure.restrict_le_self
  · exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- 5d-1: gluing. -/
theorem tendstoInMeasure_moving
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    (b : RamerJacobiProbe.RamerProjectionBasis γ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (P : ℕ → E →L[ℝ] E) (hPnorm : ∀ N y, ‖P N y‖ ≤ ‖y‖)
    (hPstrong : ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x))
    (hPi : ∀ N h, P N (cameronMartinInclusion γ h) =
      cameronMartinInclusion γ (basisProjection γ b (m N) h))
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt (fun h : CameronMartinSpace γ =>
      K (x + cameronMartinInclusion γ h)) (HilbertSchmidt.toCLM (D x)) 0)
    (hDc : Continuous D) {d : E → ℝ}
    (hd : RamerJacobiProbe.LocalGaussianDivergence γ K D univ d) :
    TendstoInMeasure γ (fun N =>
      RamerJacobiProbe.projectionDivergence γ b (fun y => K (P N y)) (fun y => D (P N y)) (m N)) atTop d := by
  classical
  choose r hr hloc using
    (fun x₀ : E => tendsto_local_l2_moving γ hcenter b hm P hPnorm hPstrong hPi hK hD hDc hd x₀)
  obtain ⟨S, hSc, hScov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : E => Metric.ball x (r x)) (fun x => Metric.ball_mem_nhds x (hr x))
  have hSne : S.Nonempty := by
    have hz : (0 : E) ∈ ⋃ x ∈ S, Metric.ball x (r x) := by rw [hScov]; trivial
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp hz
    exact ⟨x, hx⟩
  obtain ⟨u, hu⟩ := hSc.exists_eq_range hSne
  let U : ℕ → Set E := fun k => Metric.ball (u k) (r (u k))
  have hU : ∀ k, MeasurableSet (U k) := fun k => Metric.isOpen_ball.measurableSet
  have hcov : ∀ x : E, ∃ k, x ∈ U k := by
    intro x
    have hx : x ∈ ⋃ y ∈ S, Metric.ball y (r y) := by rw [hScov]; trivial
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    rw [hu] at hy
    obtain ⟨k, rfl⟩ := hy
    exact ⟨k, hxy⟩
  exact RamerJacobiGluing.tendstoInMeasure_of_local_ae_l2 γ U hU hcov _ (fun _ => d) d
    (fun _ => EventuallyEq.rfl) (fun k => hloc (u k))

end NlsGge.Signed.Periodic.HC3Step5





/-! sonnet-a IN-GAUSSIAN-JACOBIAN step 2: the Hilbert--Schmidt derivative `D x = (fderiv K x) ∘ i` of an analytic
`K : E → H` along a Hilbert--Schmidt inclusion `i : H → E`, with `HasFDerivAt` and continuity in `x`
(continuity in the Hilbert--Schmidt norm).  Generic; no Gaussian structure. -/
set_option autoImplicit false
noncomputable section
open Filter Topology
open NlsGge.Analysis.RegularizedDeterminant

namespace NlsGge.Signed.Periodic.SonnetAStep2

theorem hasFDerivAt_comp_inclusion {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (i : H →L[ℝ] E) (K : E → H) (x : E)
    (hK : DifferentiableAt ℝ K x) :
    HasFDerivAt (fun h : H => K (x + i h)) ((fderiv ℝ K x).comp i) 0 := by
  have hg0 : x + i 0 = x := by simp
  have hg : HasFDerivAt (fun h : H => x + i h) i (0 : H) := by
    simpa using (i.hasFDerivAt (x := (0 : H))).const_add x
  have hK' : HasFDerivAt K (fderiv ℝ K x) (x + i 0) := by rw [hg0]; exact hK.hasFDerivAt
  exact hK'.comp 0 hg

theorem postcompose_sub {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (A B : F →L[ℝ] G) (T : HilbertSchmidt E F) :
    HilbertSchmidt.postcompose (A - B) T =
      HilbertSchmidt.postcompose A T - HilbertSchmidt.postcompose B T := by
  apply HilbertSchmidt.ext
  intro y
  simp [HilbertSchmidt.toCLM_postcompose]

theorem exists_HS_derivative {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : H →L[ℝ] E) (hi : IsHilbertSchmidt i) (K : E → H) (hK : AnalyticOnNhd ℝ K Set.univ) :
    ∃ D : E → HilbertSchmidt H H,
      (∀ x, HilbertSchmidt.toCLM (D x) = (fderiv ℝ K x).comp i) ∧
      (∀ x, HasFDerivAt (fun h : H => K (x + i h)) (HilbertSchmidt.toCLM (D x)) 0) ∧ Continuous D := by
  let iHS : HilbertSchmidt H E := HilbertSchmidt.ofCLM i hi
  refine ⟨fun x => HilbertSchmidt.postcompose (fderiv ℝ K x) iHS, fun x => rfl, fun x => ?_, ?_⟩
  · exact hasFDerivAt_comp_inclusion i K x ((hK x (Set.mem_univ x)).differentiableAt)
  · have hfd : Continuous (fun x => fderiv ℝ K x) :=
      continuousOn_univ.mp (hK.fderiv).continuousOn
    have hΦ : Continuous (fun A : E →L[ℝ] H => HilbertSchmidt.postcompose A iHS) := by
      refine (LipschitzWith.of_dist_le_mul (K := ‖iHS‖₊) fun A B => ?_).continuous
      rw [dist_eq_norm, dist_eq_norm, ← postcompose_sub]
      calc ‖HilbertSchmidt.postcompose (A - B) iHS‖ ≤ ‖A - B‖ * ‖iHS‖ :=
            HilbertSchmidt.norm_postcompose_le _ _
        _ = (‖iHS‖₊ : ℝ) * ‖A - B‖ := by rw [mul_comm]; rfl
    exact hΦ.comp hfd

end NlsGge.Signed.Periodic.SonnetAStep2



/-! sonnet-a IN-GAUSSIAN-JACOBIAN step 3: invertibility of `1 + D x` from the differentiable inverse displacement.
Generic: `i : H →L E` injective, `T x = x + i (K x)` a homeomorphism with `T⁻¹ y = y + i (Kinv y)`, `K`, `Kinv`
differentiable.  Then `1 + (fderiv K x) ∘ i` is a unit of `H →L H`. -/
set_option autoImplicit false
noncomputable section
open Filter Topology

namespace NlsGge.Signed.Periodic.SonnetAStep3

theorem left_inv_aux {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (i : H →L[ℝ] E) (hi : Function.Injective i) (T : E ≃ₜ E) (K Kinv : E → H)
    (hT : ∀ x, T x = x + i (K x)) (hTinv : ∀ y, T.symm y = y + i (Kinv y))
    (hK : ∀ x, DifferentiableAt ℝ K x) (hKinv : ∀ y, DifferentiableAt ℝ Kinv y) (x : E) :
    (1 + (fderiv ℝ Kinv (T x)).comp i) * (1 + (fderiv ℝ K x).comp i) = 1 := by
  set A : H →L[ℝ] H := (fderiv ℝ K x).comp i with hA
  have hg0 : x + i 0 = x := by simp
  have hg : HasFDerivAt (fun h : H => x + i h) i (0 : H) := by
    simpa using (i.hasFDerivAt (x := (0 : H))).const_add x
  have hKg : HasFDerivAt (fun h : H => K (x + i h)) A 0 := by
    have hK' : HasFDerivAt K (fderiv ℝ K x) (x + i 0) := by rw [hg0]; exact (hK x).hasFDerivAt
    exact hK'.comp 0 hg
  have hiK : HasFDerivAt (fun h : H => i (K (x + i h))) (i.comp A) 0 :=
    (i.hasFDerivAt (x := K (x + i 0))).comp 0 hKg
  have hF : HasFDerivAt (fun h : H => (x + i h) + i (K (x + i h))) (i + i.comp A) 0 := hg.add hiK
  have hF0 : (fun h : H => (x + i h) + i (K (x + i h))) 0 = T x := by
    simp only [map_zero, add_zero]; exact (hT x).symm
  have hKinvF : HasFDerivAt Kinv (fderiv ℝ Kinv (T x))
      ((fun h : H => (x + i h) + i (K (x + i h))) 0) := by
    rw [hF0]; exact (hKinv _).hasFDerivAt
  have hcomp := hKinvF.comp 0 hF
  have key : ∀ h : H, Kinv ((x + i h) + i (K (x + i h))) = -K (x + i h) := by
    intro h
    set y := x + i h with hy
    have hTy := hT y
    have h1 := hTinv (T y)
    rw [T.symm_apply_apply] at h1
    have h2 : i (K y + Kinv (T y)) = 0 := by
      rw [map_add]
      have e1 : i (K y) = T y - y := by rw [hTy]; abel
      have e2 : i (Kinv (T y)) = y - T y := by
        exact eq_sub_of_add_eq' h1.symm
      rw [e1, e2]; abel
    have h3 : K y + Kinv (T y) = 0 := hi (h2.trans (map_zero i).symm)
    rw [← hTy]
    exact eq_neg_of_add_eq_zero_right h3
  have hfun : (Kinv ∘ fun h : H => (x + i h) + i (K (x + i h))) = fun h => -K (x + i h) :=
    funext key
  rw [hfun] at hcomp
  have hder := hcomp.unique hKg.neg
  have e3 : ((fderiv ℝ Kinv (T x)).comp i).comp (1 + A) = -A := by
    rw [ContinuousLinearMap.comp_assoc]
    have : i.comp (1 + A) = i + i.comp A := by
      rw [ContinuousLinearMap.comp_add]; rfl
    rw [this]; exact hder
  rw [add_mul, one_mul]
  change (1 + A) + ((fderiv ℝ Kinv (T x)).comp i).comp (1 + A) = 1
  rw [e3]; abel

theorem isUnit_one_add {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (i : H →L[ℝ] E) (hi : Function.Injective i) (T : E ≃ₜ E) (K Kinv : E → H)
    (hT : ∀ x, T x = x + i (K x)) (hTinv : ∀ y, T.symm y = y + i (Kinv y))
    (hK : ∀ x, DifferentiableAt ℝ K x) (hKinv : ∀ y, DifferentiableAt ℝ Kinv y) (x : E) :
    IsUnit (1 + (fderiv ℝ K x).comp i) := by
  have h1 := left_inv_aux i hi T K Kinv hT hTinv hK hKinv x
  have h2 := left_inv_aux i hi T.symm Kinv K hTinv (fun y => by simpa using hT y) hKinv hK (T x)
  simp only [Homeomorph.symm_apply_apply] at h2
  exact ⟨⟨1 + (fderiv ℝ K x).comp i, 1 + (fderiv ℝ Kinv (T x)).comp i, h2, h1⟩, rfl⟩

end NlsGge.Signed.Periodic.SonnetAStep3


/-! sonnet-a: verbatim copy of the frozen reuse step 4 (finite-dimensional ranges), body only. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Signed.Periodic.ReuseStep4
open NlsGge.Signed.Periodic.GaussianJacobianProbe

/-- Step 4: under injectivity of `e` and the coordinate projection property, each range of `P N` is finite-dimensional. -/
theorem finiteDimensional_range_P {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E →L[ℝ] H1) (he : Function.Injective e)
    (P : ℕ → E →L[ℝ] E)
    (hPcoord : ∀ N x n, coefficients e (P N x) n =
      if n ∈ NlsGge.Pilot.symmetricModes N then coefficients e x n else 0) :
    ∀ N, FiniteDimensional ℝ (LinearMap.range (P N).toLinearMap) := by
  intro N
  let S := NlsGge.Pilot.symmetricModes N
  let f : LinearMap.range (P N).toLinearMap →ₗ[ℝ] (S → ℂ) :=
    { toFun := fun x n => coefficients e x.1 n.1
      map_add' := fun x y => by
        funext n
        simp only [coefficients, map_add, Submodule.coe_add]
        rfl
      map_smul' := fun a x => by
        funext n
        simp only [coefficients, map_smul, Submodule.coe_smul]
        rfl }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hcoord : ∀ n, coefficients e x.1 n = 0 := by
      intro n
      by_cases hn : n ∈ S
      · have := congrFun hx ⟨n, hn⟩
        simpa [f] using this
      · obtain ⟨v, hv⟩ := x.2
        have key := hPcoord N v n
        rw [if_neg hn] at key
        rw [← hv]
        exact key
    have he0 : e x.1 = 0 := by
      apply Subtype.ext
      funext n
      exact hcoord n
    have : x.1 = 0 := he (he0.trans (map_zero e).symm)
    exact Subtype.ext this
  exact Module.Finite.of_injective f hinj

end NlsGge.Signed.Periodic.ReuseStep4


/-! sonnet-a IN-GAUSSIAN-JACOBIAN assembly.  CONDITIONAL on two named propositions:
`RamerGlobalStmt` (the literal statement of the supporting-certified `NlsGge.Probability.ramer_global_jacobi`,
copied; to be replaced by that theorem once a worktree containing IN-RAMER is available to this queue) and
`Step5Stmt` (the finite-section convergence in measure, spec 02b:625-691, NOT proved). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

universe u

namespace NlsGge.Signed.Periodic.SonnetAAssembly
open NlsGge.Probability NlsGge.Analysis.RegularizedDeterminant NlsGge.Signed.Periodic.GaussianJacobianProbe

/-- The literal type of `NlsGge.Probability.ramer_global_jacobi` (IN-RAMER). -/
def RamerGlobalStmt : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (γ : Measure E) [IsGaussian γ] [γ.IsOpenPosMeasure]
    (_hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)
    (T : E ≃ₜ E) (K : E → CameronMartinSpace γ)
    (_hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (_hK : Continuous K)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
    (_hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (_hDc : Continuous D)
    (_hinv : ∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))),
    ∃ d : E → ℝ, RamerJacobiProbe.LocalGaussianDivergence γ K D Set.univ d ∧
      let J : E → ℝ := fun x =>
        |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)
      Measure.map T.symm γ = γ.withDensity (fun x => ENNReal.ofReal (J x)) ∧
      (∀ᵐ x ∂γ, 0 < J x) ∧ Integrable J γ ∧ (∫ x, J x ∂γ) = 1

/-- The finite-section convergence in measure of the source proof (spec 02b:625-691), for the SAME data of the
abstract statement and the SAME `D`, `d` produced by the Ramer step.  All abstract hypotheses are carried. NOT proved. -/
def Step5Stmt : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (e : E →L[ℝ] H1) (he : Function.Injective e)
    (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
    (γ : Measure E) [IsGaussian γ] [γ.IsOpenPosMeasure]
    (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
    (hCM : ∀ h : CameronMartinSpace γ,
      Summable (fun n => q n * ‖coefficients e (cameronMartinInclusion γ h) n‖ ^ 2) ∧
      cameronMartinNormSq γ h =
        2 * ∑' n, q n * ‖coefficients e (cameronMartinInclusion γ h) n‖ ^ 2)
    (hi : IsHilbertSchmidt (cameronMartinInclusion γ))
    (P : ℕ → E →L[ℝ] E)
    (hPid : ∀ N, (P N).comp (P N) = P N)
    (hPsym : ∀ N, (P N).IsSymmetric)
    (hPcoord : ∀ N x n, coefficients e (P N x) n =
      if n ∈ NlsGge.Pilot.symmetricModes N then coefficients e x n else 0)
    (hPstrong : ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x))
    (Q : ℕ → CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)
    (hQid : ∀ N, (Q N).comp (Q N) = Q N)
    (hQsym : ∀ N, (Q N).IsSymmetric)
    (hQincl : ∀ N h, cameronMartinInclusion γ (Q N h) = P N (cameronMartinInclusion γ h))
    (hQstrong : ∀ h, Tendsto (fun N => Q N h) atTop (𝓝 h))
    (T : E ≃ₜ E) (K Kinv : E → CameronMartinSpace γ)
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hTinv : ∀ x, T.symm x = x + cameronMartinInclusion γ (Kinv x))
    (hK : AnalyticOnNhd ℝ K Set.univ)
    (hKinv : AnalyticOnNhd ℝ Kinv Set.univ),
  ∀ (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)) (d : E → ℝ),
    (∀ x, HilbertSchmidt.toCLM (D x) = (fderiv ℝ K x).comp (cameronMartinInclusion γ)) →
    (∀ x, HasFDerivAt (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) → Continuous D →
    (∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))) →
    RamerJacobiProbe.LocalGaussianDivergence γ K D Set.univ d →
    TendstoInMeasure γ (finiteDensity q (coefficients e) T P) atTop
      (fun x => |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2))

/-- thm:IN-GAUSSIAN-JACOBIAN (abstract), approved binders/conclusion verbatim; CONDITIONAL on `RamerGlobalStmt` and
`Step5Stmt`. -/
theorem gaussian_jacobian_bridge_of_ramer_step5 (hRamer : RamerGlobalStmt.{u}) (hStep5 : Step5Stmt.{u})
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (e : E →L[ℝ] H1) (he : Function.Injective e)
    (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
    (γ : Measure E) [IsGaussian γ] [γ.IsOpenPosMeasure]
    (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
    (hCM : ∀ h : CameronMartinSpace γ,
      Summable (fun n => q n * ‖coefficients e (cameronMartinInclusion γ h) n‖ ^ 2) ∧
      cameronMartinNormSq γ h =
        2 * ∑' n, q n * ‖coefficients e (cameronMartinInclusion γ h) n‖ ^ 2)
    (hi : IsHilbertSchmidt (cameronMartinInclusion γ))
    (P : ℕ → E →L[ℝ] E)
    (hPid : ∀ N, (P N).comp (P N) = P N)
    (hPsym : ∀ N, (P N).IsSymmetric)
    (hPcoord : ∀ N x n, coefficients e (P N x) n =
      if n ∈ NlsGge.Pilot.symmetricModes N then coefficients e x n else 0)
    (hPstrong : ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x))
    (Q : ℕ → CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)
    (hQid : ∀ N, (Q N).comp (Q N) = Q N)
    (hQsym : ∀ N, (Q N).IsSymmetric)
    (hQincl : ∀ N h, cameronMartinInclusion γ (Q N h) = P N (cameronMartinInclusion γ h))
    (hQstrong : ∀ h, Tendsto (fun N => Q N h) atTop (𝓝 h))
    (T : E ≃ₜ E) (K Kinv : E → CameronMartinSpace γ)
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hTinv : ∀ x, T.symm x = x + cameronMartinInclusion γ (Kinv x))
    (hK : AnalyticOnNhd ℝ K Set.univ)
    (hKinv : AnalyticOnNhd ℝ Kinv Set.univ) :
    (∀ N, FiniteDimensional ℝ (LinearMap.range (P N).toLinearMap)) ∧
    ∃ D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ),
      (∀ x, HilbertSchmidt.toCLM (D x) = (fderiv ℝ K x).comp (cameronMartinInclusion γ)) ∧
      (∀ x, HasFDerivAt
        (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
        (HilbertSchmidt.toCLM (D x)) 0) ∧ Continuous D ∧
      (∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))) ∧
      ∃ d : E → ℝ, RamerJacobiProbe.LocalGaussianDivergence γ K D Set.univ d ∧
        let J : E → ℝ := fun x =>
          |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)
        γ.map T.symm = γ.withDensity (fun x => ENNReal.ofReal (J x)) ∧
        (∀ᵐ x ∂γ, 0 < J x) ∧ Integrable J γ ∧ (∫ x, J x ∂γ) = 1 ∧
        TendstoInMeasure γ (finiteDensity q (coefficients e) T P) atTop J := by
  have hcenter := NlsGge.Signed.Periodic.SonnetAStep1b.gaussian_centered e he q γ hproduct
  have hiinj : Function.Injective (cameronMartinInclusion γ) := cameronMartinInclusion_injective γ hcenter
  have hKd : ∀ x, DifferentiableAt ℝ K x := fun x => (hK x (Set.mem_univ x)).differentiableAt
  have hKc : Continuous K := continuousOn_univ.mp hK.continuousOn
  refine ⟨NlsGge.Signed.Periodic.ReuseStep4.finiteDimensional_range_P e he P hPcoord, ?_⟩
  obtain ⟨D, hDt, hD, hDc⟩ :=
    NlsGge.Signed.Periodic.SonnetAStep2.exists_HS_derivative (cameronMartinInclusion γ) hi K hK
  have hinv : ∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x)) := fun x => by
    rw [hDt x]
    exact NlsGge.Signed.Periodic.SonnetAStep3.isUnit_one_add (cameronMartinInclusion γ) hiinj T K Kinv hT hTinv
      hKd (fun y => (hKinv y (Set.mem_univ y)).differentiableAt) x
  obtain ⟨d, hLD, hmap, hpos, hint, hone⟩ := hRamer γ hcenter T K hT hKc D hD hDc hinv
  exact ⟨D, hDt, hD, hDc, hinv, d, hLD, hmap, hpos, hint, hone,
    hStep5 e he q hq γ hproduct hCM hi P hPid hPsym hPcoord hPstrong Q hQid hQsym hQincl hQstrong T K Kinv hT hTinv
      hK hKinv D d hDt hD hDc hinv hLD⟩

/-- Discharge: the supporting-certified `ramer_global_jacobi` has exactly the type `RamerGlobalStmt`. -/
theorem ramerGlobalStmt_holds : RamerGlobalStmt.{u} :=
  fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] γ [IsGaussian γ] [γ.IsOpenPosMeasure] =>
    NlsGge.Probability.ramer_global_jacobi γ

theorem ramerGlobalStmt_type_eq : RamerGlobalStmt.{u} =
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (γ : Measure E) [IsGaussian γ] [γ.IsOpenPosMeasure]
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)
    (T : E ≃ₜ E) (K : E → CameronMartinSpace γ)
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hK : Continuous K)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (hDc : Continuous D)
    (hinv : ∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))),
    ∃ d : E → ℝ, RamerJacobiProbe.LocalGaussianDivergence γ K D Set.univ d ∧
      let J : E → ℝ := fun x =>
        |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)
      Measure.map T.symm γ = γ.withDensity (fun x => ENNReal.ofReal (J x)) ∧
      (∀ᵐ x ∂γ, 0 < J x) ∧ Integrable J γ ∧ (∫ x, J x ∂γ) = 1) := rfl

/-- thm:IN-GAUSSIAN-JACOBIAN (abstract), approved binders/conclusion verbatim; conditional ONLY on `Step5Stmt`
(IN-RAMER is applied directly). -/
theorem gaussian_jacobian_bridge_of_step5 (hStep5 : Step5Stmt.{u})
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (e : E →L[ℝ] H1) (he : Function.Injective e)
    (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
    (γ : Measure E) [IsGaussian γ] [γ.IsOpenPosMeasure]
    (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
    (hCM : ∀ h : CameronMartinSpace γ,
      Summable (fun n => q n * ‖coefficients e (cameronMartinInclusion γ h) n‖ ^ 2) ∧
      cameronMartinNormSq γ h =
        2 * ∑' n, q n * ‖coefficients e (cameronMartinInclusion γ h) n‖ ^ 2)
    (hi : IsHilbertSchmidt (cameronMartinInclusion γ))
    (P : ℕ → E →L[ℝ] E)
    (hPid : ∀ N, (P N).comp (P N) = P N)
    (hPsym : ∀ N, (P N).IsSymmetric)
    (hPcoord : ∀ N x n, coefficients e (P N x) n =
      if n ∈ NlsGge.Pilot.symmetricModes N then coefficients e x n else 0)
    (hPstrong : ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x))
    (Q : ℕ → CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)
    (hQid : ∀ N, (Q N).comp (Q N) = Q N)
    (hQsym : ∀ N, (Q N).IsSymmetric)
    (hQincl : ∀ N h, cameronMartinInclusion γ (Q N h) = P N (cameronMartinInclusion γ h))
    (hQstrong : ∀ h, Tendsto (fun N => Q N h) atTop (𝓝 h))
    (T : E ≃ₜ E) (K Kinv : E → CameronMartinSpace γ)
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hTinv : ∀ x, T.symm x = x + cameronMartinInclusion γ (Kinv x))
    (hK : AnalyticOnNhd ℝ K Set.univ)
    (hKinv : AnalyticOnNhd ℝ Kinv Set.univ) :
    (∀ N, FiniteDimensional ℝ (LinearMap.range (P N).toLinearMap)) ∧
    ∃ D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ),
      (∀ x, HilbertSchmidt.toCLM (D x) = (fderiv ℝ K x).comp (cameronMartinInclusion γ)) ∧
      (∀ x, HasFDerivAt
        (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
        (HilbertSchmidt.toCLM (D x)) 0) ∧ Continuous D ∧
      (∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))) ∧
      ∃ d : E → ℝ, RamerJacobiProbe.LocalGaussianDivergence γ K D Set.univ d ∧
        let J : E → ℝ := fun x =>
          |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)
        γ.map T.symm = γ.withDensity (fun x => ENNReal.ofReal (J x)) ∧
        (∀ᵐ x ∂γ, 0 < J x) ∧ Integrable J γ ∧ (∫ x, J x ∂γ) = 1 ∧
        TendstoInMeasure γ (finiteDensity q (coefficients e) T P) atTop J :=
  gaussian_jacobian_bridge_of_ramer_step5 ramerGlobalStmt_holds hStep5 e he q hq γ hproduct hCM hi P hPid hPsym
    hPcoord hPstrong Q hQid hQsym hQincl hQstrong T K Kinv hT hTinv hK hKinv

end NlsGge.Signed.Periodic.SonnetAAssembly



/-! hard-chain3 IN-GAUSSIAN-JACOBIAN step 5d-3: instantiation in the step-5b context.  The finite densities are
`β_N · exp(−δ_N)` with `δ_N` the projection divergence of `K∘P_N`, `D∘P_N` on the `2(2N+1)`-section of the
coordinate Ramer basis (→ `d` in measure by 5d-1) and `β_N → |det₂(D x)| e^{−‖K x‖²/2}` pointwise (5c-1). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Signed.Periodic.HC3Step5d3
open NlsGge.Probability NlsGge.Analysis.RegularizedDeterminant NlsGge.Signed.Periodic.GaussianJacobianProbe
  NlsGge.Signed.Periodic.SonnetAStep5a NlsGge.Signed.Periodic.SonnetAStep5b RamerJacobiProjection RamerJacobiBasis

/-- `‖P y‖ ≤ ‖y‖` for an idempotent symmetric continuous linear map of a real inner product space. -/
theorem norm_apply_le_of_idem_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →L[ℝ] E) (hid : P.comp P = P) (hsym : P.IsSymmetric) (y : E) : ‖P y‖ ≤ ‖y‖ := by
  have hPP : P (P y) = P y := by
    have := congrArg (fun f : E →L[ℝ] E => f y) hid
    simpa only [ContinuousLinearMap.comp_apply] using this
  have h1 : ‖P y‖ * ‖P y‖ ≤ ‖y‖ * ‖P y‖ := by
    have hin : inner ℝ (P y) (P y) = inner ℝ y (P y) := by
      have := hsym y (P y)
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [hPP] at this
      exact this
    rw [← real_inner_self_eq_norm_mul_norm, hin]
    exact real_inner_le_norm _ _
  by_cases h0 : ‖P y‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

theorem mul_exp_rearrange (X A C : ℝ) :
    X * Real.exp (-A - C) = X * Real.exp (-C) * Real.exp (-A) := by
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Step 5d-3. -/
theorem tendstoInMeasure_finiteDensity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (e : E →L[ℝ] H1) (he : Function.Injective e) (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
    (γ : Measure E) [IsGaussian γ]
    (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
    (P : ℕ → E →L[ℝ] E) (hPid : ∀ N, (P N).comp (P N) = P N) (hPsym : ∀ N, (P N).IsSymmetric)
    (hPcoord : ∀ N x n, coefficients e (P N x) n =
      if n ∈ NlsGge.Pilot.symmetricModes N then coefficients e x n else 0)
    (hPstrong : ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x))
    (T : E → E) (K : E → CameronMartinSpace γ)
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hKc : Continuous K) (hKd : ∀ y, DifferentiableAt ℝ K y)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
    (hDt : ∀ y, HilbertSchmidt.toCLM (D y) = (fderiv ℝ K y).comp (cameronMartinInclusion γ))
    (hD : ∀ x, HasFDerivAt (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (hDc : Continuous D) (d : E → ℝ)
    (hLD : RamerJacobiProbe.LocalGaussianDivergence γ K D Set.univ d) :
    TendstoInMeasure γ (finiteDensity q (coefficients e) T P) atTop
      (fun x => |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)) := by
  have hcenter := NlsGge.Signed.Periodic.SonnetAStep1b.gaussian_centered e he q γ hproduct
  have hm : Tendsto (fun N : ℕ => 2 * (2 * N + 1)) atTop atTop :=
    tendsto_atTop_mono (fun N => show N ≤ 2 * (2 * N + 1) by omega) tendsto_id
  have hPnorm : ∀ N y, ‖P N y‖ ≤ ‖y‖ := fun N y =>
    norm_apply_le_of_idem_symm (P N) (hPid N) (hPsym N) y
  have hPi : ∀ N h, P N (cameronMartinInclusion γ h) = cameronMartinInclusion γ
      (basisProjection γ (coordinateRamerBasis e he q hq γ hproduct hcenter) (2 * (2 * N + 1)) h) :=
    fun N h => P_incl e he q hq γ hproduct hcenter P hPcoord N h
  let δ : ℕ → E → ℝ := fun N =>
    RamerJacobiProbe.projectionDivergence γ (coordinateRamerBasis e he q hq γ hproduct hcenter)
      (fun y => K (P N y)) (fun y => D (P N y)) (2 * (2 * N + 1))
  have hδ : TendstoInMeasure γ δ atTop d :=
    NlsGge.Signed.Periodic.HC3Step5.tendstoInMeasure_moving γ hcenter
      (coordinateRamerBasis e he q hq γ hproduct hcenter) hm P hPnorm hPstrong hPi hKc hD hDc hLD
  have hδc : ∀ N, Continuous (δ N) := fun N =>
    RamerJacobiProbe.continuous_projectionDivergence γ (coordinateRamerBasis e he q hq γ hproduct hcenter)
      (hKc.comp (P N).continuous) (hDc.comp (P N).continuous) (2 * (2 * N + 1))
  let β : ℕ → E → ℝ := fun N x =>
    |NlsGge.Ramer.finiteDet2 (RamerJacobiFiniteChange.compressedDerivative γ
        (secVec e he q hq γ hproduct hcenter N) (fun y => D (P N y)) x)| *
      Real.exp (-(‖analysis (secVec e he q hq γ hproduct hcenter N) (K (P N x))‖ ^ 2 / 2))
  have hform : ∀ N x, finiteDensity q (coefficients e) T P N x = β N x * Real.exp (-δ N x) := by
    intro N x
    rw [finiteDensity_eq_projectionDivergence_form e he q hq γ hproduct hcenter P hPcoord T K hT hKd D hDt N x]
    exact mul_exp_rearrange _ _ _
  have hfdc : ∀ N, Continuous (finiteDensity q (coefficients e) T P N) := by
    intro N
    have hfun : finiteDensity q (coefficients e) T P N =
        RamerJacobiFiniteChange.sectionJacobian γ (secVec e he q hq γ hproduct hcenter N)
          (fun j => (coordinateRamerBasis e he q hq γ hproduct hcenter).dual j.1)
          (fun y => K (P N y)) (fun y => D (P N y)) :=
      funext (finiteDensity_eq_sectionJacobian e he q hq γ hproduct hcenter P hPcoord T K hT hKd D hDt N)
    rw [hfun]
    exact RamerJacobiFiniteChange.continuous_sectionJacobian γ _ _
      (hKc.comp (P N).continuous) (hDc.comp (P N).continuous)
  have hβm : ∀ N, AEStronglyMeasurable (β N) γ := by
    intro N
    have hfun : β N = fun x => finiteDensity q (coefficients e) T P N x * Real.exp (δ N x) := by
      funext x
      rw [hform, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hfun]
    exact ((hfdc N).mul (Real.continuous_exp.comp (hδc N))).aestronglyMeasurable
  have hβ : ∀ x, Tendsto (fun N => β N x) atTop
      (𝓝 (|det2 (D x)| * Real.exp (-(‖K x‖ ^ 2 / 2)))) := by
    intro x
    have hk : Tendsto (fun N => K (P N x)) atTop (𝓝 (K x)) := (hKc.tendsto x).comp (hPstrong x)
    have hA : Tendsto (fun N => D (P N x)) atTop (𝓝 (D x)) := (hDc.tendsto x).comp (hPstrong x)
    have h1 := (NlsGge.Signed.Periodic.HC2Step5.tendsto_finiteDet2_moving γ
      (coordinateRamerBasis e he q hq γ hproduct hcenter) hm hA).abs
    have h2 := (((NlsGge.Signed.Periodic.HC2Step5.tendsto_norm_analysis_sq_moving γ
      (coordinateRamerBasis e he q hq γ hproduct hcenter) hm hk).div_const 2).neg).rexp
    exact h1.mul h2
  have hF : Continuous (Function.uncurry fun a c : ℝ => c * Real.exp (-a)) :=
    continuous_snd.mul (Real.continuous_exp.comp continuous_fst.neg)
  have hcomp := NlsGge.Signed.Periodic.SonnetAStep5d.tendstoInMeasure_comp_continuous γ δ d β
    (fun x => |det2 (D x)| * Real.exp (-(‖K x‖ ^ 2 / 2))) (fun a c : ℝ => c * Real.exp (-a)) hF
    (fun N => (hδc N).aestronglyMeasurable) hβm hδ (ae_of_all _ hβ)
  have e1 : finiteDensity q (coefficients e) T P = fun N x => β N x * Real.exp (-δ N x) :=
    funext fun N => funext fun x => hform N x
  have e2 : (fun x => |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)) =
      fun x => |det2 (D x)| * Real.exp (-(‖K x‖ ^ 2 / 2)) * Real.exp (-d x) := by
    funext x
    simp only [cameronMartinNormSq]
    exact mul_exp_rearrange _ _ _
  rw [e1, e2]
  exact hcomp

end NlsGge.Signed.Periodic.HC3Step5d3



/-! hard-chain3 IN-GAUSSIAN-JACOBIAN step 5e: discharge of `Step5Stmt`; the approved abstract bridge with no
step-5 (and no Ramer) assumption. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Signed.Periodic.HC3Step5e
open NlsGge.Probability NlsGge.Analysis.RegularizedDeterminant NlsGge.Signed.Periodic.GaussianJacobianProbe
  NlsGge.Signed.Periodic.SonnetAAssembly

/-- Step 5e: the finite-section convergence in measure holds (all hypotheses of the abstract statement given). -/
theorem step5_holds : Step5Stmt.{u} := by
  intro E _ _ _ _ _ _ e he q hq γ _ _ hproduct hCM hi P hPid hPsym hPcoord hPstrong Q hQid hQsym hQincl hQstrong
    T K Kinv hT hTinv hK hKinv D d hDt hD hDc hinv hLD
  exact NlsGge.Signed.Periodic.HC3Step5d3.tendstoInMeasure_finiteDensity e he q hq γ hproduct P hPid hPsym
    hPcoord hPstrong T K hT (continuousOn_univ.mp hK.continuousOn)
    (fun x => (hK x (Set.mem_univ x)).differentiableAt) D hDt hD hDc d hLD

end NlsGge.Signed.Periodic.HC3Step5e

namespace NlsGge.Signed.Periodic
open NlsGge.Probability NlsGge.Analysis.RegularizedDeterminant
open GaussianJacobianProbe

/-- Exact abstract source statement, thm:IN-GAUSSIAN-JACOBIAN, lines 603–622.
The data below describe only the manuscript carriers and its explicit hypotheses.
No Ramer conclusion, divergence approximation or determinant convergence is an input. -/
theorem gaussian_jacobian_bridge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (e : E →L[ℝ] H1) (he : Function.Injective e)
    (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
    (γ : Measure E) [IsGaussian γ] [γ.IsOpenPosMeasure]
    (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
    (hCM : ∀ h : CameronMartinSpace γ,
      Summable (fun n => q n * ‖coefficients e (cameronMartinInclusion γ h) n‖ ^ 2) ∧
      cameronMartinNormSq γ h =
        2 * ∑' n, q n * ‖coefficients e (cameronMartinInclusion γ h) n‖ ^ 2)
    (hi : IsHilbertSchmidt (cameronMartinInclusion γ))
    (P : ℕ → E →L[ℝ] E)
    (hPid : ∀ N, (P N).comp (P N) = P N)
    (hPsym : ∀ N, (P N).IsSymmetric)
    (hPcoord : ∀ N x n, coefficients e (P N x) n =
      if n ∈ NlsGge.Pilot.symmetricModes N then coefficients e x n else 0)
    (hPstrong : ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x))
    (Q : ℕ → CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)
    (hQid : ∀ N, (Q N).comp (Q N) = Q N)
    (hQsym : ∀ N, (Q N).IsSymmetric)
    (hQincl : ∀ N h, cameronMartinInclusion γ (Q N h) = P N (cameronMartinInclusion γ h))
    (hQstrong : ∀ h, Tendsto (fun N => Q N h) atTop (𝓝 h))
    (T : E ≃ₜ E) (K Kinv : E → CameronMartinSpace γ)
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hTinv : ∀ x, T.symm x = x + cameronMartinInclusion γ (Kinv x))
    (hK : AnalyticOnNhd ℝ K Set.univ)
    (hKinv : AnalyticOnNhd ℝ Kinv Set.univ) :
    (∀ N, FiniteDimensional ℝ (LinearMap.range (P N).toLinearMap)) ∧
    ∃ D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ),
      (∀ x, HilbertSchmidt.toCLM (D x) = (fderiv ℝ K x).comp (cameronMartinInclusion γ)) ∧
      (∀ x, HasFDerivAt
        (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
        (HilbertSchmidt.toCLM (D x)) 0) ∧ Continuous D ∧
      (∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))) ∧
      ∃ d : E → ℝ, RamerJacobiProbe.LocalGaussianDivergence γ K D Set.univ d ∧
        let J : E → ℝ := fun x =>
          |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)
        γ.map T.symm = γ.withDensity (fun x => ENNReal.ofReal (J x)) ∧
        (∀ᵐ x ∂γ, 0 < J x) ∧ Integrable J γ ∧ (∫ x, J x ∂γ) = 1 ∧
        TendstoInMeasure γ (finiteDensity q (coefficients e) T P) atTop J := by
  exact SonnetAAssembly.gaussian_jacobian_bridge_of_step5 HC3Step5e.step5_holds e he q hq γ hproduct hCM hi
    P hPid hPsym hPcoord hPstrong Q hQid hQsym hQincl hQstrong T K Kinv hT hTinv hK hKinv

/-- The approved statement (statement.lean lines 130-169, binders and conclusion verbatim) as a proposition. -/
def GaussianJacobianBridgeStmt : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (e : E →L[ℝ] H1) (he : Function.Injective e)
    (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
    (γ : Measure E) [IsGaussian γ] [γ.IsOpenPosMeasure]
    (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
    (hCM : ∀ h : CameronMartinSpace γ,
      Summable (fun n => q n * ‖coefficients e (cameronMartinInclusion γ h) n‖ ^ 2) ∧
      cameronMartinNormSq γ h =
        2 * ∑' n, q n * ‖coefficients e (cameronMartinInclusion γ h) n‖ ^ 2)
    (hi : IsHilbertSchmidt (cameronMartinInclusion γ))
    (P : ℕ → E →L[ℝ] E)
    (hPid : ∀ N, (P N).comp (P N) = P N)
    (hPsym : ∀ N, (P N).IsSymmetric)
    (hPcoord : ∀ N x n, coefficients e (P N x) n =
      if n ∈ NlsGge.Pilot.symmetricModes N then coefficients e x n else 0)
    (hPstrong : ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x))
    (Q : ℕ → CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)
    (hQid : ∀ N, (Q N).comp (Q N) = Q N)
    (hQsym : ∀ N, (Q N).IsSymmetric)
    (hQincl : ∀ N h, cameronMartinInclusion γ (Q N h) = P N (cameronMartinInclusion γ h))
    (hQstrong : ∀ h, Tendsto (fun N => Q N h) atTop (𝓝 h))
    (T : E ≃ₜ E) (K Kinv : E → CameronMartinSpace γ)
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hTinv : ∀ x, T.symm x = x + cameronMartinInclusion γ (Kinv x))
    (hK : AnalyticOnNhd ℝ K Set.univ)
    (hKinv : AnalyticOnNhd ℝ Kinv Set.univ),
    (∀ N, FiniteDimensional ℝ (LinearMap.range (P N).toLinearMap)) ∧
    ∃ D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ),
      (∀ x, HilbertSchmidt.toCLM (D x) = (fderiv ℝ K x).comp (cameronMartinInclusion γ)) ∧
      (∀ x, HasFDerivAt
        (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
        (HilbertSchmidt.toCLM (D x)) 0) ∧ Continuous D ∧
      (∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))) ∧
      ∃ d : E → ℝ, RamerJacobiProbe.LocalGaussianDivergence γ K D Set.univ d ∧
        let J : E → ℝ := fun x =>
          |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)
        γ.map T.symm = γ.withDensity (fun x => ENNReal.ofReal (J x)) ∧
        (∀ᵐ x ∂γ, 0 < J x) ∧ Integrable J γ ∧ (∫ x, J x ∂γ) = 1 ∧
        TendstoInMeasure γ (finiteDensity q (coefficients e) T P) atTop J

/-- Type-equality witness: the proved theorem has exactly the approved type. -/
theorem gaussian_jacobian_bridge_type_eq :
    GaussianJacobianBridgeStmt.{u} = type_of% @gaussian_jacobian_bridge.{u} := rfl

theorem gaussianJacobianBridgeStmt_holds : GaussianJacobianBridgeStmt.{u} := @gaussian_jacobian_bridge.{u}

end NlsGge.Signed.Periodic

