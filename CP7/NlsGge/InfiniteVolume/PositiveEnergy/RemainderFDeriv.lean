import NlsGge.InfiniteVolume.PositiveEnergy.LocalizedRemainders
import NlsGge.InfiniteVolume.PositiveEnergy.RemainderBound

/-!
# MO-15 (W6b): the Fréchet derivative of `weightedRemainder` on the weighted Hilbert space

Proof-internal helper of `thm:MO-15`, conjunct (2).  LOCAL ROUTE (recorded in log.md): the Fréchet
differentiability is obtained from the jet-polynomial representation `density_eq_eval_rhoPoly`
(certified), `u ↦ (Re/Im u^{(k)})_{k ≤ j}` being bounded real-linear maps from the weighted Hilbert space
to `C([0,L],ℝ)`, a normed commutative algebra: `R_j` is the bounded linear functional `f ↦ ∫₀ᴸ φ f`
applied to a polynomial in these linear maps, hence differentiable.
-/

set_option autoImplicit false
open scoped ContDiff ENNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.InfiniteVolume NlsGge.Signed

noncomputable section

/-- the `k`-th derivative of the `n`-th orthonormal Fourier mode -/
def jetCoeff (T : ℝ) (k : ℕ) (n : ℤ) (x : ℝ) : ℂ :=
  ((Real.sqrt T : ℝ) : ℂ)⁻¹ * (Complex.I * (freq T n : ℝ)) ^ k *
    Complex.exp (Complex.I * (freq T n : ℝ) * (x : ℝ))

theorem iteratedDeriv_fourierTerm_eq (T : ℝ) (a : ℂ) (n : ℤ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fourierTerm T a n) x = a * jetCoeff T k n x := by
  rw [fourierTerm_eq]
  have hcd : ContDiffAt ℝ (k : ℕ∞) (fun y : ℝ =>
      Complex.exp ((Complex.I * (freq T n : ℝ)) * (y : ℂ))) x :=
    ((contDiff_cexp_mul _).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [iteratedDeriv_const_mul _ hcd, iteratedDeriv_cexp_mul]
  unfold jetCoeff
  ring

theorem norm_jetCoeff (T : ℝ) (k : ℕ) (n : ℤ) (x : ℝ) :
    ‖jetCoeff T k n x‖ = (Real.sqrt T)⁻¹ * |freq T n| ^ k := by
  have hn : ‖Complex.exp (Complex.I * (freq T n : ℝ) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  unfold jetCoeff
  simp only [norm_mul, norm_pow, hn, norm_inv, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg T), one_mul, mul_one]

variable {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc) (s : ℝ)
  {T : ℝ} (hT : 0 < T)

include hb in
theorem iteratedDeriv_field (c : WeightedCircle (convexSobolevWeight hp hS s) T) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (convexFieldOfCoeffs hp hb hS s hT c) x =
      ∑' n : ℤ, (c : ℤ → ℂ) n * jetCoeff T k n x := by
  unfold convexFieldOfCoeffs
  rw [fourierSeriesTsum_eq, iteratedDeriv_eq_iteratedFDeriv]
  have hv : ∀ k : ℕ, ((k : ℕ∞) ≤ ⊤) → Summable (fun n : ℤ =>
      ‖(c : ℤ → ℂ) n‖ * |freq T n| ^ k * (Real.sqrt T)⁻¹) :=
    fun k _ => (summable_norm_mul_pow_freq hp hb hS s hT c k).mul_right _
  have hbd : ∀ (k : ℕ) (n : ℤ) (x : ℝ), (k : ℕ∞) ≤ ⊤ →
      ‖iteratedFDeriv ℝ k (fourierTerm T ((c : ℤ → ℂ) n) n) x‖ ≤
        ‖(c : ℤ → ℂ) n‖ * |freq T n| ^ k * (Real.sqrt T)⁻¹ := fun k n x _ => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fourierTerm]
    exact le_of_eq (by ring)
  rw [iteratedFDeriv_tsum_apply (N := ⊤) (fun n => fourierTerm_contDiff T _ n) hv hbd le_top]
  have hsm : Summable (fun n : ℤ => iteratedFDeriv ℝ k (fourierTerm T ((c : ℤ → ℂ) n) n) x) :=
    Summable.of_norm_bounded (hv k (by exact_mod_cast le_top)) (fun n => hbd k n x (by exact_mod_cast le_top))
  rw [ContinuousMultilinearMap.tsum_eval hsm]
  refine tsum_congr fun n => ?_
  rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_fourierTerm_eq]

include hb hT in
theorem tsum_abs_mul_pow_le (c : WeightedCircle (convexSobolevWeight hp hS s) T) (k : ℕ) :
    ∑' n : ℤ, ‖(c : ℤ → ℂ) n‖ * |freq T n| ^ k ≤
      ‖c‖ * Real.sqrt (∑' n : ℤ, freq T n ^ (2 * k) /
        (evenSeries sc (freq T n) * (1 + freq T n ^ 2) ^ (-s))) := by
  set w : ℤ → ℝ := fun n => evenSeries sc (freq T n) * (1 + freq T n ^ 2) ^ (-s) with hw
  have hwpos : ∀ n, 0 < w n := fun n => (convexSobolevWeight hp hS s).pos _
  have hH := NlsGge.Pilot.weightedHilbert_hasSum
    (fun n : ℤ => (convexSobolevWeight hp hS s).toFun (freq T n)) c
  have hD := summable_pow_div_convexWeight hp hb hS s hT k
  have hf : ∀ n, 0 ≤ Real.sqrt (w n) * ‖(c : ℤ → ℂ) n‖ := fun n => by positivity
  have hg : ∀ n, 0 ≤ |freq T n| ^ k / Real.sqrt (w n) := fun n => by positivity
  have hf2 : ∀ n, (Real.sqrt (w n) * ‖(c : ℤ → ℂ) n‖) ^ (2 : ℝ) = w n * ‖(c : ℤ → ℂ) n‖ ^ 2 := by
    intro n
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hwpos n).le]
  have hg2 : ∀ n, (|freq T n| ^ k / Real.sqrt (w n)) ^ (2 : ℝ) = freq T n ^ (2 * k) / w n := by
    intro n
    rw [Real.rpow_two, div_pow, Real.sq_sqrt (hwpos n).le, ← pow_mul, mul_comm k 2, pow_mul,
      sq_abs, ← pow_mul]
  have hfs : Summable fun n => (Real.sqrt (w n) * ‖(c : ℤ → ℂ) n‖) ^ (2 : ℝ) := by
    simp_rw [hf2]; exact hH.summable
  have hgs : Summable fun n => (|freq T n| ^ k / Real.sqrt (w n)) ^ (2 : ℝ) := by
    simp_rw [hg2]; exact hD
  have hHL := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg
    (Real.HolderConjugate.two_two) hf hg hfs hgs
  have e1 : ∀ n, Real.sqrt (w n) * ‖(c : ℤ → ℂ) n‖ * (|freq T n| ^ k / Real.sqrt (w n)) =
      ‖(c : ℤ → ℂ) n‖ * |freq T n| ^ k := by
    intro n
    have : Real.sqrt (w n) ≠ 0 := (Real.sqrt_pos.2 (hwpos n)).ne'
    field_simp
  simp_rw [e1, hf2, hg2] at hHL
  have e2 : ∑' n : ℤ, w n * ‖(c : ℤ → ℂ) n‖ ^ 2 = ‖c‖ ^ 2 := hH.tsum_eq
  rw [e2] at hHL
  have e3 : (‖c‖ ^ 2) ^ (1 / 2 : ℝ) = ‖c‖ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have e4 : ∀ y : ℝ, y ^ (1 / 2 : ℝ) = Real.sqrt y := fun y => by
    rw [Real.sqrt_eq_rpow]
  rw [e3, e4] at hHL
  exact hHL

include hb hT in
theorem summable_jet (c : WeightedCircle (convexSobolevWeight hp hS s) T) (k : ℕ) (x : ℝ) :
    Summable (fun n : ℤ => (c : ℤ → ℂ) n * jetCoeff T k n x) := by
  refine Summable.of_norm_bounded
    ((summable_norm_mul_pow_freq hp hb hS s hT c k).mul_right (Real.sqrt T)⁻¹) fun n => ?_
  rw [norm_mul, norm_jetCoeff]
  exact le_of_eq (by ring)

include hb hT in
theorem norm_jet_le (c : WeightedCircle (convexSobolevWeight hp hS s) T) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (convexFieldOfCoeffs hp hb hS s hT c) x‖ ≤
      ((Real.sqrt T)⁻¹ * Real.sqrt (∑' n : ℤ, freq T n ^ (2 * k) /
        (evenSeries sc (freq T n) * (1 + freq T n ^ 2) ^ (-s)))) * ‖c‖ := by
  rw [iteratedDeriv_field hp hb hS s hT]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · exact (summable_jet hp hb hS s hT c k x).norm
  · have h1 : ∀ n : ℤ, ‖(c : ℤ → ℂ) n * jetCoeff T k n x‖ =
        (Real.sqrt T)⁻¹ * (‖(c : ℤ → ℂ) n‖ * |freq T n| ^ k) := fun n => by
      rw [norm_mul, norm_jetCoeff]; ring
    simp_rw [h1]
    rw [tsum_mul_left]
    have := tsum_abs_mul_pow_le hp hb hS s hT c k
    calc (Real.sqrt T)⁻¹ * ∑' n : ℤ, ‖(c : ℤ → ℂ) n‖ * |freq T n| ^ k
        ≤ (Real.sqrt T)⁻¹ * (‖c‖ * Real.sqrt (∑' n : ℤ, freq T n ^ (2 * k) /
        (evenSeries sc (freq T n) * (1 + freq T n ^ 2) ^ (-s)))) := by gcongr
      _ = _ := by ring

include hb hT in
theorem jet_add (c c' : WeightedCircle (convexSobolevWeight hp hS s) T) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (convexFieldOfCoeffs hp hb hS s hT (c + c')) x =
      iteratedDeriv k (convexFieldOfCoeffs hp hb hS s hT c) x +
        iteratedDeriv k (convexFieldOfCoeffs hp hb hS s hT c') x := by
  rw [iteratedDeriv_field hp hb hS s hT, iteratedDeriv_field hp hb hS s hT,
    iteratedDeriv_field hp hb hS s hT, ← Summable.tsum_add (summable_jet hp hb hS s hT c k x)
      (summable_jet hp hb hS s hT c' k x)]
  refine tsum_congr fun n => ?_
  show ((c : ℤ → ℂ) n + (c' : ℤ → ℂ) n) * _ = _
  ring

include hb hT in
theorem jet_smul (r : ℝ) (c : WeightedCircle (convexSobolevWeight hp hS s) T) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (convexFieldOfCoeffs hp hb hS s hT (r • c)) x =
      (r : ℂ) * iteratedDeriv k (convexFieldOfCoeffs hp hb hS s hT c) x := by
  rw [iteratedDeriv_field hp hb hS s hT, iteratedDeriv_field hp hb hS s hT, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  show ((r : ℂ) * (c : ℤ → ℂ) n) * _ = _
  ring

/-- real or imaginary part -/
def reIm (β : Bool) (z : ℂ) : ℝ := if β then z.im else z.re

theorem abs_reIm_le (β : Bool) (z : ℂ) : |reIm β z| ≤ ‖z‖ := by
  unfold reIm; split_ifs
  · exact Complex.abs_im_le_norm z
  · exact Complex.abs_re_le_norm z

include hb hT in
/-- the jet functional `c ↦ (x ↦ Re/Im u_c^{(k)}(x))` as a continuous function on `[0,T]` -/
def jetFun (k : ℕ) (β : Bool) (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun x => reIm β (iteratedDeriv k (convexFieldOfCoeffs hp hb hS s hT c) x.1), by
    have h : Continuous (iteratedDeriv k (convexFieldOfCoeffs hp hb hS s hT c)) :=
      (convexFieldOfCoeffs_contDiff hp hb hS s hT c).continuous_iteratedDeriv k (by simp)
    unfold reIm
    split_ifs
    · exact Complex.continuous_im.comp (h.comp continuous_subtype_val)
    · exact Complex.continuous_re.comp (h.comp continuous_subtype_val)⟩

/-- the jet constant -/
def jetConst (hp : 0 < p) (hS : IsConvexReference p b sc) (s : ℝ) (T : ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt T)⁻¹ * Real.sqrt (∑' n : ℤ, freq T n ^ (2 * k) /
    (evenSeries sc (freq T n) * (1 + freq T n ^ 2) ^ (-s)))

include hb hT in
/-- bounded real-linear jet map `X_{S,s,T} → C([0,T],ℝ)` -/
def jetCLM (k : ℕ) (β : Bool) :
    WeightedCircle (convexSobolevWeight hp hS s) T →L[ℝ] C(Set.Icc (0 : ℝ) T, ℝ) :=
  LinearMap.mkContinuous
    { toFun := jetFun hp hb hS s hT k β
      map_add' := fun c c' => by
        ext x
        simp only [jetFun, ContinuousMap.coe_mk, ContinuousMap.add_apply]
        rw [jet_add hp hb hS s hT]
        unfold reIm; split_ifs <;> simp
      map_smul' := fun r c => by
        ext x
        simp only [jetFun, ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
        rw [jet_smul hp hb hS s hT]
        unfold reIm; split_ifs <;> simp }
    (jetConst hp hS s T k : ℝ)
    (fun c => by
      refine (ContinuousMap.norm_le _ (by
        unfold jetConst; positivity)).2 fun x => ?_
      simp only [jetFun, ContinuousMap.coe_mk, Real.norm_eq_abs]
      exact (abs_reIm_le _ _).trans (norm_jet_le hp hb hS s hT c k x.1))

include hb hT in
theorem jetCLM_apply (k : ℕ) (β : Bool) (c : WeightedCircle (convexSobolevWeight hp hS s) T)
    (x : Set.Icc (0 : ℝ) T) :
    jetCLM hp hb hS s hT k β c x =
      reIm β (iteratedDeriv k (convexFieldOfCoeffs hp hb hS s hT c) x.1) := rfl

theorem differentiable_aeval {E B σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing B] [NormedAlgebra ℝ B] (A : σ → E →L[ℝ] B) (P : MvPolynomial σ ℝ) :
    Differentiable ℝ (fun c : E => MvPolynomial.aeval (fun i => A i c) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.aeval_C]
      exact differentiable_const _
  | add P Q hP hQ =>
      simp only [map_add]
      exact hP.add hQ
  | mul_X P v hP =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact hP.mul (A v).differentiable

theorem aeval_apply_cm {K σ : Type*} [TopologicalSpace K] [CompactSpace K] (f : σ → C(K, ℝ))
    (P : MvPolynomial σ ℝ) (x : K) :
    (MvPolynomial.aeval f P) x = MvPolynomial.eval (fun i => f i x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P v hP => simp [hP]

/-- `f ↦ ∫₀ᵀ φ f` on `C([0,T],ℝ)` -/
def integralCLM (φ : ℝ → ℝ) (hφ : Continuous φ) {T : ℝ} (hT : 0 < T) :
    C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x in (0 : ℝ)..T, φ x * f (Set.projIcc 0 T hT.le x)
      map_add' := fun f g => by
        have hf : Continuous fun x : ℝ => φ x * f (Set.projIcc 0 T hT.le x) :=
          hφ.mul (f.continuous.comp continuous_projIcc)
        have hg : Continuous fun x : ℝ => φ x * g (Set.projIcc 0 T hT.le x) :=
          hφ.mul (g.continuous.comp continuous_projIcc)
        rw [← intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
        congr 1; funext x; simp [mul_add]
      map_smul' := fun r f => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext x; ring }
    (∫ x in (0 : ℝ)..T, ‖φ x‖)
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (intervalIntegral.norm_integral_le_integral_norm hT.le).trans ?_
      have h1 : ∫ x in (0 : ℝ)..T, ‖φ x * f (Set.projIcc 0 T hT.le x)‖ ≤
          ∫ x in (0 : ℝ)..T, ‖φ x‖ * ‖f‖ := by
        refine intervalIntegral.integral_mono_on hT.le ?_ ?_ fun x _ => ?_
        · exact ((hφ.mul (f.continuous.comp continuous_projIcc)).norm).intervalIntegrable _ _
        · exact (hφ.norm.mul continuous_const).intervalIntegrable _ _
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
      refine h1.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_mul_const])

theorem integralCLM_apply (φ : ℝ → ℝ) (hφ : Continuous φ) {T : ℝ} (hT : 0 < T)
    (f : C(Set.Icc (0 : ℝ) T, ℝ)) :
    integralCLM φ hφ hT f = ∫ x in (0 : ℝ)..T, φ x * f (Set.projIcc 0 T hT.le x) := rfl

include hb hT in
/-- the `C([0,T])`-valued polynomial in the jets representing `ρ_{2j} - |u^{(j)}|²` -/
def remainderPoly (j : ℕ) (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    C(Set.Icc (0 : ℝ) T, ℝ) :=
  MvPolynomial.aeval (fun i : Fin (j + 1) × Bool => jetCLM hp hb hS s hT i.1 i.2 c)
      (NlsGge.Hierarchy.Positive.rhoPoly j) -
    jetCLM hp hb hS s hT j false c ^ 2 - jetCLM hp hb hS s hT j true c ^ 2

include hb hT in
theorem weightedRemainder_eq (φ : ℝ → ℝ) (hφ : Continuous φ) (j : ℕ)
    (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    weightedRemainder hp hb hS s hT j φ c =
      integralCLM φ hφ hT (remainderPoly hp hb hS s hT j c) := by
  unfold weightedRemainder localizedRemainder
  rw [integralCLM_apply]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hT.le] at hx
  beta_reduce
  rw [Set.projIcc_of_mem _ hx]
  congr 1
  have hu := convexFieldOfCoeffs_contDiff hp hb hS s hT c
  rw [NlsGge.Hierarchy.Positive.density_eq_eval_rhoPoly hu j x]
  unfold remainderPoly
  simp only [ContinuousMap.sub_apply, ContinuousMap.pow_apply]
  rw [aeval_apply_cm]
  have h1 : (fun i : Fin (j + 1) × Bool => (jetCLM hp hb hS s hT i.1 i.2 c) ⟨x, hx⟩) =
      NlsGge.Hierarchy.Positive.realJet j (convexFieldOfCoeffs hp hb hS s hT c) x := rfl
  rw [h1, jetCLM_apply, jetCLM_apply, Complex.sq_norm, Complex.normSq_apply]
  simp only [reIm, if_true, Bool.false_eq_true, if_false]
  ring

include hb hT in
/-- **W6b / conjunct (2)**: every localized remainder has a real Fréchet derivative on `X_{S,s,T}`
(a continuous real-linear functional) at every point. -/
theorem weightedRemainder_hasFDerivAt (φ : ℝ → ℝ) (hφ : Continuous φ) (j : ℕ)
    (c₀ : WeightedCircle (convexSobolevWeight hp hS s) T) :
    ∃ Λ : WeightedCircle (convexSobolevWeight hp hS s) T →L[ℝ] ℝ,
      HasFDerivAt (𝕜 := ℝ)
        (fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
          weightedRemainder hp hb hS s hT j φ v) Λ c₀ := by
  have hd : Differentiable ℝ (fun c : WeightedCircle (convexSobolevWeight hp hS s) T =>
      integralCLM φ hφ hT (remainderPoly hp hb hS s hT j c)) := by
    refine (integralCLM φ hφ hT).differentiable.comp ?_
    unfold remainderPoly
    exact ((differentiable_aeval (fun i : Fin (j + 1) × Bool => jetCLM hp hb hS s hT i.1 i.2)
      _).sub ((jetCLM hp hb hS s hT j false).differentiable.pow 2)).sub
      ((jetCLM hp hb hS s hT j true).differentiable.pow 2)
  have hfun : (fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
      weightedRemainder hp hb hS s hT j φ v) = fun c =>
      integralCLM φ hφ hT (remainderPoly hp hb hS s hT j c) :=
    funext fun v => weightedRemainder_eq hp hb hS s hT φ hφ j v
  rw [hfun]
  exact ⟨fderiv ℝ _ c₀, (hd c₀).hasFDerivAt⟩

end

end NlsGge.InfiniteVolume.PositiveEnergy
