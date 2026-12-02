/-
CONDITIONAL `LLFP-F0-006` (support-only, not rooted, no ledger credit): "Mass-normalize the period-scaled Birkhoff
coordinate map".  The provider node `LLFP-EXT-BIRKHOFF` stays OPEN; the only provider hypothesis here is
`hB : LLFPExtBirkhoffContract Φ`, and the proof uses only the fields BK1-BK4 (`hB.toCanonicalMap`: `analytic`,
`analytic_symm`, `mass`, `bracket_conj`, `bracket_zz`, `fderiv_zero`), never `hB.sobolev` (BK5) nor `hB.action`
(BK6).  Counting: CONDITIONAL-CLOSED on EXT-BIRKHOFF, separate from the 182 exact (see `F0006Conditional.NOTES.md`).

Source: `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.102-106, l.412 and the
atomic record `LLFP-F0-006`: for the source-compatible unit-period `Phi_1` define
`Phi_L(u)_n = L^(-1/2) Phi_1(L u(L .))_n` (`LLFPBirkhoffPeriodMap`, never assumed) and prove
`‖Phi_L(u)‖² = ‖u‖²_{L²(T_L)}`, real-analytic bijectivity with real-analytic inverse, the canonical brackets for the
period-`L` physical bracket `q4001CanonicalRealPoisson (volume : Measure (AddCircle L))`, and
`D Phi_L(0) h = periodReflectedFourier L h` (F0-020: minus the reflected ORTHONORMAL Fourier coefficient
`L^(-1/2) ∫_0^L h(x) exp(-2 pi i (-n) x / L) dx`, `PeriodFourierConvention.lean`).

Parents: `LLFP-EXT-BIRKHOFF` (hypothesis `hB`), `LLFP-F0-020` (EXACT: `period_reflected_fourier_scale`,
`period_fourier_convention`), `LLFP-F0-005` (listed prerequisite; its monodromy content is not used), and for the
bracket the EXACT `LLFP-F0-021` objects `periodPhysicalRescalingCLM`, `periodPhysicalNormalizedUnitary`,
`periodPhysicalRescaling_poisson_pullback`.  The new small lemmas flagged in `BirkhoffContract.CONSUMERS.md` are
`LLFPCond_aux_F6_poisson_real_smul` (real homogeneity of the bracket) and the identification of the scaled unitary
with `S_L` (which is already `periodPhysicalRescalingCLM_eq_sqrt_unitary` plus the pullback theorem).

Aux names `LLFPCond_aux_F6_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.BirkhoffContractConsumers
import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalPoissonPullback
import LiebLiniger.FixedPeriod.Quantum.PeriodFourierConvention

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ComplexConjugate ClosedSubmodule

local instance LLFPCond_aux_F6_probSpatial : IsProbabilityMeasure spatialMeasure := by
  unfold spatialMeasure; infer_instance

/-! ### Real homogeneity of the physical bracket -/

section Bracket

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

omit [SigmaFinite μ] in
private theorem LLFPCond_aux_F6_real_inner_smul (r : ℝ) (w v : Lp ℂ 2 μ) :
    letI : Inner ℝ (Lp ℂ 2 μ) :=
      (ClosedSubmodule.instInnerProductSpaceReal : InnerProductSpace ℝ (Lp ℂ 2 μ)).toInner
    inner ℝ (r • w) v = r * inner ℝ w v := by
  exact real_inner_smul_left w v r

omit [SigmaFinite μ] in
/-- Real homogeneity of the real Riesz gradient of the real part. -/
theorem LLFPCond_aux_F6_gradRe_real_smul (r : ℝ) (g : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ)
    (hg : DifferentiableAt ℝ g u) :
    q4001RealGradientRe μ (fun v => r • g v) u = r • q4001RealGradientRe μ g u := by
  have hd : fderiv ℝ (fun v => r • g v) u = r • fderiv ℝ g u := fderiv_const_smul hg r
  apply ext_inner_right ℝ
  intro v
  calc
    _ = (fderiv ℝ (fun v => r • g v) u v).re := by
      simp only [q4001RealGradientRe, q4001_rieszRe_literal,
        InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
      rfl
    _ = r * (fderiv ℝ g u v).re := by
      rw [hd]; simp
    _ = _ := by
      rw [LLFPCond_aux_F6_real_inner_smul μ r (q4001RealGradientRe μ g u) v]
      simp only [q4001RealGradientRe, q4001_rieszRe_literal,
        InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
      rfl

omit [SigmaFinite μ] in
/-- Real homogeneity of the real Riesz gradient of the imaginary part. -/
theorem LLFPCond_aux_F6_gradIm_real_smul (r : ℝ) (g : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ)
    (hg : DifferentiableAt ℝ g u) :
    q4001RealGradientIm μ (fun v => r • g v) u = r • q4001RealGradientIm μ g u := by
  have hd : fderiv ℝ (fun v => r • g v) u = r • fderiv ℝ g u := fderiv_const_smul hg r
  apply ext_inner_right ℝ
  intro v
  calc
    _ = (fderiv ℝ (fun v => r • g v) u v).im := by
      simp only [q4001RealGradientIm, q4001_rieszIm_literal,
        InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
      rfl
    _ = r * (fderiv ℝ g u v).im := by
      rw [hd]; simp
    _ = _ := by
      rw [LLFPCond_aux_F6_real_inner_smul μ r (q4001RealGradientIm μ g u) v]
      simp only [q4001RealGradientIm, q4001_rieszIm_literal,
        InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
      rfl

omit [SigmaFinite μ] in
/-- **New small lemma (real homogeneity of the bracket)**: `{r f, r g} = r² {f, g}` at every point where `f`
and `g` are differentiable, for a real `r`. -/
theorem LLFPCond_aux_F6_poisson_real_smul (r : ℝ) (f g : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ)
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    q4001CanonicalRealPoisson μ (fun v => r • f v) (fun v => r • g v) u =
      ((r ^ 2 : ℝ) : ℂ) * q4001CanonicalRealPoisson μ f g u := by
  have hRe := LLFPCond_aux_F6_gradRe_real_smul μ r g u hg
  have hIm := LLFPCond_aux_F6_gradIm_real_smul μ r g u hg
  have hd : fderiv ℝ (fun v => r • f v) u = r • fderiv ℝ f u := fderiv_const_smul hf r
  have e1 : ∀ w : Lp ℂ 2 μ, fderiv ℝ f u (Complex.I • r • w) = (r : ℂ) * fderiv ℝ f u (Complex.I • w) := by
    intro w
    rw [smul_comm, map_smul, Complex.real_smul]
  unfold q4001CanonicalRealPoisson
  rw [hRe, hIm, hd]
  simp only [smul_apply, e1, Complex.real_smul]
  push_cast
  ring

end Bracket

/-! ### Elementary transport lemmas -/

section Transport

variable (L : ℝ) [Fact (0 < L)]

/-- `S_L`, the scaled unitary `q = L u(L .)` of F0-021. -/
abbrev LLFPCond_aux_F6_S : Lp ℂ 2 (volume : Measure (AddCircle L)) →L[ℂ] PhysicalL2 :=
  periodPhysicalRescalingCLM L

/-- The mass-normalizing factor `c = L^(-1/2)`. -/
abbrev LLFPCond_aux_F6_c : ℝ := (Real.sqrt L)⁻¹

theorem LLFPCond_aux_F6_sqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr Fact.out

theorem LLFPCond_aux_F6_c_mul_sqrt : (LLFPCond_aux_F6_c L : ℂ) * (Real.sqrt L : ℂ) = 1 := by
  have h : (Real.sqrt L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (LLFPCond_aux_F6_sqrt_pos L).ne'
  simp only [LLFPCond_aux_F6_c, Complex.ofReal_inv]
  exact inv_mul_cancel₀ h

theorem LLFPCond_aux_F6_sqrt_mul_c : (Real.sqrt L : ℂ) * (LLFPCond_aux_F6_c L : ℂ) = 1 := by
  rw [mul_comm]; exact LLFPCond_aux_F6_c_mul_sqrt L

theorem LLFPCond_aux_F6_c_sq_mul : L * (LLFPCond_aux_F6_c L) ^ 2 = 1 := by
  have h : Real.sqrt L ≠ 0 := (LLFPCond_aux_F6_sqrt_pos L).ne'
  have h2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt (Fact.out : 0 < L).le
  simp only [LLFPCond_aux_F6_c]
  rw [inv_pow, h2]
  exact mul_inv_cancel₀ (Fact.out : 0 < L).ne'

/-- The period transport, unfolded. -/
theorem LLFPCond_aux_F6_map_apply (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (u : LLFPPeriodPhysicalL2 L) :
    LLFPBirkhoffPeriodMap L Φ u = (LLFPCond_aux_F6_c L : ℂ) • Φ (LLFPCond_aux_F6_S L u) := rfl

/-- `S_L = √L · U` for the normalized unitary `U` (F0-021). -/
theorem LLFPCond_aux_F6_S_eq (u : LLFPPeriodPhysicalL2 L) :
    LLFPCond_aux_F6_S L u = (Real.sqrt L : ℂ) • periodPhysicalNormalizedUnitary L u :=
  periodPhysicalRescalingCLM_eq_sqrt_unitary L u

/-- `‖S_L u‖ = √L ‖u‖`. -/
theorem LLFPCond_aux_F6_S_norm (u : LLFPPeriodPhysicalL2 L) :
    ‖LLFPCond_aux_F6_S L u‖ = Real.sqrt L * ‖u‖ := by
  rw [LLFPCond_aux_F6_S_eq, norm_smul, LinearIsometryEquiv.norm_map, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L)]

/-- The coordinate functional `z ↦ z_j` on `ell^2(Z; C)` as a continuous linear map. -/
def LLFPCond_aux_F6_coord (j : ℤ) : LLFPBirkhoffCoordinates →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun z => (z : ℤ → ℂ) j
      map_add' := fun z w => by simp
      map_smul' := fun a z => by simp }
    1 (fun z => by
      rw [one_mul]
      exact lp.norm_apply_le_norm (p := (2 : ENNReal)) (by norm_num) z j)

theorem LLFPCond_aux_F6_coord_apply (j : ℤ) (z : LLFPBirkhoffCoordinates) :
    LLFPCond_aux_F6_coord j z = (z : ℤ → ℂ) j := rfl

/-- Coordinates of a differentiable map into `ell^2` are real differentiable. -/
theorem LLFPCond_aux_F6_coord_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → LLFPBirkhoffCoordinates) (x : E) (hF : DifferentiableAt ℝ F x) (j : ℤ) :
    DifferentiableAt ℝ (fun v => (F v : ℤ → ℂ) j) x :=
  (((LLFPCond_aux_F6_coord j).restrictScalars ℝ).differentiableAt).comp x hF

/-- The `j`-th Birkhoff coordinate function `u ↦ Phi(u)_j` on the unit-period carrier. -/
def LLFPCond_aux_F6_coordFun (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (j : ℤ) : PhysicalL2 → ℂ :=
  fun w => (Φ w : ℤ → ℂ) j

/-- The conjugated coordinate function `u ↦ conj Phi(u)_k`. -/
def LLFPCond_aux_F6_coordConjFun (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (k : ℤ) : PhysicalL2 → ℂ :=
  fun w => starRingEnd ℂ ((Φ w : ℤ → ℂ) k)

end Transport

/-! ### The six fields, from BK1-BK4 only -/

section Fields

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- Field `mass`: `‖Phi_L u‖ = ‖u‖` (uses BK2 `mass` at `S_L u`). -/
theorem LLFPCond_aux_F6_mass (h : LLFPBirkhoffCanonicalMap Φ) (u : LLFPPeriodPhysicalL2 L) :
    ‖LLFPBirkhoffPeriodMap L Φ u‖ = ‖u‖ := by
  rw [LLFPCond_aux_F6_map_apply, norm_smul, h.mass, LLFPCond_aux_F6_S_norm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg L))]
  have h0 := (LLFPCond_aux_F6_sqrt_pos L).ne'
  have h1 : LLFPCond_aux_F6_c L * Real.sqrt L = 1 := inv_mul_cancel₀ h0
  rw [← mul_assoc, h1, one_mul]

/-- Field `analytic`: `Phi_L = (c .) ∘ Phi ∘ S_L` is real-analytic (uses BK1 `analytic`). -/
theorem LLFPCond_aux_F6_analytic (h : LLFPBirkhoffCanonicalMap Φ) :
    AnalyticOnNhd ℝ (LLFPBirkhoffPeriodMap L Φ) Set.univ := by
  let S' : LLFPPeriodPhysicalL2 L →L[ℝ] PhysicalL2 := (LLFPCond_aux_F6_S L).restrictScalars ℝ
  let A : LLFPBirkhoffCoordinates →L[ℝ] LLFPBirkhoffCoordinates :=
    ((LLFPCond_aux_F6_c L : ℂ) • ContinuousLinearMap.id ℂ LLFPBirkhoffCoordinates).restrictScalars ℝ
  have h1 : AnalyticOnNhd ℝ (⇑Φ ∘ ⇑S') Set.univ :=
    h.analytic.comp (ContinuousLinearMap.analyticOnNhd S' _) (Set.mapsTo_univ _ _)
  have h2 : AnalyticOnNhd ℝ (⇑A ∘ (⇑Φ ∘ ⇑S')) Set.univ :=
    (ContinuousLinearMap.analyticOnNhd A _).comp h1 (Set.mapsTo_univ _ _)
  exact h2

/-- The candidate analytic inverse `Psi = U⁻¹ ∘ (c .) ∘ Phi⁻¹ ∘ (√L .)`, `U` the normalized unitary. -/
def LLFPCond_aux_F6_inv (y : LLFPBirkhoffCoordinates) : LLFPPeriodPhysicalL2 L :=
  (periodPhysicalNormalizedUnitary L).symm
    ((LLFPCond_aux_F6_c L : ℂ) • Φ.symm ((Real.sqrt L : ℂ) • y))

theorem LLFPCond_aux_F6_left_inv (u : LLFPPeriodPhysicalL2 L) :
    LLFPCond_aux_F6_inv L Φ (LLFPBirkhoffPeriodMap L Φ u) = u := by
  rw [LLFPCond_aux_F6_map_apply]
  unfold LLFPCond_aux_F6_inv
  rw [smul_smul, LLFPCond_aux_F6_sqrt_mul_c, one_smul, Equiv.symm_apply_apply,
    LLFPCond_aux_F6_S_eq, smul_smul, LLFPCond_aux_F6_c_mul_sqrt, one_smul,
    LinearIsometryEquiv.symm_apply_apply]

theorem LLFPCond_aux_F6_right_inv (y : LLFPBirkhoffCoordinates) :
    LLFPBirkhoffPeriodMap L Φ (LLFPCond_aux_F6_inv L Φ y) = y := by
  rw [LLFPCond_aux_F6_map_apply]
  unfold LLFPCond_aux_F6_inv
  rw [LLFPCond_aux_F6_S_eq, LinearIsometryEquiv.apply_symm_apply, smul_smul,
    LLFPCond_aux_F6_sqrt_mul_c, one_smul, Equiv.apply_symm_apply, smul_smul,
    LLFPCond_aux_F6_c_mul_sqrt, one_smul]

/-- Field `exists_analytic_inverse` (uses BK1 `analytic_symm`). -/
theorem LLFPCond_aux_F6_inv_analytic (h : LLFPBirkhoffCanonicalMap Φ) :
    AnalyticOnNhd ℝ (LLFPCond_aux_F6_inv L Φ) Set.univ := by
  let A1 : LLFPBirkhoffCoordinates →L[ℝ] LLFPBirkhoffCoordinates :=
    ((Real.sqrt L : ℂ) • ContinuousLinearMap.id ℂ LLFPBirkhoffCoordinates).restrictScalars ℝ
  let A2 : PhysicalL2 →L[ℝ] LLFPPeriodPhysicalL2 L :=
    (((periodPhysicalNormalizedUnitary L).symm.toContinuousLinearEquiv :
        PhysicalL2 →L[ℂ] LLFPPeriodPhysicalL2 L).comp
      ((LLFPCond_aux_F6_c L : ℂ) • ContinuousLinearMap.id ℂ PhysicalL2)).restrictScalars ℝ
  have h1 : AnalyticOnNhd ℝ (⇑Φ.symm ∘ ⇑A1) Set.univ :=
    h.analytic_symm.comp (ContinuousLinearMap.analyticOnNhd A1 _) (Set.mapsTo_univ _ _)
  have h2 : AnalyticOnNhd ℝ (⇑A2 ∘ (⇑Φ.symm ∘ ⇑A1)) Set.univ :=
    (ContinuousLinearMap.analyticOnNhd A2 _).comp h1 (Set.mapsTo_univ _ _)
  exact h2

/-- Field `fderiv_zero` (uses BK1 `analytic` for differentiability at `S_L 0 = 0`, and BK4 `fderiv_zero`;
F0-020 `period_reflected_fourier_scale` converts the unit-period coefficient of `q = S_L h`). -/
theorem LLFPCond_aux_F6_fderiv_zero (h : LLFPBirkhoffCanonicalMap Φ) (x : LLFPPeriodPhysicalL2 L)
    (n : ℤ) :
    (fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) 0 x : ℤ → ℂ) n = periodReflectedFourier L x n := by
  let S' : LLFPPeriodPhysicalL2 L →L[ℝ] PhysicalL2 := (LLFPCond_aux_F6_S L).restrictScalars ℝ
  let A : LLFPBirkhoffCoordinates →L[ℝ] LLFPBirkhoffCoordinates :=
    ((LLFPCond_aux_F6_c L : ℂ) • ContinuousLinearMap.id ℂ LLFPBirkhoffCoordinates).restrictScalars ℝ
  have hS0 : S' 0 = 0 := map_zero S'
  have hΦd : DifferentiableAt ℝ (⇑Φ) (S' 0) := (h.analytic _ trivial).differentiableAt
  have h1 : HasFDerivAt (⇑Φ ∘ ⇑S') ((fderiv ℝ (⇑Φ) (S' 0)).comp S') 0 :=
    hΦd.hasFDerivAt.comp 0 S'.hasFDerivAt
  have h2 : HasFDerivAt (⇑A ∘ (⇑Φ ∘ ⇑S')) (A.comp ((fderiv ℝ (⇑Φ) (S' 0)).comp S')) 0 :=
    (A.hasFDerivAt (x := (⇑Φ ∘ ⇑S') 0)).comp 0 h1
  have h3 : fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) 0 = A.comp ((fderiv ℝ (⇑Φ) (S' 0)).comp S') :=
    h2.fderiv
  rw [h3]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hS0, h.fderiv_zero]
  change ((LLFPCond_aux_F6_c L : ℂ) • reflectedFourierL2 (LLFPCond_aux_F6_S L x) :
    LLFPBirkhoffCoordinates) n = _
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, reflectedFourierL2_apply,
    periodPhysicalRescalingCLM_apply, ← period_reflected_fourier_scale L x n]
  simp only [LLFPCond_aux_F6_c, Complex.ofReal_inv]
  exact (div_eq_inv_mul _ _).symm

/-- Field `bracket_conj` (uses BK1 `analytic` for differentiability of the coordinates at `S_L u` and BK3a
`bracket_conj` at `S_L u`; F0-021 `periodPhysicalRescaling_poisson_pullback` gives the factor `L`, and
`LLFPCond_aux_F6_poisson_real_smul` the factor `c² = 1/L`). -/
theorem LLFPCond_aux_F6_bracket_conj (h : LLFPBirkhoffCanonicalMap Φ) (u : LLFPPeriodPhysicalL2 L)
    (j k : ℤ) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (fun v : LLFPPeriodPhysicalL2 L => (LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) j)
        (fun v : LLFPPeriodPhysicalL2 L => starRingEnd ℂ ((LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) k)) u =
      if j = k then -Complex.I else 0 := by
  have hΦd : DifferentiableAt ℝ (⇑Φ) (LLFPCond_aux_F6_S L u) := (h.analytic _ trivial).differentiableAt
  have hf0 : DifferentiableAt ℝ (LLFPCond_aux_F6_coordFun Φ j) (LLFPCond_aux_F6_S L u) :=
    LLFPCond_aux_F6_coord_differentiableAt (⇑Φ) _ hΦd j
  have hg0 : DifferentiableAt ℝ (LLFPCond_aux_F6_coordConjFun Φ k) (LLFPCond_aux_F6_S L u) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp _
      (LLFPCond_aux_F6_coord_differentiableAt (⇑Φ) _ hΦd k)
  have hf : DifferentiableAt ℝ (fun w => LLFPCond_aux_F6_c L • LLFPCond_aux_F6_coordFun Φ j w)
      (periodPhysicalRescalingCLM L u) := hf0.const_smul (LLFPCond_aux_F6_c L)
  have hg : DifferentiableAt ℝ (fun w => LLFPCond_aux_F6_c L • LLFPCond_aux_F6_coordConjFun Φ k w)
      (periodPhysicalRescalingCLM L u) := hg0.const_smul (LLFPCond_aux_F6_c L)
  have key := periodPhysicalRescaling_poisson_pullback L
    (fun w => LLFPCond_aux_F6_c L • LLFPCond_aux_F6_coordFun Φ j w)
    (fun w => LLFPCond_aux_F6_c L • LLFPCond_aux_F6_coordConjFun Φ k w) u hf hg
  have hom := LLFPCond_aux_F6_poisson_real_smul spatialMeasure (LLFPCond_aux_F6_c L)
    (LLFPCond_aux_F6_coordFun Φ j) (LLFPCond_aux_F6_coordConjFun Φ k) (LLFPCond_aux_F6_S L u) hf0 hg0
  have hb : q4001CanonicalRealPoisson spatialMeasure (LLFPCond_aux_F6_coordFun Φ j)
      (LLFPCond_aux_F6_coordConjFun Φ k) (LLFPCond_aux_F6_S L u) =
      if j = k then -Complex.I else 0 := h.bracket_conj (LLFPCond_aux_F6_S L u) j k
  have e1 : (fun v : LLFPPeriodPhysicalL2 L => (LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) j) =
      fun v => LLFPCond_aux_F6_c L • LLFPCond_aux_F6_coordFun Φ j (periodPhysicalRescalingCLM L v) := by
    funext v
    simp only [LLFPCond_aux_F6_map_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      LLFPCond_aux_F6_coordFun, Complex.real_smul]
  have e2 : (fun v : LLFPPeriodPhysicalL2 L =>
      starRingEnd ℂ ((LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) k)) =
      fun v => LLFPCond_aux_F6_c L • LLFPCond_aux_F6_coordConjFun Φ k (periodPhysicalRescalingCLM L v) := by
    funext v
    simp only [LLFPCond_aux_F6_map_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      LLFPCond_aux_F6_coordConjFun, Complex.real_smul, map_mul, Complex.conj_ofReal]
  have hc : (L : ℂ) * (((LLFPCond_aux_F6_c L ^ 2 : ℝ)) : ℂ) = 1 := by
    exact_mod_cast LLFPCond_aux_F6_c_sq_mul L
  rw [e1, e2, key, hom, hb, ← mul_assoc, hc, one_mul]

/-- Field `bracket_zz` (BK3b `bracket_zz`; same mechanism as `bracket_conj`). -/
theorem LLFPCond_aux_F6_bracket_zz (h : LLFPBirkhoffCanonicalMap Φ) (u : LLFPPeriodPhysicalL2 L)
    (j k : ℤ) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (fun v : LLFPPeriodPhysicalL2 L => (LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) j)
        (fun v : LLFPPeriodPhysicalL2 L => (LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) k) u = 0 := by
  have hΦd : DifferentiableAt ℝ (⇑Φ) (LLFPCond_aux_F6_S L u) := (h.analytic _ trivial).differentiableAt
  have hf0 : DifferentiableAt ℝ (LLFPCond_aux_F6_coordFun Φ j) (LLFPCond_aux_F6_S L u) :=
    LLFPCond_aux_F6_coord_differentiableAt (⇑Φ) _ hΦd j
  have hg0 : DifferentiableAt ℝ (LLFPCond_aux_F6_coordFun Φ k) (LLFPCond_aux_F6_S L u) :=
    LLFPCond_aux_F6_coord_differentiableAt (⇑Φ) _ hΦd k
  have hf : DifferentiableAt ℝ (fun w => LLFPCond_aux_F6_c L • LLFPCond_aux_F6_coordFun Φ j w)
      (periodPhysicalRescalingCLM L u) := hf0.const_smul (LLFPCond_aux_F6_c L)
  have hg : DifferentiableAt ℝ (fun w => LLFPCond_aux_F6_c L • LLFPCond_aux_F6_coordFun Φ k w)
      (periodPhysicalRescalingCLM L u) := hg0.const_smul (LLFPCond_aux_F6_c L)
  have key := periodPhysicalRescaling_poisson_pullback L
    (fun w => LLFPCond_aux_F6_c L • LLFPCond_aux_F6_coordFun Φ j w)
    (fun w => LLFPCond_aux_F6_c L • LLFPCond_aux_F6_coordFun Φ k w) u hf hg
  have hom := LLFPCond_aux_F6_poisson_real_smul spatialMeasure (LLFPCond_aux_F6_c L)
    (LLFPCond_aux_F6_coordFun Φ j) (LLFPCond_aux_F6_coordFun Φ k) (LLFPCond_aux_F6_S L u) hf0 hg0
  have hb : q4001CanonicalRealPoisson spatialMeasure (LLFPCond_aux_F6_coordFun Φ j)
      (LLFPCond_aux_F6_coordFun Φ k) (LLFPCond_aux_F6_S L u) = 0 :=
    h.bracket_zz (LLFPCond_aux_F6_S L u) j k
  have e : ∀ i : ℤ, (fun v : LLFPPeriodPhysicalL2 L => (LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) i) =
      fun v => LLFPCond_aux_F6_c L • LLFPCond_aux_F6_coordFun Φ i (periodPhysicalRescalingCLM L v) := by
    intro i
    funext v
    simp only [LLFPCond_aux_F6_map_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      LLFPCond_aux_F6_coordFun, Complex.real_smul]
  rw [e j, e k, key, hom, hb, mul_zero, mul_zero]

end Fields

/-! ### The conditional theorem -/

/-- The part of `LLFP-F0-006` provable from the canonical-map part BK1-BK4 alone. -/
theorem LLFPF0006Conditional_of_canonicalMap (L : ℝ) [Fact (0 < L)]
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (h : LLFPBirkhoffCanonicalMap Φ) :
    LLFPPeriodBirkhoffNormalization L (LLFPBirkhoffPeriodMap L Φ) where
  mass := LLFPCond_aux_F6_mass L Φ h
  analytic := LLFPCond_aux_F6_analytic L Φ h
  exists_analytic_inverse :=
    ⟨LLFPCond_aux_F6_inv L Φ, LLFPCond_aux_F6_left_inv L Φ, LLFPCond_aux_F6_right_inv L Φ,
      LLFPCond_aux_F6_inv_analytic L Φ h⟩
  bracket_conj := LLFPCond_aux_F6_bracket_conj L Φ h
  bracket_zz := LLFPCond_aux_F6_bracket_zz L Φ h
  fderiv_zero := LLFPCond_aux_F6_fderiv_zero L Φ h

/-- **`LLFP-F0-006`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`**: for every `L > 0` and every unit-period map `Phi`
satisfying the shared contract, the mass-normalized period-scaled map
`Phi_L(u) = L^(-1/2) Phi(L u(L .))` (`LLFPBirkhoffPeriodMap`) has the period-`L` normalization:
mass identity, real-analytic bijection with real-analytic inverse, canonical brackets for the period-`L`
physical bracket, and derivative at zero the reflected orthonormal Fourier coefficient
(`periodReflectedFourier`, F0-020).  The proof uses only `hB.toCanonicalMap` (BK1-BK4). -/
theorem LLFPF0006Conditional_normalization (L : ℝ) [Fact (0 < L)]
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (hB : LLFPExtBirkhoffContract Φ) :
    LLFPPeriodBirkhoffNormalization L (LLFPBirkhoffPeriodMap L Φ) :=
  LLFPF0006Conditional_of_canonicalMap L Φ hB.toCanonicalMap

/-- The plan statement `LLFPF0006ConditionalStatement` of `BirkhoffContractConsumers.lean`, proved. -/
theorem LLFPF0006Conditional_statement (L : ℝ) [Fact (0 < L)] : LLFPF0006ConditionalStatement L :=
  fun Φ hB => LLFPF0006Conditional_normalization L Φ hB

/-! ### The explicit orthonormal-coefficient form of the derivative at zero -/

/-- **F0-020 bridge, explicit integral form** (source record F0-006: "minus the reflected orthonormal Fourier
coefficient `L^(-1/2) ∫_0^L u(x) exp(-2 pi i (-n) x / L) dx`"): the object `periodReflectedFourier L h n` that the
field `fderiv_zero` uses equals that integral, `h` any representative of the `L^2(T_L)` class on `[0, L]`.
No Birkhoff hypothesis. -/
theorem LLFPF0006Conditional_periodReflectedFourier_integral (L : ℝ) [Fact (0 < L)]
    (h : LLFPPeriodPhysicalL2 L) (n : ℤ) :
    periodReflectedFourier L h n =
      -((Real.sqrt L : ℂ)⁻¹ * ∫ x in (0 : ℝ)..L,
        Complex.exp (-2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * x / L) * h (x : AddCircle L)) := by
  have h1 := fourierCoeff_eq_intervalIntegral (T := L) (⇑h) (-n) 0
  have hint : ∫ x in (0 : ℝ)..0 + L, @fourier L (-(-n)) (x : AddCircle L) • h (x : AddCircle L) =
      ∫ x in (0 : ℝ)..L,
        Complex.exp (-2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * x / L) * h (x : AddCircle L) := by
    rw [zero_add]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [fourier_coe_apply, smul_eq_mul]
    congr 2
    push_cast
    ring
  have hL : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fact.out : 0 < L).ne'
  have hr : (Real.sqrt L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (LLFPCond_aux_F6_sqrt_pos L).ne'
  have hroot : (Real.sqrt L : ℂ) ^ 2 = (L : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Fact.out : 0 < L).le
  unfold periodReflectedFourier periodFourierCoefficient
  rw [h1, hint, Complex.real_smul]
  push_cast
  rw [← hroot]
  field_simp

/-- The derivative at zero, with the explicit integral: the `n`-th coordinate of `D Phi_L(0) h` is
`- L^(-1/2) ∫_0^L h(x) exp(-2 pi i (-n) x / L) dx`.  BK1-BK4 only. -/
theorem LLFPF0006Conditional_fderiv_zero_integral (L : ℝ) [Fact (0 < L)]
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (hB : LLFPExtBirkhoffContract Φ)
    (h : LLFPPeriodPhysicalL2 L) (n : ℤ) :
    (fderiv ℝ (LLFPBirkhoffPeriodMap L Φ) 0 h : ℤ → ℂ) n =
      -((Real.sqrt L : ℂ)⁻¹ * ∫ x in (0 : ℝ)..L,
        Complex.exp (-2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * x / L) * h (x : AddCircle L)) := by
  rw [(LLFPF0006Conditional_normalization L Φ hB).fderiv_zero h n,
    LLFPF0006Conditional_periodReflectedFourier_integral]

end LiebLiniger.FixedPeriod.Conditional
