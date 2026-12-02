import LiebLiniger.FixedPeriod.Quantum.Q4001LpRealComplexInner

/-! Pullback of the actual Q4001 real Poisson bracket through a real-scaled
complex unitary. Both real Riesz gradients and both Fréchet derivatives are
transported; no bracket identity or target vanishing is assumed. -/
noncomputable section
open MeasureTheory
open scoped ClosedSubmodule
namespace LiebLiniger.FixedPeriod.Quantum

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]

/-- The actual real-linear map underlying real scaling of a complex unitary. -/
def q4001ScaledUnitary (r : ℝ) (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) :
    Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 ν :=
  (((r : ℂ) • U.toContinuousLinearEquiv.toContinuousLinearMap)).restrictScalars ℝ

private theorem q4001ScaledUnitary_apply (r : ℝ)
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (v : Lp ℂ 2 μ) :
    q4001ScaledUnitary μ ν r U v = r • U v := by
  change (r : ℂ) • U v = r • U v
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) r (U v)).symm

private theorem q4001ScaledUnitary_real_inner (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    (w : Lp ℂ 2 ν) (v : Lp ℂ 2 μ) :
    letI : Inner ℝ (Lp ℂ 2 μ) :=
      (ClosedSubmodule.instInnerProductSpaceReal : InnerProductSpace ℝ (Lp ℂ 2 μ)).toInner
    letI : Inner ℝ (Lp ℂ 2 ν) :=
      (ClosedSubmodule.instInnerProductSpaceReal : InnerProductSpace ℝ (Lp ℂ 2 ν)).toInner
    inner ℝ (U.symm w) v = inner ℝ w (U v) := by
  rw [ClosedSubmodule.inner_real_eq_re_inner, ClosedSubmodule.inner_real_eq_re_inner]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    congrArg Complex.re (U.inner_map_map (U.symm w) v).symm

private theorem q4001ScaledUnitary_real_inner_smul (r : ℝ)
    (w v : Lp ℂ 2 μ) :
    letI : Inner ℝ (Lp ℂ 2 μ) :=
      (ClosedSubmodule.instInnerProductSpaceReal : InnerProductSpace ℝ (Lp ℂ 2 μ)).toInner
    inner ℝ (r • w) v = r * inner ℝ w v := by
  exact real_inner_smul_left w v r

/-- Exact transport of both actual real Fréchet-Riesz gradients. -/
theorem q4001ScaledUnitary_gradients (r : ℝ)
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (g : Lp ℂ 2 ν → ℂ)
    (u : Lp ℂ 2 μ) (hg : DifferentiableAt ℝ g (q4001ScaledUnitary μ ν r U u)) :
    q4001RealGradientRe μ (fun v => g (q4001ScaledUnitary μ ν r U v)) u =
      r • U.symm (q4001RealGradientRe ν g (q4001ScaledUnitary μ ν r U u)) ∧
    q4001RealGradientIm μ (fun v => g (q4001ScaledUnitary μ ν r U v)) u =
      r • U.symm (q4001RealGradientIm ν g (q4001ScaledUnitary μ ν r U u)) := by
  have hchain := (hg.hasFDerivAt.comp u (q4001ScaledUnitary μ ν r U).hasFDerivAt).fderiv
  change fderiv ℝ (fun v => g (q4001ScaledUnitary μ ν r U v)) u =
    (fderiv ℝ g (q4001ScaledUnitary μ ν r U u)).comp (q4001ScaledUnitary μ ν r U) at hchain
  constructor
  · apply ext_inner_right ℝ
    intro v
    calc
      _ = (fderiv ℝ (fun z => g (q4001ScaledUnitary μ ν r U z)) u v).re := by
        simp only [q4001RealGradientRe, q4001_rieszRe_literal,
          InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
        rfl
      _ = r * (fderiv ℝ g (q4001ScaledUnitary μ ν r U u) (U v)).re := by
        rw [hchain, ContinuousLinearMap.comp_apply, q4001ScaledUnitary_apply μ ν r U v, map_smul]
        simp [RCLike.real_smul_eq_coe_mul]
      _ = _ := by
        rw [q4001ScaledUnitary_real_inner_smul μ r
          (U.symm (q4001RealGradientRe ν g (q4001ScaledUnitary μ ν r U u))) v,
          q4001ScaledUnitary_real_inner μ ν U
            (q4001RealGradientRe ν g (q4001ScaledUnitary μ ν r U u)) v]
        simp only [q4001RealGradientRe, q4001_rieszRe_literal,
          InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
        rfl
  · apply ext_inner_right ℝ
    intro v
    calc
      _ = (fderiv ℝ (fun z => g (q4001ScaledUnitary μ ν r U z)) u v).im := by
        simp only [q4001RealGradientIm, q4001_rieszIm_literal,
          InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
        rfl
      _ = r * (fderiv ℝ g (q4001ScaledUnitary μ ν r U u) (U v)).im := by
        rw [hchain, ContinuousLinearMap.comp_apply, q4001ScaledUnitary_apply μ ν r U v, map_smul]
        simp [RCLike.real_smul_eq_coe_mul]
      _ = _ := by
        rw [q4001ScaledUnitary_real_inner_smul μ r
          (U.symm (q4001RealGradientIm ν g (q4001ScaledUnitary μ ν r U u))) v,
          q4001ScaledUnitary_real_inner μ ν U
            (q4001RealGradientIm ν g (q4001ScaledUnitary μ ν r U u)) v]
        simp only [q4001RealGradientIm, q4001_rieszIm_literal,
          InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
        rfl

private theorem q4001ScaledUnitary_complex_gradient (r : ℝ)
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (w : Lp ℂ 2 ν) :
    q4001ScaledUnitary μ ν r U (Complex.I • (r • U.symm w)) =
      (r ^ 2 : ℝ) • (Complex.I • w) := by
  simp only [q4001ScaledUnitary_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
    map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, Complex.ofReal_pow]
  congr 1
  push_cast
  ring

/-- Exact pullback of the literal Q4001 canonical bracket. The only analytic
premises are actual differentiability of both functions at the mapped point. -/
theorem q4001CanonicalRealPoisson_scaledUnitary (r : ℝ)
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (f g : Lp ℂ 2 ν → ℂ)
    (u : Lp ℂ 2 μ)
    (hf : DifferentiableAt ℝ f (q4001ScaledUnitary μ ν r U u))
    (hg : DifferentiableAt ℝ g (q4001ScaledUnitary μ ν r U u)) :
    q4001CanonicalRealPoisson μ (fun v => f (q4001ScaledUnitary μ ν r U v))
        (fun v => g (q4001ScaledUnitary μ ν r U v)) u =
      ((r ^ 2 : ℝ) : ℂ) * q4001CanonicalRealPoisson ν f g (q4001ScaledUnitary μ ν r U u) := by
  have hchain := (hf.hasFDerivAt.comp u (q4001ScaledUnitary μ ν r U).hasFDerivAt).fderiv
  change fderiv ℝ (fun v => f (q4001ScaledUnitary μ ν r U v)) u =
    (fderiv ℝ f (q4001ScaledUnitary μ ν r U u)).comp (q4001ScaledUnitary μ ν r U) at hchain
  obtain ⟨hRe, hIm⟩ := q4001ScaledUnitary_gradients μ ν r U g u hg
  unfold q4001CanonicalRealPoisson
  rw [hRe, hIm, hchain]
  simp only [ContinuousLinearMap.comp_apply, q4001ScaledUnitary_complex_gradient,
    map_smul, RCLike.real_smul_eq_coe_mul]
  let a : ℂ := (fderiv ℝ f (q4001ScaledUnitary μ ν r U u))
    (Complex.I • q4001RealGradientRe ν g (q4001ScaledUnitary μ ν r U u))
  let b : ℂ := (fderiv ℝ f (q4001ScaledUnitary μ ν r U u))
    (Complex.I • q4001RealGradientIm ν g (q4001ScaledUnitary μ ν r U u))
  let c : ℂ := ((r ^ 2 : ℝ) : ℂ)
  change -(1 / 2 : ℂ) * (c * a + Complex.I * (c * b)) =
    c * (-(1 / 2 : ℂ) * (a + Complex.I * b))
  ring

/-- Physical positive-period scaling has the exact factor L. -/
theorem q4001CanonicalRealPoisson_sqrtPeriod (L : ℝ) (hL : 0 < L)
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (f g : Lp ℂ 2 ν → ℂ)
    (u : Lp ℂ 2 μ)
    (hf : DifferentiableAt ℝ f (q4001ScaledUnitary μ ν (Real.sqrt L) U u))
    (hg : DifferentiableAt ℝ g (q4001ScaledUnitary μ ν (Real.sqrt L) U u)) :
    q4001CanonicalRealPoisson μ (fun v => f (q4001ScaledUnitary μ ν (Real.sqrt L) U v))
        (fun v => g (q4001ScaledUnitary μ ν (Real.sqrt L) U v)) u =
      (L : ℂ) * q4001CanonicalRealPoisson ν f g (q4001ScaledUnitary μ ν (Real.sqrt L) U u) := by
  simpa only [Real.sq_sqrt hL.le] using
    q4001CanonicalRealPoisson_scaledUnitary μ ν (Real.sqrt L) U f g u hf hg

end LiebLiniger.FixedPeriod.Quantum
