import LiebLiniger.FixedPeriod.Quantum.TransferMonodromyRegularity
import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientEntire
import Mathlib.Analysis.Complex.LocallyUniformLimit

 





set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- Real-linear evaluation of an actual dth field derivative at fixed real
vectors. The spectral scalar remains complex; no complex field derivative is
introduced. Actual operator-norm control earns uniform continuity. -/
private def transferRealDerivativeEvaluation (d : ℕ)
    (m : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ContinuousMultilinearMap ℝ
      (fun _ : Fin d => Lp ℂ 2 (volume : Measure (AddCircle L))) ℂ →L[ℝ] ℂ :=
  ({ toFun := fun A => A m
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
    ContinuousMultilinearMap ℝ
      (fun _ : Fin d => Lp ℂ 2 (volume : Measure (AddCircle L))) ℂ →ₗ[ℝ] ℂ).mkContinuous
      (∏ i, ‖m i‖) (fun A => by
        change ‖A m‖ ≤ (∏ i, ‖m i‖) * ‖A‖
        simpa only [mul_comm] using A.le_opNorm m)

/-- Q1-008's actual derivative convergence is restricted from a full physical
field ball to this fixed u, then evaluated continuously at the fixed real
vectors. The compact spectral set remains arbitrary. -/
theorem transferCenteredTrace_uniform_realDerivativeEvaluation
    (d : ℕ) (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (m : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L)))
    (K : Set ℂ) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N (ζ : ℂ) => ∑ r ∈ Finset.range N,
        (iteratedFDeriv ℝ d (transferSymbolCoefficient L ζ r) u) m)
      (fun ζ => (iteratedFDeriv ℝ d
        (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
          Matrix.trace (transferDysonCentered L ζ v (L / 2))) u) m)
      atTop K := by
  have h := (transferCenteredTrace_uniform_derivatives L d (norm_nonneg u) K hK).comp
    (fun ζ : ℂ => (ζ, u))
  have hKpre : K ⊆ (fun ζ : ℂ => (ζ, u)) ⁻¹'
      (K ×ˢ Metric.closedBall 0 ‖u‖) := by
    intro ζ hζ
    exact ⟨hζ, by simpa only [Metric.mem_closedBall, dist_zero_right] using le_rfl⟩
  have hs := h.mono hKpre
  have he := (transferRealDerivativeEvaluation L d m).uniformContinuous.comp_tendstoUniformlyOn hs
  change TendstoUniformlyOn
    (fun N (ζ : ℂ) =>
      (∑ r ∈ Finset.range N, iteratedFDeriv ℝ d (transferSymbolCoefficient L ζ r) u) m)
    (fun ζ => (iteratedFDeriv ℝ d
      (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        Matrix.trace (transferDysonCentered L ζ v (L / 2))) u) m)
    atTop K at he
  simpa only [sum_apply] using he

/-- Actual scalar trace partial sums converge locally uniformly on the whole
complex spectral plane, using actual d=0 derivative convergence. -/
theorem transferCenteredTrace_tendstoLocallyUniformlyOn
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    TendstoLocallyUniformlyOn
      (fun N (ζ : ℂ) => ∑ r ∈ Finset.range N, transferSymbolCoefficient L ζ r u)
      (fun ζ => Matrix.trace (transferDysonCentered L ζ u (L / 2))) atTop Set.univ := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
  intro K hKU hK
  simpa only [iteratedFDeriv_zero_apply] using
    transferCenteredTrace_uniform_realDerivativeEvaluation L 0 u Fin.elim0 K hK

/-- Entire spectral dependence of the SAME actual monodromy endpoint trace.
Only the spectral variable is complex-differentiated. -/
theorem differentiable_transferCenteredTrace_spectral
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Differentiable ℂ (fun ζ => Matrix.trace (transferDysonCentered L ζ u (L / 2))) := by
  have hd : DifferentiableOn ℂ
      (fun ζ => Matrix.trace (transferDysonCentered L ζ u (L / 2))) Set.univ :=
    (transferCenteredTrace_tendstoLocallyUniformlyOn L u).differentiableOn
      (Filter.Eventually.of_forall fun N =>
        (Differentiable.fun_sum (fun r _ =>
          differentiable_transferSymbolCoefficient_spectral L r u)).differentiableOn)
      isOpen_univ
  exact differentiableOn_univ.mp hd

/-- Genuine directional-derivative summation BEFORE any use of its tsum.
Evaluation of the convergent actual real derivative series yields a HasSum
whose value is the actual derivative of the centered endpoint trace. -/
theorem hasSum_transferCenteredTrace_realDirection (ζ : ℂ)
    (u h : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    HasSum (fun r : ℕ => (fderiv ℝ (transferSymbolCoefficient L ζ r) u) h)
      ((fderiv ℝ
        (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
          Matrix.trace (transferDysonCentered L ζ v (L / 2))) u) h) := by
  let E := transferRealDerivativeEvaluation L 1 (fun _ : Fin 1 => h)
  have hs := (summable_iteratedFDeriv_transferSymbolCoefficient L 1 ζ u).hasSum.mapL E
  have hv : (∑' r : ℕ, iteratedFDeriv ℝ 1 (transferSymbolCoefficient L ζ r) u) =
      iteratedFDeriv ℝ 1
        (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
          Matrix.trace (transferDysonCentered L ζ v (L / 2))) u := by
    have ht := congrFun (transferCenteredTrace_iteratedFDeriv L 1 ζ) u
    change iteratedFDeriv ℝ 1
      (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        Matrix.trace (transferDysonCentered L ζ v (L / 2))) u =
      ∑' r : ℕ, iteratedFDeriv ℝ 1 (transferSymbolCoefficient L ζ r) u at ht
    exact ht.symm
  rw [hv] at hs
  simpa only [E, transferRealDerivativeEvaluation, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, iteratedFDeriv_one_apply] using hs

/-- The actual real field derivative commutes with the FULL source coefficient
sum, including its vacuum term, with summability already proved above. -/
theorem transferCenteredTrace_realDirection_eq_tsum (ζ : ℂ)
    (u h : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (fderiv ℝ
      (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        Matrix.trace (transferDysonCentered L ζ v (L / 2))) u) h =
      ∑' r : ℕ, (fderiv ℝ (transferSymbolCoefficient L ζ r) u) h :=
  (hasSum_transferCenteredTrace_realDirection L ζ u h).tsum_eq.symm

/-- Fixed real-direction partial derivative sums converge locally uniformly
in the complex spectral variable; field direction h is fixed and arbitrary. -/
theorem transferCenteredTrace_realDirection_tendstoLocallyUniformlyOn
    (u h : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    TendstoLocallyUniformlyOn
      (fun N (ζ : ℂ) => ∑ r ∈ Finset.range N,
        (fderiv ℝ (transferSymbolCoefficient L ζ r) u) h)
      (fun ζ => (fderiv ℝ
        (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
          Matrix.trace (transferDysonCentered L ζ v (L / 2))) u) h)
      atTop Set.univ := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
  intro K hKU hK
  simpa only [iteratedFDeriv_one_apply] using
    transferCenteredTrace_uniform_realDerivativeEvaluation L 1 u (fun _ : Fin 1 => h) K hK

/-- The actual real field directional derivative is entire in the spectral
parameter. No complex derivative with respect to the physical field is used. -/
theorem differentiable_transferCenteredTrace_realDirection_spectral
    (u h : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Differentiable ℂ (fun ζ => (fderiv ℝ
      (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        Matrix.trace (transferDysonCentered L ζ v (L / 2))) u) h) := by
  have hd : DifferentiableOn ℂ (fun ζ => (fderiv ℝ
      (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        Matrix.trace (transferDysonCentered L ζ v (L / 2))) u) h) Set.univ :=
    (transferCenteredTrace_realDirection_tendstoLocallyUniformlyOn L u h).differentiableOn
      (Filter.Eventually.of_forall fun N =>
        (Differentiable.fun_sum (fun r _ =>
          differentiable_transferSymbolCoefficient_realDerivative_spectral L r u h)).differentiableOn)
      isOpen_univ
  exact differentiableOn_univ.mp hd

/-- Q1-025 whole actual-monodromy endpoint: transfer and its fixed real field
directional derivative are entire in zeta, and the real derivative commutes
with the full summable source coefficient expansion. All u/h, including zero,
are retained; the limit is the actual centered Volterra matrix trace. -/
theorem transferMonodromy_and_realDirection_entire
    (u h : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Differentiable ℂ (fun ζ => Matrix.trace (transferDysonCentered L ζ u (L / 2))) ∧
    Differentiable ℂ (fun ζ => (fderiv ℝ
      (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        Matrix.trace (transferDysonCentered L ζ v (L / 2))) u) h) ∧
    ∀ ζ : ℂ, (fderiv ℝ
      (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        Matrix.trace (transferDysonCentered L ζ v (L / 2))) u) h =
      ∑' r : ℕ, (fderiv ℝ (transferSymbolCoefficient L ζ r) u) h := by
  exact ⟨differentiable_transferCenteredTrace_spectral L u,
    differentiable_transferCenteredTrace_realDirection_spectral L u h,
    fun ζ => transferCenteredTrace_realDirection_eq_tsum L ζ u h⟩

end LiebLiniger.FixedPeriod.Quantum
