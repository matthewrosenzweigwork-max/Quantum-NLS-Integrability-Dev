import LiebLiniger.FixedPeriod.Conditional.Nls004G15a
import Mathlib.Analysis.Normed.Ring.Units

/-!
G15b: local inverse stability and convergent finite-section solutions.
C and all eventual indices are chosen after the individual x.
The Newton argument reuses the verified W09 abstract theorem, freezing DT(x).
This solves the equivalent full-space equation y + P_N K(y) = P_N T(x);
projection of that equation forces P_N y = y. Thus it gives exactly the
requested branch. The separate two-sided result retains the displayed A_N at P_N x.
This local proof-route equivalence requires independent review; support only.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Birkhoff Filter Topology
variable {lo up : ℝ}

private instance geomOperatorGroup (b : ℝ) (d : BoundedCoefficients lo up) (r s : ℝ) :
    NormedAddCommGroup (GeomE b d r →L[ℝ] GeomE b d s) := by
  exact ContinuousLinearMap.toNormedAddCommGroup
private instance geomOperatorRing (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    NormedRing (GeomE b d s →L[ℝ] GeomE b d s) := by
  exact ContinuousLinearMap.toNormedRing
private instance geomOperatorSpace (b : ℝ) (d : BoundedCoefficients lo up) (r s : ℝ) :
    NormedSpace ℝ (GeomE b d r →L[ℝ] GeomE b d s) := by
  exact ContinuousLinearMap.toNormedSpace
private instance geomSubmoduleGroup (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (R : Submodule ℝ (GeomE b d s)) : AddCommGroup R := by
  exact Submodule.addCommGroup R


private instance geomOperatorComplete (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    CompleteSpace (GeomE b d s →L[ℝ] GeomE b d s) := by
  exact ContinuousLinearMap.instCompleteSpace

/-- The actual real derivative of T-Id, with the operator carrier explicit. -/
def geomDerivative (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) : GeomE b d s →L[ℝ] GeomE b d s :=
  fderiv ℝ (geomKE b hb d s) x

theorem geomDerivative_eq_fderiv (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) :
    geomDerivative b hb d s x = fderiv ℝ (geomKE b hb d s) x := rfl

private theorem geomKE_continuous_fderiv (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) :
    Continuous (geomDerivative b hb d s) := by
  have hc : ContDiff ℝ 1 (geomKE b hb d s) :=
    contDiff_iff_contDiffAt.mpr (fun x => (analytic_geomKE b hb d s x trivial).contDiffAt)
  exact hc.continuous_fderiv one_ne_zero

/-- The full derivative is an equivalence, from the same analytic inverse in G12. -/
theorem geom_exists_equiv_DT (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) :
    ∃ e : GeomE b d s ≃L[ℝ] GeomE b d s,
      (e : GeomE b d s →L[ℝ] GeomE b d s) = 1 + geomDerivative b hb d s x := by
  set H := geomWeightedHomeo b hb d s with hH
  have hTfun : (H : GeomE b d s → GeomE b d s) = fun y => y + geomKE b hb d s y :=
    funext (geomWeightedHomeo_eq_add b hb d s)
  have hT : ∀ y, HasFDerivAt (H : GeomE b d s → GeomE b d s)
      (1 + geomDerivative b hb d s y) y := by
    intro y
    rw [hTfun]
    exact (hasFDerivAt_id y).add ((analytic_geomKE b hb d s y trivial).differentiableAt).hasFDerivAt
  have hS : ∀ y, HasFDerivAt (H.symm : GeomE b d s → GeomE b d s)
      (fderiv ℝ (H.symm : GeomE b d s → GeomE b d s) y) y := fun y =>
    ((analytic_geomWeightedHomeo_symm b hb d s y trivial).differentiableAt).hasFDerivAt
  let g : GeomE b d s →L[ℝ] GeomE b d s :=
    fderiv ℝ (H.symm : GeomE b d s → GeomE b d s) (H x)
  have hSx : H.symm (H x) = x := H.symm_apply_apply x
  have h1 : HasFDerivAt ((H.symm : GeomE b d s → GeomE b d s) ∘ (H : GeomE b d s → GeomE b d s))
      (g.comp (1 + geomDerivative b hb d s x)) x :=
    (hS (H x)).comp x (hT x)
  have h1' : (H.symm : GeomE b d s → GeomE b d s) ∘ (H : GeomE b d s → GeomE b d s) = id :=
    funext H.symm_apply_apply
  rw [h1'] at h1
  have hl : g.comp (1 + geomDerivative b hb d s x) = ContinuousLinearMap.id ℝ _ :=
    h1.unique (hasFDerivAt_id x)
  have h2 : HasFDerivAt ((H : GeomE b d s → GeomE b d s) ∘ (H.symm : GeomE b d s → GeomE b d s))
      ((1 + geomDerivative b hb d s x).comp g) (H x) := by
    have hT' : HasFDerivAt (H : GeomE b d s → GeomE b d s)
        (1 + geomDerivative b hb d s x) (H.symm (H x)) := by rw [hSx]; exact hT x
    exact hT'.comp (H x) (hS (H x))
  have h2' : (H : GeomE b d s → GeomE b d s) ∘ (H.symm : GeomE b d s → GeomE b d s) = id :=
    funext H.apply_symm_apply
  rw [h2'] at h2
  have hr : (1 + geomDerivative b hb d s x).comp g = ContinuousLinearMap.id ℝ _ :=
    h2.unique (hasFDerivAt_id _)
  exact ⟨ContinuousLinearEquiv.equivOfInverse (1 + geomDerivative b hb d s x) g
    (fun v => by simpa using congrArg (fun L => L v) hl)
    (fun v => by simpa using congrArg (fun L => L v) hr), rfl⟩


/-- The literal finite-section derivative on E_s, including the identity on its complement. -/
def geomFiniteDerivative (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) (N : ℕ) : GeomE b d s →L[ℝ] GeomE b d s :=
  1 + (geomProjection b d s N).comp
    ((geomDerivative b hb d s (geomProjection b d s N x)).comp (geomProjection b d s N))

theorem geomFiniteDerivative_tendsto (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (x : GeomE b d s) :
    Tendsto (geomFiniteDerivative b hb d s x) atTop (𝓝 (1 + geomDerivative b hb d s x)) := by
  let P : ℕ → GeomE b d s →L[ℝ] GeomE b d s := geomProjection b d s
  let D : GeomE b d s → (GeomE b d s →L[ℝ] GeomE b d s) := geomDerivative b hb d s
  have hd : Tendsto (fun N => ‖D (P N x) - D x‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (((geomKE_continuous_fderiv b hb d s).tendsto x).comp (geomProjection_tendsto b d s x))
  have herr : Tendsto (fun N => (P N).comp ((D (P N x) - D x).comp (P N))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hd
    have hp := geomProjection_opNorm_le b d s N
    have h1 := ContinuousLinearMap.opNorm_comp_le (P N) ((D (P N x) - D x).comp (P N))
    have h2 := ContinuousLinearMap.opNorm_comp_le (D (P N x) - D x) (P N)
    have h3 := mul_le_mul_of_nonneg_left hp (norm_nonneg (D (P N x) - D x))
    have h4 := mul_le_mul_of_nonneg_right hp (norm_nonneg ((D (P N x) - D x).comp (P N)))
    rw [mul_one] at h3
    rw [one_mul] at h4
    exact (h1.trans h4).trans (h2.trans h3)
  have hfixed : Tendsto (fun N => (P N).comp ((D x).comp (P N))) atTop (𝓝 (D x)) :=
    geomKE_compression_tendsto b hb d s x
  have hsum := herr.add hfixed
  have hcomp : Tendsto (fun N => (P N).comp ((D (P N x)).comp (P N))) atTop (𝓝 (D x)) := by
    have hnorm : Tendsto (fun N => (P N).comp ((D (P N x) - D x).comp (P N)) +
        (P N).comp ((D x).comp (P N))) atTop (𝓝 (D x)) := by
      simpa only [zero_add] using hsum
    apply hnorm.congr
    intro N
    apply ContinuousLinearMap.ext
    intro y
    change P N (D (P N x) (P N y) - D x (P N y)) + P N (D x (P N y)) =
      P N (D (P N x) (P N y))
    rw [map_sub]
    abel
  exact tendsto_const_nhds.add hcomp

/-- The inverse is `Ring.inverse`, the actual inverse on the asserted eventual units. -/
theorem geomFiniteDerivative_eventually_isUnit_bounded (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (x : GeomE b d s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop,
      IsUnit (geomFiniteDerivative b hb d s x N) ∧
        ‖Ring.inverse (geomFiniteDerivative b hb d s x N)‖ ≤ C := by
  obtain ⟨e, he⟩ := geom_exists_equiv_DT b hb d s x
  have hlim : Tendsto (geomFiniteDerivative b hb d s x) atTop
      (𝓝 (e : GeomE b d s →L[ℝ] GeomE b d s)) := by
    rw [he]
    exact geomFiniteDerivative_tendsto b hb d s x
  let u : (GeomE b d s →L[ℝ] GeomE b d s)ˣ := e.toUnit
  have hu := hlim.eventually u.nhds
  have hi := ((NormedRing.inverse_continuousAt u).tendsto.comp hlim).norm
  refine ⟨‖Ring.inverse (e : GeomE b d s →L[ℝ] GeomE b d s)‖ + 1, by positivity, ?_⟩
  filter_upwards [hu, hi.eventually (gt_mem_nhds (lt_add_one _))] with N hN hbound
  exact ⟨hN, hbound.le⟩

private theorem geomKE_left_tail_tendsto (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (x : GeomE b d s) :
    Tendsto (fun N => ‖geomDerivative b hb d s x -
      (geomProjection b d s N).comp (geomDerivative b hb d s x)‖) atTop (𝓝 0) := by
  let D : GeomE b d s →L[ℝ] GeomE b d (s - 1) := fderiv ℝ (geomK b hb d s) x
  have hlim : Tendsto (fun N => tailFactor38 N * ‖D‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_tailFactor38.mul_const ‖D‖
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hlim
  have he : geomDerivative b hb d s x -
      (geomProjection b d s N).comp (geomDerivative b hb d s x) =
        (geomGainInclusion b d s -
          (geomProjection b d s N).comp (geomGainInclusion b d s)).comp D := by
    have hd : geomDerivative b hb d s x = (geomGainInclusion b d s).comp D :=
      geomKE_fderiv b hb d s x
    rw [hd]
    apply ContinuousLinearMap.ext
    intro y
    rfl
  rw [he]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (geomGainInclusion_tail_bound b d s N) (norm_nonneg D))

/-- The requested finite-section inverse branch for each individual x. -/
theorem geom_exists_finite_section_inverse (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (x : GeomE b d s) :
    ∃ xN : ℕ → GeomE b d s,
      (∀ᶠ N in atTop, geomProjection b d s N (xN N) = xN N ∧
        geomProjection b d s N (geomWeightedHomeo b hb d s (xN N)) =
          geomProjection b d s N (geomWeightedHomeo b hb d s x)) ∧
      Tendsto xN atTop (𝓝 x) := by
  classical
  obtain ⟨e, he⟩ := geom_exists_equiv_DT b hb d s x
  obtain ⟨zN, hzlim, hzsol⟩ := galerkin_newton_W09
    (geomProjection b d s) (geomProjection_opNorm_le b d s)
    (geomProjection_idempotent b d s) (geomKE b hb d s)
    (fun y => (analytic_geomKE b hb d s y trivial).differentiableAt) x
    (geomKE_continuous_fderiv b hb d s).continuousAt e he
    (geomProjection_tendsto b d s x) (geomKE_left_tail_tendsto b hb d s x)
  -- Zero residual: if P_N x = x, x itself is already an exact solution.
  let xN : ℕ → GeomE b d s := fun N => if geomProjection b d s N x = x then x else zN N
  refine ⟨xN, ?_, ?_⟩
  · filter_upwards [hzsol] with N hN
    dsimp [xN]
    split_ifs with hzero
    · exact ⟨hzero, rfl⟩
    · refine ⟨hN.1, ?_⟩
      rw [geomWeightedHomeo_eq_add, geomWeightedHomeo_eq_add, map_add]
      exact (congrArg (fun y : GeomE b d s => y + geomProjection b d s N (geomKE b hb d s (zN N))) hN.1).trans hN.2
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hzlim)
    dsimp [xN]
    split_ifs
    · simp only [sub_self, norm_zero, norm_nonneg]
    · exact le_rfl

end LiebLiniger.FixedPeriod.Conditional.Nls004
