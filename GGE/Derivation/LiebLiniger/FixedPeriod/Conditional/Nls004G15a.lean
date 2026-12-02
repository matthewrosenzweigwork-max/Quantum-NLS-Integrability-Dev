import LiebLiniger.FixedPeriod.Conditional.Nls004G12
import NlsGge.Birkhoff.W09Approx38

/-!
G15a: compact gain-one inclusion and derivative on the literal geometric carrier.
The small weight ratio is target/source = w_s / w_(s-1), not its reciprocal.
Reuse: NLS 5f82a1b1c, W08Compact38 and W09Approx38 (owner repository;
no public redistribution license inferred). Mathlib d13f23b7, Apache-2.0.
Support only; independent source-aware review is required.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff Filter Topology Metric
variable {lo up : ℝ}

private instance geomOperatorGroup (b : ℝ) (d : BoundedCoefficients lo up) (r s : ℝ) :
    NormedAddCommGroup (GeomE b d r →L[ℝ] GeomE b d s) := by
  exact ContinuousLinearMap.toNormedAddCommGroup
private instance geomOperatorSpace (b : ℝ) (d : BoundedCoefficients lo up) (r s : ℝ) :
    NormedSpace ℝ (GeomE b d r →L[ℝ] GeomE b d s) := by
  exact ContinuousLinearMap.toNormedSpace
private instance geomSubmoduleGroup (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (R : Submodule ℝ (GeomE b d s)) : AddCommGroup R := by
  exact Submodule.addCommGroup R
private instance geomSubmoduleTopology (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (R : Submodule ℝ (GeomE b d s)) : IsTopologicalAddGroup R := by
  exact Submodule.isTopologicalAddGroup R
private instance geomSubmoduleNormedGroup (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (R : Submodule ℝ (GeomE b d s)) : NormedAddCommGroup R := by
  exact Submodule.normedAddCommGroup R
private instance geomSubmoduleNormedSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (R : Submodule ℝ (GeomE b d s)) : NormedSpace ℝ R := by
  exact Submodule.normedSpace R


private theorem geomGain_weight_le (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    ∀ n, geomModeWeight b d s n ≤ 1 * geomModeWeight b d (s - 1) n := by
  intro n
  rw [one_mul]
  apply mul_le_mul_of_nonneg_left _ (geomRate_pos b d n).le
  exact Real.rpow_le_rpow_of_exponent_le (japaneseBracket_one_le n) (by linarith)

/-- The coordinate-preserving gain-one inclusion. -/
def geomGainInclusion (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    GeomE b d (s - 1) →L[ℝ] GeomE b d s :=
  weightedRealComparisonContinuous (geomModeWeight b d (s - 1)) (geomModeWeight b d s)
    1 zero_le_one (geomGain_weight_le b d s)

theorem geomGainInclusion_coordinates (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (y : GeomE b d (s - 1)) :
    geomCoordinates b d s (geomGainInclusion b d s y) = geomCoordinates b d (s - 1) y := by
  funext n
  exact weightedRealComparison_apply _ _ 1 zero_le_one (geomGain_weight_le b d s) y n

theorem geomModeWeight_pred (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (n : ℤ) :
    geomModeWeight b d s n = geomModeWeight b d (s - 1) n * (1 + (n : ℝ)^2)⁻¹ := by
  unfold geomModeWeight
  have hj : 0 < jn n := japaneseBracket_pos n
  have he : -2 * s = -2 * (s - 1) + (-2 : ℝ) := by ring
  rw [he, Real.rpow_add hj, Real.rpow_neg hj.le, Real.rpow_two]
  have hs : jn n ^ 2 = 1 + (n : ℝ)^2 := japaneseBracket_sq38 n
  rw [hs]
  ring

/-- The target/source weight ratio in the compact inclusion. -/
theorem geomModeWeight_gain_ratio (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (n : ℤ) :
    geomModeWeight b d s n / geomModeWeight b d (s - 1) n = (1 + (n : ℝ)^2)⁻¹ := by
  rw [geomModeWeight_pred]
  exact mul_div_cancel_left₀ _ (geomModeWeight_pos b d (s - 1) n).ne'

theorem geomProjection_opNorm_le (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (N : ℕ) : ‖geomProjection b d s N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [one_mul]; exact geomProjection_norm_le b d s N x)

theorem geomGainInclusion_tail_bound (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (N : ℕ) :
    ‖geomGainInclusion b d s - (geomProjection b d s N).comp (geomGainInclusion b d s)‖ ≤
      tailFactor38 N := by
  refine ContinuousLinearMap.opNorm_le_bound _ (tailFactor38_nonneg N) (fun y => ?_)
  set a := (geomGainInclusion b d s -
    (geomProjection b d s N).comp (geomGainInclusion b d s)) y
  have hcoe : ∀ n, geomCoordinates b d s a n =
      if n ∈ symmetricModes N then 0 else geomCoordinates b d (s - 1) y n := by
    intro n
    change geomCoordinates b d s (geomGainInclusion b d s y) n -
      geomCoordinates b d s (geomProjection b d s N (geomGainInclusion b d s y)) n = _
    rw [geomProjection_apply, geomGainInclusion_coordinates]
    split_ifs <;> simp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (tailFactor38_nonneg N) (norm_nonneg y))).mp
  rw [mul_pow]
  refine hasSum_le (fun n => ?_) (geomE_hasSum b d s a)
    ((geomE_hasSum b d (s - 1) y).mul_left (tailFactor38 N ^ 2))
  rw [hcoe]
  split_ifs with hn
  · simp only [norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (geomModeWeight_pos b d (s - 1) n).le (sq_nonneg _))
  · rw [geomModeWeight_pred]
    have hn' : (N : ℝ) ≤ |(n : ℝ)| := by
      have h : (N : ℤ) < |n| := lt_of_not_ge ((geom_mem_symmetricModes N n).not.mp hn)
      exact_mod_cast h.le
    have hsq : 1 + (N : ℝ)^2 ≤ 1 + (n : ℝ)^2 := by
      nlinarith [sq_abs (n : ℝ), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hf : tailFactor38 N ^ 2 = (1 + (N : ℝ)^2)⁻¹ := by
      unfold tailFactor38
      rw [inv_pow, japaneseBracket_sq38]
      norm_cast
    have hi : (1 + (n : ℝ)^2)⁻¹ ≤ tailFactor38 N ^ 2 := by
      rw [hf]
      exact inv_anti₀ (by positivity) hsq
    calc
      _ = (1 + (n : ℝ)^2)⁻¹ *
        (geomModeWeight b d (s - 1) n * ‖geomCoordinates b d (s - 1) y n‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hi (mul_nonneg (geomModeWeight_pos b d (s - 1) n).le (sq_nonneg _))

theorem geomGainInclusion_projection_tendsto (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) :
    Tendsto (fun N => (geomProjection b d s N).comp (geomGainInclusion b d s))
      atTop (𝓝 (geomGainInclusion b d s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) tendsto_tailFactor38
  rw [norm_sub_rev]
  exact geomGainInclusion_tail_bound b d s N

private theorem geomProjection_finiteRange (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (N : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (geomProjection b d s N).toLinearMap) := by
  let g : GeomE b d s →ₗ[ℝ] (↥(symmetricModes N) → ℂ) :=
    { toFun := fun x n => geomCoordinates b d s x n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective
    (g.domRestrict (LinearMap.range (geomProjection b d s N).toLinearMap)) ?_
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  funext n
  obtain ⟨x', hx'⟩ := x.2
  obtain ⟨y', hy'⟩ := y.2
  by_cases hn : n ∈ symmetricModes N
  · exact congrFun hxy ⟨n, hn⟩
  · change geomCoordinates b d s x.1 n = geomCoordinates b d s y.1 n
    rw [← hx', ← hy']
    change geomCoordinates b d s (geomProjection b d s N x') n =
      geomCoordinates b d s (geomProjection b d s N y') n
    simp only [geomProjection_apply, ite_eq_right hn]

theorem geomGainInclusion_isCompact (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    IsCompactOperator (geomGainInclusion b d s) := by
  refine isCompactOperator_of_tendsto (geomGainInclusion_projection_tendsto b d s)
    (Eventually.of_forall (fun N => ?_))
  let := geomProjection_finiteRange b d s N
  let R := LinearMap.range (geomProjection b d s N).toLinearMap
  let g : GeomE b d (s - 1) →L[ℝ] R :=
    ((geomProjection b d s N).comp (geomGainInclusion b d s)).codRestrict R
      (fun y => ⟨geomGainInclusion b d s y, rfl⟩)
  have hc : IsCompactOperator R.subtypeL := isCompactOperator_of_locallyCompactSpace_rng _
  exact hc.comp_clm g

/-- The actual difference, viewed as an endomorphism of E_s. -/
def geomKE (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) : GeomE b d s := geomGainInclusion b d s (geomK b hb d s x)

theorem analytic_geomKE (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    AnalyticOnNhd ℝ (geomKE b hb d s) Set.univ :=
  ((geomGainInclusion b d s).analyticOnNhd Set.univ).comp (analytic_geomK b hb d s)
    (fun _ _ => Set.mem_univ _)

theorem geomKE_fderiv (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) :
    fderiv ℝ (geomKE b hb d s) x =
      (geomGainInclusion b d s).comp (fderiv ℝ (geomK b hb d s) x) :=
  ((geomGainInclusion b d s).hasFDerivAt.comp x
    ((analytic_geomK b hb d s x (Set.mem_univ x)).differentiableAt.hasFDerivAt)).fderiv

theorem geomKE_fderiv_isCompact (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) : IsCompactOperator (fderiv ℝ (geomKE b hb d s) x) := by
  rw [geomKE_fderiv]
  exact (geomGainInclusion_isCompact b d s).comp_clm _

theorem geomWeightedHomeo_eq_add (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) :
    geomWeightedHomeo b hb d s x = x + geomKE b hb d s x := by
  apply Subtype.ext
  change geomCoordinates b d s (geomWeightedHomeo b hb d s x) = _
  rw [geomWeightedHomeo_coordinates]
  funext n
  change _ = geomCoordinates b d s x n + geomCoordinates b d (s - 1) (geomK b hb d s x) n
  rw [geomK_coordinates]
  simp only [Pi.sub_apply]
  abel


private theorem geomProjection_isCompact (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (N : ℕ) : IsCompactOperator (geomProjection b d s N) := by
  let := geomProjection_finiteRange b d s N
  let R := LinearMap.range (geomProjection b d s N).toLinearMap
  let g : GeomE b d s →L[ℝ] R :=
    (geomProjection b d s N).codRestrict R (fun y => ⟨y, rfl⟩)
  have hc : IsCompactOperator R.subtypeL := isCompactOperator_of_locallyCompactSpace_rng _
  exact hc.comp_clm g

/-- The canonical adjoint, with its operator carriers named explicitly. -/
private def geomAdjointEquiv (b : ℝ) (d : BoundedCoefficients lo up) (r s : ℝ) :
    (GeomE b d r →L[ℝ] GeomE b d s) ≃ₗᵢ[ℝ] (GeomE b d s →L[ℝ] GeomE b d r) := by
  exact ContinuousLinearMap.adjoint

private theorem geomAdjoint_comp (b : ℝ) (d : BoundedCoefficients lo up) (r s t : ℝ)
    (A : GeomE b d s →L[ℝ] GeomE b d t) (B : GeomE b d r →L[ℝ] GeomE b d s) :
    geomAdjointEquiv b d r t (A.comp B) =
      (geomAdjointEquiv b d r s B).comp (geomAdjointEquiv b d s t A) := by
  exact ContinuousLinearMap.adjoint_comp A B

private theorem geomProjection_adjoint (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (N : ℕ) :
    geomAdjointEquiv b d s s (geomProjection b d s N) = geomProjection b d s N := by
  exact LinearMap.IsSymmetric.clm_adjoint_eq (geomProjection_selfAdjoint b d s N)

private theorem geomGainInclusion_commute (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (N : ℕ) :
    (geomProjection b d s N).comp (geomGainInclusion b d s) =
      (geomGainInclusion b d s).comp (geomProjection b d (s - 1) N) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  change geomCoordinates b d s (geomProjection b d s N (geomGainInclusion b d s x)) n =
    geomCoordinates b d (s - 1) (geomProjection b d (s - 1) N x) n
  rw [geomProjection_apply, geomProjection_apply, geomGainInclusion_coordinates]

private theorem geomGainInclusion_adjoint_isCompact (b : ℝ)
    (d : BoundedCoefficients lo up) (s : ℝ) :
    IsCompactOperator (geomAdjointEquiv b d (s - 1) s (geomGainInclusion b d s)) := by
  let I : GeomE b d (s - 1) →L[ℝ] GeomE b d s := geomGainInclusion b d s
  let J : GeomE b d s →L[ℝ] GeomE b d (s - 1) := geomAdjointEquiv b d (s - 1) s I
  have hlim : Tendsto (fun N => geomAdjointEquiv b d (s - 1) s
      ((geomProjection b d s N).comp I)) atTop (𝓝 J) :=
    ((geomAdjointEquiv b d (s - 1) s).continuous.tendsto I).comp
      (geomGainInclusion_projection_tendsto b d s)
  apply isCompactOperator_of_tendsto hlim
  apply Eventually.of_forall
  intro N
  have hc : IsCompactOperator ((geomProjection b d (s - 1) N).comp J) :=
    (geomProjection_isCompact b d (s - 1) N).comp_clm J
  have he : geomAdjointEquiv b d (s - 1) s ((geomProjection b d s N).comp I) =
      (geomProjection b d (s - 1) N).comp J := by
    calc
      _ = geomAdjointEquiv b d (s - 1) s (I.comp (geomProjection b d (s - 1) N)) :=
        congrArg (geomAdjointEquiv b d (s - 1) s) (geomGainInclusion_commute b d s N)
      _ = (geomAdjointEquiv b d (s - 1) (s - 1) (geomProjection b d (s - 1) N)).comp J :=
        geomAdjoint_comp b d (s - 1) (s - 1) s I (geomProjection b d (s - 1) N)
      _ = _ := congrArg (fun Q : GeomE b d (s - 1) →L[ℝ] GeomE b d (s - 1) => Q.comp J)
        (geomProjection_adjoint b d (s - 1) N)
  exact he.symm ▸ hc

private theorem geomKE_fderiv_adjoint_isCompact (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (x : GeomE b d s) :
    IsCompactOperator (geomAdjointEquiv b d s s (fderiv ℝ (geomKE b hb d s) x)) := by
  let D : GeomE b d s →L[ℝ] GeomE b d (s - 1) := fderiv ℝ (geomK b hb d s) x
  let I : GeomE b d (s - 1) →L[ℝ] GeomE b d s := geomGainInclusion b d s
  let A : GeomE b d s →L[ℝ] GeomE b d s := fderiv ℝ (geomKE b hb d s) x
  have hA : A = I.comp D := geomKE_fderiv b hb d s x
  have he : geomAdjointEquiv b d s s A =
      (geomAdjointEquiv b d s (s - 1) D).comp (geomAdjointEquiv b d (s - 1) s I) :=
    (congrArg (geomAdjointEquiv b d s s) hA).trans (geomAdjoint_comp b d s (s - 1) s I D)
  have hc : IsCompactOperator
      ((geomAdjointEquiv b d s (s - 1) D).comp (geomAdjointEquiv b d (s - 1) s I)) :=
    (geomGainInclusion_adjoint_isCompact b d s).clm_comp (geomAdjointEquiv b d s (s - 1) D)
  exact he.symm ▸ hc

private theorem geomAdjoint_sub (b : ℝ) (d : BoundedCoefficients lo up) (r s : ℝ)
    (A B : GeomE b d r →L[ℝ] GeomE b d s) :
    geomAdjointEquiv b d r s (A - B) = geomAdjointEquiv b d r s A - geomAdjointEquiv b d r s B := by
  exact (geomAdjointEquiv b d r s).toLinearEquiv.toLinearMap.map_sub A B

/-- Strong geometric projections converge uniformly on the image of a compact operator. -/
private theorem geomProjection_comp_tendsto (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (D : GeomE b d s →L[ℝ] GeomE b d s) (hD : IsCompactOperator D) :
    Tendsto (fun N => ‖D - (geomProjection b d s N).comp D‖) atTop (𝓝 0) := by
  let F : ℕ → GeomE b d s → ℝ := fun N y => ‖y - geomProjection b d s N y‖ / 2
  have hbound (N : ℕ) (y : GeomE b d s) :
      ‖y - geomProjection b d s N y‖ ≤ 2 * ‖y‖ := by
    have := (norm_sub_le y (geomProjection b d s N y)).trans
      (add_le_add_right (geomProjection_norm_le b d s N y) ‖y‖)
    linarith
  have hlip : ∀ N y z, |F N y - F N z| ≤ dist y z := by
    intro N y z
    have h := abs_norm_sub_norm_le (y - geomProjection b d s N y)
      (z - geomProjection b d s N z)
    have he : y - geomProjection b d s N y - (z - geomProjection b d s N z) =
        (y - z) - geomProjection b d s N (y - z) := by rw [map_sub]; abel
    rw [he] at h
    have hh := h.trans (hbound N (y - z))
    dsimp [F]
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), dist_eq_norm]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  have hpt : ∀ y, Tendsto (fun N => F N y) atTop (𝓝 0) := by
    intro y
    have h := ((tendsto_const_nhds (x := y)).sub (geomProjection_tendsto b d s y)).norm.div_const 2
    simpa only [sub_self, norm_zero, zero_div] using h
  have hu := eventually_abs_lt_of_lipschitz38
    (hD.isCompact_closure_image_closedBall 1) hlip hpt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (eventually_atTop.1 (hu (ε / 4) (by positivity)))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right]
  have hnorm : ‖D - (geomProjection b d s n).comp D‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro y hy
    have hmem : D y ∈ closure (D '' closedBall 0 1) :=
      subset_closure ⟨y, by simpa only [mem_closedBall, dist_zero_right, hy] using (le_refl (1 : ℝ)), rfl⟩
    have h := hN n hn (D y) hmem
    dsimp [F] at h
    rw [abs_of_nonneg (by positivity)] at h
    change ‖D y - geomProjection b d s n (D y)‖ ≤ ε / 2
    linarith
  rw [norm_norm]
  linarith

/-- Two-sided compression convergence at the fixed base point, using the adjoint. -/
theorem geomKE_compression_tendsto (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (x : GeomE b d s) :
    Tendsto (fun N => (geomProjection b d s N).comp
      ((fderiv ℝ (geomKE b hb d s) x).comp (geomProjection b d s N))) atTop
      (𝓝 (fderiv ℝ (geomKE b hb d s) x)) := by
  let D : GeomE b d s →L[ℝ] GeomE b d s := fderiv ℝ (geomKE b hb d s) x
  let P : ℕ → GeomE b d s →L[ℝ] GeomE b d s := geomProjection b d s
  have hl := geomProjection_comp_tendsto b d s D (geomKE_fderiv_isCompact b hb d s x)
  have hr : Tendsto (fun N => ‖D - D.comp (P N)‖) atTop (𝓝 0) := by
    have h := geomProjection_comp_tendsto b d s (geomAdjointEquiv b d s s D)
      (geomKE_fderiv_adjoint_isCompact b hb d s x)
    convert h using 1
    funext N
    rw [← (geomAdjointEquiv b d s s).norm_map (D - D.comp (P N)), geomAdjoint_sub,
      geomAdjoint_comp, geomProjection_adjoint]
  change Tendsto (fun N => (P N).comp (D.comp (P N))) atTop (𝓝 D)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _)
    (fun N => ?_) (by simpa only [add_zero] using hl.add hr)
  have he : (P N).comp (D.comp (P N)) - D =
      (P N).comp (D.comp (P N) - D) + ((P N).comp D - D) := by
    apply ContinuousLinearMap.ext
    intro y
    change P N (D (P N y)) - D y = P N (D (P N y) - D y) + (P N (D y) - D y)
    rw [map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h1 := ContinuousLinearMap.opNorm_comp_le (P N) (D.comp (P N) - D)
  have h2 := mul_le_mul_of_nonneg_right (geomProjection_opNorm_le b d s N)
    (norm_nonneg (D.comp (P N) - D))
  rw [one_mul] at h2
  have h3 := h1.trans h2
  rw [norm_sub_rev (D.comp (P N)) D] at h3
  rw [norm_sub_rev ((P N).comp D) D]
  exact (add_le_add h3 (le_refl ‖D - (P N).comp D‖)).trans_eq (add_comm _ _)

end LiebLiniger.FixedPeriod.Conditional.Nls004
