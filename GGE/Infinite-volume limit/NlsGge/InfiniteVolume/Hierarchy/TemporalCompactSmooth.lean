import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smooth compact spatial slices in the supremum norm

HI-10: the compact-window parameter argument preceding the Hilbert Sobolev
estimate. The derivative is established in the supremum norm, rather than
inferred from pointwise differentiation of representatives.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport

universe u
variable {K E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous family of bounded linear maps acts on a fixed vector,
with the supremum norm controlling its operator norm. -/
def compactApply (A : C(K, E →L[ℝ] F)) : E →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun x => A x v, A.continuous.clm_apply continuous_const⟩
      map_add' := fun v w => by ext x; exact (A x).map_add v w
      map_smul' := fun c v => by ext x; exact (A x).map_smul c v }
    ‖A‖ (fun v => (ContinuousMap.norm_le _ (by positivity)).mpr fun x =>
      ((A x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg v)))

/-- The operation above is itself a continuous linear map. -/
def compactApplyCLM : C(K, E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous
    { toFun := compactApply (K := K) (E := E) (F := F)
      map_add' := fun A B => by ext v x; rfl
      map_smul' := fun c A => by ext v x; rfl }
    1 (fun A => by
      change ‖compactApply A‖ ≤ 1 * ‖A‖
      simpa only [one_mul] using
        (compactApply A).opNorm_le_bound (norm_nonneg A) (fun v =>
          (ContinuousMap.norm_le _ (by positivity)).mpr fun x =>
            ((A x).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg v))))

/-- Continuity of the derivative in the compact supremum norm upgrades the
pointwise derivatives to a genuine derivative in the function space. -/
theorem hasFDerivAt_compact_slices (f : E → C(K, F))
    (D : E → C(K, E →L[ℝ] F)) (hD : Continuous D)
    (hf : ∀ t x, HasFDerivAt (fun s => f s x) (D t x) t) (t : E) :
    HasFDerivAt f (compactApply (D t)) t := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp
    (hD.continuousAt (x := t) (Metric.ball_mem_nhds (D t) hε))
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro x
  change ‖f s x - f t x - D t x (s - t)‖ ≤ ε * ‖s - t‖
  apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y _ => (hf y x).hasFDerivWithinAt) _ (convex_ball t δ)
    (Metric.mem_ball_self hδ) hs
  intro y hy
  exact ((D y - D t).norm_coe_le_norm x).trans
    (le_of_lt (by rw [← dist_eq_norm]; exact hbound y hy))

/-- Restricting a jointly smooth map to a compact spatial set is smooth
as a map into continuous functions equipped with their supremum norm. -/
theorem contDiff_compact_slices {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set X) [CompactSpace S] :
    ∀ (n : ℕ) (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G]
      (f : E × X → G) (hf : ContDiff ℝ n f),
      ContDiff ℝ n (fun t => (⟨fun x : S => f (t, x),
        hf.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩ : C(S, G))) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ f hf
    simp only [Nat.cast_zero, contDiff_zero]
    exact ContinuousMap.continuous_of_continuous_uncurry _
      (hf.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  | succ n ih =>
    intro G _ _ f hf
    let D : E × X → E →L[ℝ] G := fun z =>
      (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E X)
    have hD : ContDiff ℝ n D :=
      ((ContinuousLinearMap.compL ℝ E (E × X) G).flip
        (ContinuousLinearMap.inl ℝ E X)).contDiff.comp
          (hf.fderiv_right (by norm_cast))
    let Dslice : E → C(S, E →L[ℝ] G) := fun t =>
      ⟨fun x : S => D (t, x),
        hD.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩
    have hDs : ContDiff ℝ n Dslice := ih _ D hD
    have hd (t : E) := hasFDerivAt_compact_slices
      (fun t => (⟨fun x : S => f (t, x),
        hf.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩ : C(S, G)))
      Dslice hDs.continuous (fun t x =>
        (hf.differentiable (by simp) (t, x)).hasFDerivAt.comp t
          ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (x : X) t))) t
    let fslice : E → C(S, G) := fun t => ⟨fun x : S => f (t, x),
      hf.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩
    change ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) fslice
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    refine ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    have he := funext fun t => (hd t).fderiv
    rw [he]
    exact compactApplyCLM.contDiff.comp hDs

/-- The smooth version, with every finite order proved in the supremum norm. -/
theorem contDiff_compact_slices_infty {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (S : Set X) [CompactSpace S]
    {f : E × X → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t => (⟨fun x : S => f (t, x),
      hf.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩ : C(S, F))) := by
  rw [contDiff_infty]
  intro n
  exact contDiff_compact_slices S n F f (hf.of_le (by simp))

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
