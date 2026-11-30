import NlsGge.InfiniteVolume.Nls.PeriodicExpectedRectangles
import NlsGge.InfiniteVolume.Nls.PeriodicMixedPolynomials
import NlsGge.InfiniteVolume.Nls.PeriodicCompactContainment

/-! Integrating the deterministic rectangle estimate and comparing finite
coordinate words with the SAME full differential controls used for containment. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls

/-- Uniform second moments of every coordinate word give uniform squared
compact sup moments by the source four-term rectangle estimate and Tonelli. -/
theorem uniform_coordinate_rectangle_sup_square_moments
    {ι : Type*} (P : ι → ProbabilityMeasure SmoothNlsPath)
    (hcoordinate : ∀ α : SmoothNlsPath.JetIndex, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ i t x, (∫⁻ u, ENNReal.ofReal (‖u.mixedPartial α (t, x)‖ ^ 2)
        ∂(P i : Measure SmoothNlsPath)) ≤ C)
    (a b c d : ℝ) (hab : a < b) (hcd : c < d) (α : SmoothNlsPath.JetIndex) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ i,
      (∫⁻ u, ENNReal.ofReal (‖(u.jet α).comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc (a, c) (b, d), ℝ × ℝ))‖ ^ 2)
        ∂(P i : Measure SmoothNlsPath)) ≤ C := by
  classical
  let αx : SmoothNlsPath.JetIndex := ⟨α.1 + 1, Fin.cons 1 α.2⟩
  let αt : SmoothNlsPath.JetIndex := ⟨α.1 + 1, Fin.cons 0 α.2⟩
  let αtx : SmoothNlsPath.JetIndex := ⟨αt.1 + 1, Fin.cons 1 αt.2⟩
  let A : Fin 4 → SmoothNlsPath.JetIndex := ![α, αx, αt, αtx]
  let F : Fin 4 → SmoothNlsPath → ℝ × ℝ → ℂ := fun i u z => u.mixedPartial (A i) z
  have hc (i : Fin 4) : Continuous (fun q : SmoothNlsPath × (ℝ × ℝ) => F i q.1 q.2) :=
    SmoothNlsPath.continuous_mixedPartial_apply (A i)
  choose B hBfin hB using fun i : Fin 4 => hcoordinate (A i)
  let K : ℝ := 4 * ((b - a) * (d - c))
  let w : Fin 4 → ℝ := ![K * ((b - a)⁻¹ * (d - c)⁻¹) ^ 2,
    K * ((b - a)⁻¹) ^ 2, K * ((d - c)⁻¹) ^ 2, K]
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hw (i : Fin 4) : 0 ≤ w i := by
    fin_cases i
    · exact mul_nonneg hK (sq_nonneg _)
    · exact mul_nonneg hK (sq_nonneg _)
    · exact mul_nonneg hK (sq_nonneg _)
    · exact hK
  apply expected_le_finite_rectangle_sum P F hc B hBfin hB a b c d hab.le hcd.le w hw
  intro u
  have hx : (fun z => fderiv ℝ (u.mixedPartial α) z (0, 1)) = u.mixedPartial αx :=
    funext fun z => (mixedPartial_cons u α.1 1 α.2 z).symm
  have ht : (fun z => fderiv ℝ (u.mixedPartial α) z (1, 0)) = u.mixedPartial αt :=
    funext fun z => (mixedPartial_cons u α.1 0 α.2 z).symm
  have htx : (fun z => fderiv ℝ (fun q => fderiv ℝ (u.mixedPartial α) q (1, 0)) z (0, 1)) =
      u.mixedPartial αtx := by
    rw [ht]
    exact funext fun z => (mixedPartial_cons u αt.1 1 αt.2 z).symm
  have hdet := mixedPartial_rectangle_sup_norm_sq_le u α a b c d hab hcd
  dsimp only at hdet
  simp_rw [congrFun htx, congrFun hx, congrFun ht] at hdet
  convert hdet using 1
  dsimp only [F, A, w, K]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero]
  ring

/-- Compact restriction of a coordinate jet has continuous norm in the
admitted smooth topology, with no equation or probability hypothesis. -/
theorem continuous_coordinate_rectangle_sup
    (α : SmoothNlsPath.JetIndex) (a b c d : ℝ) :
    Continuous (fun u : SmoothNlsPath => ‖(u.jet α).comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc (a, c) (b, d), ℝ × ℝ))‖) := by
  have hc : Continuous (fun u : SmoothNlsPath => (u.jet α).comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc (a, c) (b, d), ℝ × ℝ))) :=
    (ContinuousMap.continuous_precomp _).comp (SmoothNlsPath.continuous_jet α)
  have hmk : Continuous (BoundedContinuousFunction.mkOfCompact :
      C(Set.Icc (a, c) (b, d), ℂ) → (Set.Icc (a, c) (b, d) →ᵇ ℂ)) :=
    (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact
      (Set.Icc (a, c) (b, d)) ℂ).isEmbedding.continuous
  have hn : Continuous (fun f : Set.Icc (a, c) (b, d) →ᵇ ℂ => ‖f‖) := by
    simp_rw [BoundedContinuousFunction.norm_def]
    exact continuous_id.dist continuous_const
  simpa only [Function.comp_def, BoundedContinuousFunction.norm_mkOfCompact] using
    hn.comp (hmk.comp hc)

end NlsGge.InfiniteVolume.Nls
