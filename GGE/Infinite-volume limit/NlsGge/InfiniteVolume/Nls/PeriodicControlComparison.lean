import NlsGge.InfiniteVolume.Nls.PeriodicCoordinateContainment

/-! Finite coordinate comparison and probability integration into the already
proved full-jet compact containment theorem. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal ContDiff
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls

/-- An injective finite-dimensional coordinate representation bounds the
full differential compact norm by finitely many coordinate compact norms.
The radius n+1 gives a positive rectangle even when n=0. -/
theorem fullJet_compact_norm_le_coordinate_sum (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (u : SmoothNlsPath),
      ‖(SmoothNlsPath.fullJet k u).comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(Metric.closedBall (0 : ℝ × ℝ) n, ℝ × ℝ))‖ ≤
      K * ∑ w : Fin k → Fin 2, ‖(u.jet ⟨k, w⟩).comp
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Set.Icc (-((n : ℝ) + 1), -((n : ℝ) + 1)) ((n : ℝ) + 1, (n : ℝ) + 1), ℝ × ℝ))‖ := by
  classical
  obtain ⟨K, _, hK⟩ := (SmoothNlsPath.wordValues k).injective_iff_antilipschitz.mp
    (SmoothNlsPath.wordValues_injective k)
  refine ⟨(K : ℝ), K.coe_nonneg, fun n u => ?_⟩
  let R : ℝ := (n : ℝ) + 1
  let B : (Fin k → Fin 2) → ℝ := fun w => ‖(u.jet ⟨k, w⟩).comp
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc (-R, -R) (R, R), ℝ × ℝ))‖
  have hB (w : Fin k → Fin 2) : 0 ≤ B w := norm_nonneg _
  let : Nonempty (Metric.closedBall (0 : ℝ × ℝ) n) :=
    ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro z
  have hz : ‖z.val‖ ≤ n := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  have hz₁ : |z.val.1| ≤ R := by
    simpa only [Real.norm_eq_abs] using (norm_fst_le z.val).trans (hz.trans (by dsimp [R]; linarith))
  have hz₂ : |z.val.2| ≤ R := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le z.val).trans (hz.trans (by dsimp [R]; linarith))
  have hmem : z.val ∈ Set.Icc (-R, -R) (R, R) :=
    ⟨⟨(abs_le.mp hz₁).1, (abs_le.mp hz₂).1⟩, ⟨(abs_le.mp hz₁).2, (abs_le.mp hz₂).2⟩⟩
  have hcoord (w : Fin k → Fin 2) :
      ‖SmoothNlsPath.wordValues k (SmoothNlsPath.fullJet k u z.val) w‖ ≤ B w :=
    ((u.jet ⟨k, w⟩).comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C(Set.Icc (-R, -R) (R, R), ℝ × ℝ))).norm_coe_le_norm ⟨z.val, hmem⟩
  have hpi : ‖SmoothNlsPath.wordValues k (SmoothNlsPath.fullJet k u z.val)‖ ≤ ∑ w, B w := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun w _ => hB w)).mpr
    intro w
    exact (hcoord w).trans (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ w))
  exact (ZeroHomClass.bound_of_antilipschitz (SmoothNlsPath.wordValues k) hK
    (SmoothNlsPath.fullJet k u z.val)).trans (mul_le_mul_of_nonneg_left hpi K.coe_nonneg)

/-- The source square rectangle estimates give first compact-control moments
by x<=1+x² and finite coordinate comparison. These are the actual hypotheses
of the existing Markov/countable-union compact-containment theorem. -/
theorem isTightMeasureSet_of_coordinate_square_moments
    {ι : Type*} (P : ι → ProbabilityMeasure SmoothNlsPath)
    (hcoordinate : ∀ α : SmoothNlsPath.JetIndex, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ i t x, (∫⁻ u, ENNReal.ofReal (‖u.mixedPartial α (t, x)‖ ^ 2)
        ∂(P i : Measure SmoothNlsPath)) ≤ C) :
    IsTightMeasureSet {μ : Measure SmoothNlsPath | ∃ i, μ = (P i : Measure SmoothNlsPath)} := by
  classical
  have hsup (n : ℕ) (α : SmoothNlsPath.JetIndex) :=
    uniform_coordinate_rectangle_sup_square_moments P hcoordinate
      (-((n : ℝ) + 1)) ((n : ℝ) + 1) (-((n : ℝ) + 1)) ((n : ℝ) + 1)
      (by linarith only [Nat.cast_nonneg (α := ℝ) n])
      (by linarith only [Nat.cast_nonneg (α := ℝ) n]) α
  choose B hBfin hB using hsup
  choose K hK hcomp using fullJet_compact_norm_le_coordinate_sum
  let G : ℕ → SmoothNlsPath.JetIndex → SmoothNlsPath → ℝ := fun n α u =>
    ‖(u.jet α).comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C(Set.Icc (-((n : ℝ) + 1), -((n : ℝ) + 1)) ((n : ℝ) + 1, (n : ℝ) + 1), ℝ × ℝ))‖
  have hG (n : ℕ) (α : SmoothNlsPath.JetIndex) : Measurable (G n α) :=
    (continuous_coordinate_rectangle_sup α _ _ _ _).measurable
  have hfirst (n : ℕ) (α : SmoothNlsPath.JetIndex) (i : ι) :
      (∫⁻ u, ENNReal.ofReal (G n α u) ∂(P i : Measure SmoothNlsPath)) ≤ 1 + B n α := by
    calc
      _ ≤ ∫⁻ u, 1 + ENNReal.ofReal (G n α u ^ 2) ∂(P i : Measure SmoothNlsPath) := by
        apply lintegral_mono
        intro u
        dsimp only
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (G n α u - 1)])
      _ = 1 + ∫⁻ u, ENNReal.ofReal (G n α u ^ 2) ∂(P i : Measure SmoothNlsPath) := by
        rw [lintegral_add_left measurable_const]
        simp only [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := add_le_add_right (hB n α i) 1
  let C : ℕ → ℝ≥0∞ := fun n => ∑ k ∈ Finset.range (n + 1),
    ENNReal.ofReal (K k) * ∑ w : Fin k → Fin 2, (1 + B n ⟨k, w⟩)
  have hC (n : ℕ) : C n ≠ ⊤ := by
    apply ne_of_lt
    apply ENNReal.sum_lt_top.mpr
    intro k _
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.sum_lt_top.mpr fun w _ =>
      ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hBfin n ⟨k, w⟩⟩
  apply isTightMeasureSet_of_fullJetControl_moments _ C hC
  rintro μ ⟨i, rfl⟩ n
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (∑ k ∈ Finset.range (n + 1),
        K k * ∑ w : Fin k → Fin 2, G n ⟨k, w⟩ u) ∂(P i : Measure SmoothNlsPath) := by
      apply lintegral_mono
      intro u
      apply ENNReal.ofReal_le_ofReal
      exact Finset.sum_le_sum fun k _ => hcomp k n u
    _ = ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (K k) *
        ∑ w : Fin k → Fin 2, ∫⁻ u, ENNReal.ofReal (G n ⟨k, w⟩ u)
          ∂(P i : Measure SmoothNlsPath) := by
      have hGn (α : SmoothNlsPath.JetIndex) (u : SmoothNlsPath) : 0 ≤ G n α u := norm_nonneg _
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hK k)
        (Finset.sum_nonneg fun w _ => hGn ⟨k, w⟩ _))]
      simp_rw [ENNReal.ofReal_mul (hK _), ENNReal.ofReal_sum_of_nonneg (fun w _ => hGn _ _)]
      rw [lintegral_finsetSum]
      · apply Finset.sum_congr rfl
        intro k _
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum]
        intro w _
        exact (hG n ⟨k, w⟩).ennreal_ofReal
      · intro k _
        exact measurable_const.mul (Finset.measurable_sum _ fun w _ => (hG n ⟨k, w⟩).ennreal_ofReal)
    _ ≤ C n := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_right
      exact Finset.sum_le_sum fun w _ => hfirst n ⟨k, w⟩ i

end NlsGge.InfiniteVolume.Nls
