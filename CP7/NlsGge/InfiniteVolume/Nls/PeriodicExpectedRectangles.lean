import NlsGge.InfiniteVolume.Nls.PeriodicRectangles
import NlsGge.InfiniteVolume.Nls.MixedDerivativeRectangles

/-! Tonelli and the deterministic square rectangle estimate for compact containment.
The generic estimates below are consumed with moments proved from the canonical
inputs; no containment or canonical moment is assumed as a root hypothesis. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls

/-- Compact continuity supplies both real integrability obligations before
converting a squared-norm rectangle integral to its nonnegative integral. -/
theorem ofReal_rectangle_norm_sq
    {E : Type*} [NormedAddCommGroup E]
    (h : ℝ × ℝ → E) (hc : Continuous h)
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    ENNReal.ofReal (∫ s in a..b, ∫ y in c..d, ‖h (s, y)‖ ^ 2) =
      ∫⁻ s in Set.Icc a b, ∫⁻ y in Set.Icc c d, ENNReal.ofReal (‖h (s, y)‖ ^ 2) := by
  have hi (s : ℝ) : IntegrableOn (fun y => ‖h (s, y)‖ ^ 2) (Set.Icc c d) :=
    ((hc.comp (continuous_const.prodMk continuous_id)).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have ho : Continuous (fun s => ∫ y in Set.Icc c d, ‖h (s, y)‖ ^ 2) :=
    continuous_setIntegral_of_joint_continuous (X := ℝ) (Y := ℝ) (μ := volume)
      (f := fun s y => ‖h (s, y)‖ ^ 2) (by
        convert hc.norm.pow 2 using 1
        funext z
        rcases z with ⟨s, y⟩
        rfl) isCompact_Icc
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal
    (ho.continuousOn.integrableOn_compact isCompact_Icc)
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)]
  apply lintegral_congr
  intro s
  exact ofReal_integral_eq_lintegral_ofReal (hi s) (Eventually.of_forall fun _ => sq_nonneg _)

/-- Uniform pointwise second moments integrate to the area times the same
constant. Joint measurability makes each Tonelli interchange explicit. -/
theorem expected_rectangle_norm_sq_le
    {E : Type*} [NormedAddCommGroup E]
    (P : ProbabilityMeasure SmoothNlsPath) (h : SmoothNlsPath → ℝ × ℝ → E)
    (hc : Continuous (fun q : SmoothNlsPath × (ℝ × ℝ) => h q.1 q.2))
    (B : ℝ≥0∞)
    (hB : ∀ s y : ℝ,
      (∫⁻ u, ENNReal.ofReal (‖h u (s, y)‖ ^ 2) ∂(P : Measure SmoothNlsPath)) ≤ B)
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (∫⁻ u, ENNReal.ofReal (∫ s in a..b, ∫ y in c..d, ‖h u (s, y)‖ ^ 2)
      ∂(P : Measure SmoothNlsPath)) ≤ ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) * B := by
  have hm : Measurable (fun q : SmoothNlsPath × (ℝ × ℝ) =>
      ENNReal.ofReal (‖h q.1 q.2‖ ^ 2)) := (hc.norm.pow 2).measurable.ennreal_ofReal
  have h₁ : Measurable (fun q : (SmoothNlsPath × ℝ) × ℝ =>
      ENNReal.ofReal (‖h q.1.1 (q.1.2, q.2)‖ ^ 2)) :=
    hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have h₂ : Measurable (fun q : SmoothNlsPath × ℝ => ∫⁻ y in Set.Icc c d,
      ENNReal.ofReal (‖h q.1 (q.2, y)‖ ^ 2)) := by
    exact Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Icc c d)) h₁
  calc
    _ = ∫⁻ u, (∫⁻ s in Set.Icc a b, ∫⁻ y in Set.Icc c d,
        ENNReal.ofReal (‖h u (s, y)‖ ^ 2)) ∂(P : Measure SmoothNlsPath) := by
      apply lintegral_congr
      intro u
      exact ofReal_rectangle_norm_sq _
        (hc.comp (continuous_const.prodMk continuous_id)) a b c d hab hcd
    _ = ∫⁻ s in Set.Icc a b, ∫⁻ y in Set.Icc c d,
        ∫⁻ u, ENNReal.ofReal (‖h u (s, y)‖ ^ 2) ∂(P : Measure SmoothNlsPath) := by
      rw [lintegral_lintegral_swap (μ := (P : Measure SmoothNlsPath))
        (ν := volume.restrict (Set.Icc a b))
        (f := fun u s => ∫⁻ y in Set.Icc c d, ENNReal.ofReal (‖h u (s, y)‖ ^ 2)) h₂.aemeasurable]
      apply lintegral_congr
      intro s
      exact lintegral_lintegral_swap (μ := (P : Measure SmoothNlsPath))
        (ν := volume.restrict (Set.Icc c d))
        (hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
    _ ≤ ∫⁻ s in Set.Icc a b, ∫⁻ y in Set.Icc c d, B :=
      lintegral_mono fun s => lintegral_mono fun y => hB s y
    _ = _ := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      ring

/-- The real squared-norm rectangle functional is continuous in the path. -/
theorem continuous_rectangle_norm_sq
    {E : Type*} [NormedAddCommGroup E]
    (h : SmoothNlsPath → ℝ × ℝ → E)
    (hc : Continuous (fun q : SmoothNlsPath × (ℝ × ℝ) => h q.1 q.2))
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    Continuous (fun u => ∫ s in a..b, ∫ y in c..d, ‖h u (s, y)‖ ^ 2) := by
  let : PolishSpace SmoothNlsPath := SmoothNlsPath.polishSpace_smoothNlsPath
  have h₁ : Continuous (fun q : (SmoothNlsPath × ℝ) × ℝ => ‖h q.1.1 (q.1.2, q.2)‖ ^ 2) :=
    (hc.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).norm.pow 2
  have h₂ : Continuous (fun q : SmoothNlsPath × ℝ => ∫ y in Set.Icc c d, ‖h q.1 (q.2, y)‖ ^ 2) :=
    continuous_setIntegral_of_joint_continuous (X := SmoothNlsPath × ℝ)
      (Y := ℝ) (μ := volume) (f := fun q y => ‖h q.1 (q.2, y)‖ ^ 2) h₁ isCompact_Icc
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    ← integral_Icc_eq_integral_Ioc]
  exact continuous_setIntegral_of_joint_continuous (X := SmoothNlsPath)
    (Y := ℝ) (μ := volume) (f := fun u s => ∫ y in Set.Icc c d, ‖h u (s, y)‖ ^ 2) h₂ isCompact_Icc

/-- Integrate a deterministic finite weighted rectangle estimate, using the
proved pointwise moments for each of its finitely many actual derivatives. -/
theorem expected_le_finite_rectangle_sum
    {ι : Type*} [Fintype ι] {κ : Type*}
    (P : κ → ProbabilityMeasure SmoothNlsPath)
    (h : ι → SmoothNlsPath → ℝ × ℝ → ℂ)
    (hc : ∀ i, Continuous (fun q : SmoothNlsPath × (ℝ × ℝ) => h i q.1 q.2))
    (B : ι → ℝ≥0∞) (hBfin : ∀ i, B i < ⊤)
    (hB : ∀ i k t x, (∫⁻ u, ENNReal.ofReal (‖h i u (t, x)‖ ^ 2)
      ∂(P k : Measure SmoothNlsPath)) ≤ B i)
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (H : SmoothNlsPath → ℝ)
    (hdet : ∀ u, H u ≤ ∑ i, w i * (∫ s in a..b, ∫ y in c..d, ‖h i u (s, y)‖ ^ 2)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ k,
      (∫⁻ u, ENNReal.ofReal (H u) ∂(P k : Measure SmoothNlsPath)) ≤ C := by
  classical
  let A := ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c)
  have hA : A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨∑ i, ENNReal.ofReal (w i) * (A * B i), ?_, fun k => ?_⟩
  · exact ENNReal.sum_lt_top.mpr fun i _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hA (hBfin i))
  · calc
      _ ≤ ∫⁻ u, ENNReal.ofReal (∑ i, w i *
          (∫ s in a..b, ∫ y in c..d, ‖h i u (s, y)‖ ^ 2)) ∂(P k : Measure SmoothNlsPath) :=
        lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hdet u)
      _ = ∑ i, ENNReal.ofReal (w i) *
          (∫⁻ u, ENNReal.ofReal (∫ s in a..b, ∫ y in c..d, ‖h i u (s, y)‖ ^ 2)
            ∂(P k : Measure SmoothNlsPath)) := by
        have hi (i : ι) (u : SmoothNlsPath) :
            0 ≤ ∫ s in a..b, ∫ y in c..d, ‖h i u (s, y)‖ ^ 2 :=
          intervalIntegral.integral_nonneg_of_forall hab fun s =>
            intervalIntegral.integral_nonneg_of_forall hcd fun y => sq_nonneg _
        simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) (hi i _))]
        simp_rw [ENNReal.ofReal_mul (hw _)]
        rw [lintegral_finsetSum]
        · apply Finset.sum_congr rfl
          intro i _
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        · intro i _
          exact measurable_const.mul ((continuous_rectangle_norm_sq (h i) (hc i)
            a b c d hab hcd).measurable.ennreal_ofReal)
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_right (expected_rectangle_norm_sq_le (P k) (h i) (hc i)
          (B i) (hB i k) a b c d hab hcd) _

end NlsGge.InfiniteVolume.Nls
