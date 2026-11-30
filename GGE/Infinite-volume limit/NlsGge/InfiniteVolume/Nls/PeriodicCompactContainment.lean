import NlsGge.InfiniteVolume.Nls.PathSpacesTopology
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Deterministic compactness in the admitted smooth path topology, for NS-09.
The closed full-jet embedding retains compatibility of derivative limits.
The canonical rectangle-sup moment estimates remain a separate obligation.
-/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal BoundedContinuousFunction
open MeasureTheory Filter Topology Metric Set NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

/-- Locally bounded next differentials give equicontinuity of a fixed full
derivative, by the mean value theorem on a ball. -/
theorem equicontinuous_fullJet_of_locally_bounded_next
    (S : Set SmoothNlsPath) (k : ℕ)
    (hb : ∀ n : ℕ, ∃ B : ℝ, ∀ u ∈ S, ∀ z : ℝ × ℝ,
      ‖z‖ ≤ n → ‖SmoothNlsPath.fullJet (k + 1) u z‖ ≤ B) :
    Equicontinuous (fun u : S => fun z => SmoothNlsPath.fullJet k u.val z) := by
  intro z
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_ge (‖z‖ + 1)
  obtain ⟨B, hB⟩ := hb n
  let C := max B 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC), ?_⟩
  intro y hy u
  have hy1 : dist y z < 1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hyε : dist y z < ε / C := lt_of_lt_of_le hy (min_le_right _ _)
  have hloc : ∀ w ∈ Metric.ball z 1, ‖w‖ ≤ n := by
    intro w hw
    have hw' : ‖w - z‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ n := by linarith only [hw', hn]
  have hd (w : ℝ × ℝ) : HasFDerivAt
      (fun v => SmoothNlsPath.fullJet k u.val v)
      (SmoothNlsPath.fullJet (k + 1) u.val w).curryLeft w :=
    u.val.contDiff.ftaylorSeries.fderiv k
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) w
  have he := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w (_ : w ∈ Metric.ball z 1) => (hd w).hasFDerivWithinAt)
    (fun w hw => (show ‖(SmoothNlsPath.fullJet (k + 1) u.val w).curryLeft‖ ≤ C by
      rw [ContinuousMultilinearMap.curryLeft_norm]
      exact (hB u.val u.property w (hloc w hw)).trans (by dsimp [C]; linarith [le_max_left B 0])))
    (convex_ball z 1) (Metric.mem_ball_self zero_lt_one) hy1
  rw [dist_eq_norm] at hyε
  have he' : ‖SmoothNlsPath.fullJet k u.val y - SmoothNlsPath.fullJet k u.val z‖ < ε :=
    he.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hC).mp hyε)
  simpa only [dist_eq_norm, norm_sub_rev] using he'

/-- Closed sets whose full differentials are bounded on every ball are
compact in the SAME smooth topology. Arzela--Ascoli is applied to each
derivative, followed by the existing closed compatible-jet embedding. -/
theorem isCompact_of_closed_locally_bounded_fullJets
    (S : Set SmoothNlsPath) (hclosed : IsClosed S)
    (hb : ∀ k n : ℕ, ∃ B : ℝ, ∀ u ∈ S, ∀ z : ℝ × ℝ,
      ‖z‖ ≤ n → ‖SmoothNlsPath.fullJet k u z‖ ≤ B) :
    IsCompact S := by
  classical
  have hcompact (k : ℕ) : IsCompact (closure (SmoothNlsPath.fullJet k '' S)) := by
    let : T2Space (UniformOnFun (ℝ × ℝ) (SmoothNlsPath.FullDerivative k)
        {K | IsCompact K}) :=
      UniformOnFun.t2Space_of_covering Set.sUnion_isCompact_eq_univ
    have he := equicontinuous_fullJet_of_locally_bounded_next S k (hb (k + 1))
    have he' : Equicontinuous
        (fun f : SmoothNlsPath.fullJet k '' S => fun z => f.val z) := by
      let g : (SmoothNlsPath.fullJet k '' S) → S := fun f =>
        ⟨f.property.choose, f.property.choose_spec.1⟩
      have h := he.comp g
      have eq : (fun f : SmoothNlsPath.fullJet k '' S => fun z => f.val z) =
          (fun u : S => fun z => SmoothNlsPath.fullJet k u.val z) ∘ g := by
        funext f z
        exact congrArg (fun F : C(ℝ × ℝ, SmoothNlsPath.FullDerivative k) => F z)
          f.property.choose_spec.2.symm
      rw [eq]
      exact h
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun f : C(ℝ × ℝ, SmoothNlsPath.FullDerivative k) => fun z => f z)
      (𝔖 := {K | IsCompact K}) (fun _ hK => hK)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun K _ => he'.equicontinuousOn K)
    intro K _ z _
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    obtain ⟨B, hB⟩ := hb k n
    refine ⟨Metric.closedBall 0 (max B 0), isCompact_closedBall _ _, ?_⟩
    rintro f ⟨u, hu, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (hB u hu z hn).trans (le_max_left B 0)
  let e := fun u : SmoothNlsPath => fun k => SmoothNlsPath.fullJet k u
  have he : Topology.IsClosedEmbedding e :=
    ⟨SmoothNlsPath.isEmbedding_fullJet, SmoothNlsPath.isClosed_range_fullJet⟩
  have hprod : IsCompact (Set.pi Set.univ
      (fun k => closure (SmoothNlsPath.fullJet k '' S))) :=
    isCompact_univ_pi hcompact
  apply (he.isCompact_preimage hprod).of_isClosed_subset hclosed
  intro u hu k _
  exact subset_closure ⟨u, hu, rfl⟩

/-- The increasing balls and derivative orders define literal closed compact
containment sets. Full differentials are equivalent to the finite coordinate
jet family used by the admitted topology; no solution equation is imposed. -/
theorem isCompact_fullJet_bound_set (A : ℕ → ℝ) :
    IsCompact {u : SmoothNlsPath | ∀ n k : ℕ, k ≤ n → ∀ z : ℝ × ℝ,
      ‖z‖ ≤ n → ‖SmoothNlsPath.fullJet k u z‖ ≤ A n} := by
  apply isCompact_of_closed_locally_bounded_fullJets
  · have heq : {u : SmoothNlsPath | ∀ n k : ℕ, k ≤ n → ∀ z : ℝ × ℝ,
        ‖z‖ ≤ n → ‖SmoothNlsPath.fullJet k u z‖ ≤ A n} =
        ⋂ n : ℕ, ⋂ k : ℕ, ⋂ (_ : k ≤ n), ⋂ z : ℝ × ℝ, ⋂ (_ : ‖z‖ ≤ n),
          {u : SmoothNlsPath | ‖SmoothNlsPath.fullJet k u z‖ ≤ A n} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    exact isClosed_iInter fun n => isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_iInter fun z => isClosed_iInter fun _ =>
        isClosed_le (((continuous_eval_const z).comp
          (SmoothNlsPath.continuous_fullJet k)).norm) continuous_const
  · intro k n
    refine ⟨A (max k n), fun u hu z hz => ?_⟩
    exact hu (max k n) k (le_max_left _ _) z
      (hz.trans (by exact_mod_cast le_max_right k n))

/-- A finite sum of actual compact sup norms, with every derivative up to n
on the radius-n ball. This is a literal continuous seminorm control. -/
def fullJetControl (n : ℕ) (u : SmoothNlsPath) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    ‖(SmoothNlsPath.fullJet k u).comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Metric.closedBall (0 : ℝ × ℝ) n, ℝ × ℝ))‖

theorem fullJetControl_nonneg (n : ℕ) (u : SmoothNlsPath) : 0 ≤ fullJetControl n u := by
  apply Finset.sum_nonneg
  intro k _
  exact norm_nonneg ((SmoothNlsPath.fullJet k u).comp
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Metric.closedBall (0 : ℝ × ℝ) n, ℝ × ℝ)))

theorem continuous_fullJetControl (n : ℕ) : Continuous (fullJetControl n) := by
  apply continuous_finsetSum
  intro k _
  have hc : Continuous (fun u : SmoothNlsPath => (SmoothNlsPath.fullJet k u).comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Metric.closedBall (0 : ℝ × ℝ) n, ℝ × ℝ))) :=
    (ContinuousMap.continuous_precomp _).comp (SmoothNlsPath.continuous_fullJet k)
  have hmk : Continuous (BoundedContinuousFunction.mkOfCompact :
      C(Metric.closedBall (0 : ℝ × ℝ) n, SmoothNlsPath.FullDerivative k) →
        (Metric.closedBall (0 : ℝ × ℝ) n →ᵇ SmoothNlsPath.FullDerivative k)) :=
    (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact
      (Metric.closedBall (0 : ℝ × ℝ) n) (SmoothNlsPath.FullDerivative k)).isEmbedding.continuous
  have hnorm : Continuous (fun f :
      Metric.closedBall (0 : ℝ × ℝ) n →ᵇ SmoothNlsPath.FullDerivative k => ‖f‖) := by
    simp_rw [BoundedContinuousFunction.norm_def]
    exact continuous_id.dist continuous_const
  have hn := hnorm.comp hmk
  simpa only [Function.comp_def, BoundedContinuousFunction.norm_mkOfCompact] using hn.comp hc

theorem fullJet_le_control (n k : ℕ) (hk : k ≤ n) (u : SmoothNlsPath)
    (z : ℝ × ℝ) (hz : ‖z‖ ≤ n) :
    ‖SmoothNlsPath.fullJet k u z‖ ≤ fullJetControl n u := by
  let f : C(Metric.closedBall (0 : ℝ × ℝ) n, SmoothNlsPath.FullDerivative k) :=
    (SmoothNlsPath.fullJet k u).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hmem : z ∈ Metric.closedBall (0 : ℝ × ℝ) n := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hs : ‖f‖ ≤ fullJetControl n u := by
    dsimp only [fullJetControl, f]
    apply Finset.single_le_sum (s := Finset.range (n + 1))
      (f := fun i : ℕ => ‖(SmoothNlsPath.fullJet i u).comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(Metric.closedBall (0 : ℝ × ℝ) n, ℝ × ℝ))‖)
      (a := k)
    · intro i _
      exact norm_nonneg ((SmoothNlsPath.fullJet i u).comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(Metric.closedBall (0 : ℝ × ℝ) n, ℝ × ℝ)))
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  exact (f.norm_coe_le_norm ⟨z, hmem⟩).trans hs

theorem isCompact_fullJetControl_set (A : ℕ → ℝ) :
    IsCompact {u : SmoothNlsPath | ∀ n, fullJetControl n u ≤ A n} := by
  have hclosed : IsClosed {u : SmoothNlsPath | ∀ n, fullJetControl n u ≤ A n} := by
    have heq : {u : SmoothNlsPath | ∀ n, fullJetControl n u ≤ A n} =
        ⋂ n, {u : SmoothNlsPath | fullJetControl n u ≤ A n} := by
      ext u
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter fun n => isClosed_le (continuous_fullJetControl n) continuous_const
  apply (isCompact_fullJet_bound_set A).of_isClosed_subset hclosed
  intro u hu n k hk z hz
  exact (fullJet_le_control n k hk u z hz).trans (hu n)

/-- The Markov and union-bound compact-containment step, for arbitrary
families of path measures with uniform first moments of the compact sup
controls. It does not assert these bounds for the canonical periodic laws. -/
theorem isTightMeasureSet_of_fullJetControl_moments
    (S : Set (Measure SmoothNlsPath)) (C : ℕ → ℝ≥0∞) (hC : ∀ n, C n ≠ ⊤)
    (hmoment : ∀ μ ∈ S, ∀ n,
      (∫⁻ u, ENNReal.ofReal (fullJetControl n u) ∂μ) ≤ C n) :
    IsTightMeasureSet S := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hε.ne' C hC
  let A : ℕ → ℝ := fun n => ((δ n)⁻¹ : ℝ≥0)
  let K : Set SmoothNlsPath := {u | ∀ n, fullJetControl n u ≤ A n}
  refine ⟨K, isCompact_fullJetControl_set A, ?_⟩
  intro μ hμ
  have hsub : Kᶜ ⊆ ⋃ n : ℕ, {u | ENNReal.ofReal (A n) ≤
      ENNReal.ofReal (fullJetControl n u)} := by
    intro u hu
    have hnot : ¬ ∀ n, fullJetControl n u ≤ A n := hu
    obtain ⟨n, hn⟩ := not_forall.mp hnot
    exact Set.mem_iUnion.mpr ⟨n, ENNReal.ofReal_le_ofReal (le_of_lt (not_le.mp hn))⟩
  have hmarkov (n : ℕ) : μ {u | ENNReal.ofReal (A n) ≤
      ENNReal.ofReal (fullJetControl n u)} ≤ C n * δ n := by
    have hA : 0 < A n := by
      exact_mod_cast inv_pos.mpr (hδ n)
    have h := meas_ge_le_lintegral_div
      (μ := μ) (continuous_fullJetControl n).measurable.ennreal_ofReal.aemeasurable
      (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top
    apply h.trans
    calc (∫⁻ u, ENNReal.ofReal (fullJetControl n u) ∂μ) / ENNReal.ofReal (A n)
        ≤ C n / ENNReal.ofReal (A n) := ENNReal.div_le_div_right (hmoment μ hμ n) _
      _ = C n * δ n := by
        rw [show ENNReal.ofReal (A n) = ((δ n : ℝ≥0∞)⁻¹) by
          exact ENNReal.ofReal_coe_nnreal.trans (ENNReal.coe_inv (hδ n).ne')]
        rw [div_eq_mul_inv, inv_inv]
  exact ((measure_mono hsub).trans ((measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum hmarkov))).trans hsum.le

/-- The squared compact-sup moment form used in the source also implies
tightness. Finiteness is established in ENNReal throughout. -/
theorem isTightMeasureSet_of_fullJetControl_square_moments
    (S : Set (Measure SmoothNlsPath))
    (hprob : ∀ μ ∈ S, IsProbabilityMeasure μ)
    (C : ℕ → ℝ≥0∞) (hC : ∀ n, C n ≠ ⊤)
    (hmoment : ∀ μ ∈ S, ∀ n,
      (∫⁻ u, ENNReal.ofReal (fullJetControl n u ^ 2) ∂μ) ≤ C n) :
    IsTightMeasureSet S := by
  apply isTightMeasureSet_of_fullJetControl_moments S (fun n => 1 + C n)
    (fun n => ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC n⟩)
  intro μ hμ n
  let : IsProbabilityMeasure μ := hprob μ hμ
  calc
    _ ≤ ∫⁻ u, 1 + ENNReal.ofReal (fullJetControl n u ^ 2) ∂μ := by
      apply lintegral_mono
      intro u
      calc ENNReal.ofReal (fullJetControl n u)
          ≤ ENNReal.ofReal (1 + fullJetControl n u ^ 2) :=
            ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (fullJetControl n u - 1)])
        _ = _ := by rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
    _ = 1 + ∫⁻ u, ENNReal.ofReal (fullJetControl n u ^ 2) ∂μ := by
      rw [lintegral_add_left measurable_const]
      simp only [lintegral_const, one_mul, measure_univ]
    _ ≤ 1 + C n := add_le_add_right (hmoment μ hμ n) 1

end NlsGge.InfiniteVolume.Nls
