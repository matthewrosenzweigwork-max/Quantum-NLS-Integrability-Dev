import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.InfiniteVolume.Fields.SmoothMetric

/-!
# ST-06 (static block): the product-of-Hilbert-spaces embedding of a local space


For a positive weight `w` and a Gevrey cutoff system `sys`, `localCoords sys w u m` is the Fourier coefficient
vector of `ζ_m u` in the Hilbert space `WeightedCircle w (T_m)`.  Proved here, with no extra hypothesis:
* `localCoords_dist`: `‖coords u m - coords v m‖² = localDistSq` (the seminorms are the coordinate norms);
* `localCoords_isInducing`: the declared seminorm topology of `LocalSpace sys w` is the topology induced by
  the product embedding `u ↦ (coords u m)_m`.
-/

set_option autoImplicit false
open scoped ENNReal ContDiff Topology

namespace NlsGge.InfiniteVolume

open NlsGge.InfiniteVolume.Analysis

lemma cutoffLocalization_continuous {σ : ℝ} (sys : GevreyCutoffSystem σ) (m : ℕ) (u : SmoothLocal) :
    Continuous (cutoffLocalization sys m u.toFun) := by
  have hu : Continuous u.toFun := (SmoothField.contDiff_toFun u).continuous
  exact (Complex.continuous_ofReal.comp (sys.smooth m).continuous).mul hu

lemma cutoffLocalization_hasCompactSupport {σ : ℝ} (sys : GevreyCutoffSystem σ) (m : ℕ) (u : SmoothLocal) :
    HasCompactSupport (cutoffLocalization sys m u.toFun) := by
  have h : HasCompactSupport (fun x => (sys.ζ m x : ℂ)) :=
    (sys.compact m).comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  exact h.mul_right

lemma cellFourierCoeff_integrable {σ : ℝ} (sys : GevreyCutoffSystem σ) (m : ℕ) (u : SmoothLocal) (n : ℤ) :
    MeasureTheory.Integrable (fun x : ℝ => cutoffLocalization sys m u.toFun x *
      Complex.exp (-(Complex.I * (freq (sys.T m) n : ℝ) * (x : ℝ)))) := by
  have hc : Continuous (fun x : ℝ => cutoffLocalization sys m u.toFun x *
      Complex.exp (-(Complex.I * (freq (sys.T m) n : ℝ) * (x : ℝ)))) :=
    (cutoffLocalization_continuous sys m u).mul (by fun_prop)
  exact hc.integrable_of_hasCompactSupport
    ((cutoffLocalization_hasCompactSupport sys m u).mul_right)

lemma cellFourierCoeff_sub {σ : ℝ} (sys : GevreyCutoffSystem σ) (m : ℕ) (u v : SmoothLocal) (n : ℤ) :
    cellFourierCoeff (sys.T m) (cutoffLocalization sys m (fun x => u.toFun x - v.toFun x)) n =
      cellFourierCoeff (sys.T m) (cutoffLocalization sys m u.toFun) n -
      cellFourierCoeff (sys.T m) (cutoffLocalization sys m v.toFun) n := by
  unfold cellFourierCoeff
  rw [← mul_sub, ← MeasureTheory.integral_sub (cellFourierCoeff_integrable sys m u n)
    (cellFourierCoeff_integrable sys m v n)]
  congr 2
  funext x
  simp only [cutoffLocalization]
  ring

/-- The coordinate of the embedding: coefficients of `ζ_m u` as an element of the Hilbert carrier. -/
noncomputable def localCoords {σ : ℝ} (sys : GevreyCutoffSystem σ) (w : PositiveWeight)
    (u : LocalSpace sys w) (m : ℕ) : WeightedCircle w (sys.T m) :=
  (⟨cellFourierCoeff (sys.T m) (cutoffLocalization sys m u.1.toFun),
    (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _ (fun n => w.nonneg _) _).2
      (summable_of_coeffNormSq_lt_top w (sys.T m) _ (u.2 m))⟩ :
    NlsGge.Pilot.weightedSubmodule (fun n : ℤ => w.toFun (freq (sys.T m) n)))

lemma localCoords_apply {σ : ℝ} (sys : GevreyCutoffSystem σ) (w : PositiveWeight)
    (u : LocalSpace sys w) (m : ℕ) (n : ℤ) :
    ((localCoords sys w u m : WeightedCircle w (sys.T m)) : ℤ → ℂ) n =
      cellFourierCoeff (sys.T m) (cutoffLocalization sys m u.1.toFun) n := rfl

/-- The seminorms of the local space are exactly the coordinate norms. -/
theorem localCoords_dist {σ : ℝ} (sys : GevreyCutoffSystem σ) (w : PositiveWeight)
    (u v : LocalSpace sys w) (m : ℕ) :
    localDistSq sys w m u.1 v.1 = ENNReal.ofReal (‖localCoords sys w u m - localCoords sys w v m‖ ^ 2) := by
  rw [← coeffNormSq_eq]
  unfold localDistSq cellWeightedNormSq coeffNormSq
  refine tsum_congr fun n => ?_
  have : ((localCoords sys w u m - localCoords sys w v m : WeightedCircle w (sys.T m)) : ℤ → ℂ) n =
      cellFourierCoeff (sys.T m) (cutoffLocalization sys m (fun x => u.1.toFun x - v.1.toFun x)) n := by
    rw [cellFourierCoeff_sub]
    rfl
  rw [this]

lemma localCoords_ball {σ : ℝ} (sys : GevreyCutoffSystem σ) (w : PositiveWeight)
    (m : ℕ) (v : LocalSpace sys w) {ε : ℝ} (hε : 0 < ε) :
    {u : LocalSpace sys w | localDistSq sys w m u.1 v.1 < ENNReal.ofReal (ε ^ 2)} =
      {u | dist (localCoords sys w u m) (localCoords sys w v m) < ε} := by
  ext u
  simp only [Set.mem_setOf_eq, localCoords_dist, dist_eq_norm]
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  constructor
  · intro h
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h
  · intro h
    exact pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)

/-- Product embedding of the local space. -/
noncomputable def localEmbedding {σ : ℝ} (sys : GevreyCutoffSystem σ) (w : PositiveWeight)
    (u : LocalSpace sys w) : ∀ m : ℕ, WeightedCircle w (sys.T m) := fun m => localCoords sys w u m

/-- The declared seminorm topology is induced from the product of the cutoff Hilbert spaces. -/
theorem localCoords_isInducing {σ : ℝ} (sys : GevreyCutoffSystem σ) (w : PositiveWeight) :
    Topology.IsInducing (localEmbedding sys w) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · -- continuity of the embedding for the declared topology
    rw [← continuous_iff_le_induced]
    refine continuous_pi fun m => ?_
    rw [continuous_def]
    intro O hO
    rw [isOpen_iff_forall_mem_open]
    intro u0 hu0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO _ hu0
    refine ⟨{u : LocalSpace sys w | localDistSq sys w m u.1 u0.1 < ENNReal.ofReal (ε ^ 2)}, ?_, ?_, ?_⟩
    · intro u hu
      rw [localCoords_ball sys w m u0 hε] at hu
      exact hball hu
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨m, u0, ε, hε, rfl⟩
    · change localDistSq sys w m u0.1 u0.1 < _
      rw [localCoords_dist]
      simpa using ENNReal.ofReal_pos.mpr (by positivity : 0 < ε ^ 2)
  · -- every defining ball is open in the induced topology
    refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
    rintro B ⟨m, v, ε, hε, rfl⟩
    rw [localCoords_ball sys w m v hε]
    refine ⟨(fun x : ∀ m, WeightedCircle w (sys.T m) => x m) ⁻¹'
      Metric.ball (localCoords sys w v m) ε, ?_, rfl⟩
    exact (Metric.isOpen_ball).preimage (continuous_apply m)

end NlsGge.InfiniteVolume
