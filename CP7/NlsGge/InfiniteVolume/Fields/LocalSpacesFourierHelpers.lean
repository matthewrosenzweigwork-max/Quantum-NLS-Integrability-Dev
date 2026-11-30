import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.InfiniteVolume.Fields.LogWeighted
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportReconstruction
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportLocalization
import NlsGge.Signed.PeriodicGaussian
import NlsGge.InfiniteVolume.Fields.LocalSpacesPolishHelpers
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.UniformSpace.Cauchy

/-!
Fourier bridge for fields supported strictly inside a period cell.  The lift
to `AddCircle` keeps the original cell origin, while the project coefficients
use the all-line normalization.  The bridge below identifies those exact
coefficients, including their phase and square-root period factors.
-/

set_option autoImplicit false
open Filter MeasureTheory
open TopologicalSpace
open scoped ContDiff ENNReal Topology Uniformity
open NlsGge.InfiniteVolume.Analysis
open NlsGge.Thermodynamic.LogReconstruction

namespace NlsGge.InfiniteVolume

/-- The continuous periodic extension of a field from one closed period cell. -/
noncomputable def cellPeriodicLift (T a : ℝ) (hT : 0 < T) (f : ℝ → ℂ) : ℝ → ℂ := by
  letI : Fact (0 < T) := ⟨hT⟩
  exact fun x => AddCircle.liftIoc T a f (x : AddCircle T)

theorem cellPeriodicLift_continuous (T a : ℝ) (hT : 0 < T) (f : ℝ → ℂ)
    (hend : f a = f (a + T)) (hcont : ContinuousOn f (Set.Icc a (a + T))) :
    Continuous (cellPeriodicLift T a hT f) := by
  letI : Fact (0 < T) := ⟨hT⟩
  exact (AddCircle.liftIoc_continuous hend hcont).comp continuous_quotient_mk'

theorem cellPeriodicLift_periodic (T a : ℝ) (hT : 0 < T) (f : ℝ → ℂ) :
    Function.Periodic (cellPeriodicLift T a hT f) T := by
  letI : Fact (0 < T) := ⟨hT⟩
  intro x
  simp [cellPeriodicLift, AddCircle.coe_add_period]

theorem cellPeriodicLift_eq_of_mem_Ioo (T a : ℝ) (hT : 0 < T) (f : ℝ → ℂ)
    {x : ℝ} (hx : x ∈ Set.Ioo a (a + T)) :
    cellPeriodicLift T a hT f x = f x := by
  letI : Fact (0 < T) := ⟨hT⟩
  exact AddCircle.liftIoc_coe_apply (Set.Ioo_subset_Ioc_self hx)

/-- The project Fourier coefficients of the periodic lift are the all-line
cell coefficients whenever the original field is supported in that cell. -/
theorem periodicFourierCoeff_cellPeriodicLift (T a : ℝ) (hT : 0 < T)
    (f : ℝ → ℂ) (hs : Function.support f ⊆ Set.Ioo a (a + T)) (n : ℤ) :
    periodicFourierCoeff T (cellPeriodicLift T a hT f) n = cellFourierCoeff T f n := by
  let phase : ℝ → ℂ := fun x => Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℂ)))
  have hphase : Function.Periodic phase T := by
    intro x
    have harg : -(Complex.I * (freq T n : ℝ) * ((x + T : ℝ) : ℂ)) =
        -(Complex.I * (freq T n : ℝ) * (x : ℂ)) +
          (((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      unfold freq
      push_cast
      have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      field_simp [hT']
      ring
    change Complex.exp (-(Complex.I * (freq T n : ℝ) * ((x + T : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℂ)))
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    simp
  have hprod : Function.Periodic
      (fun x => cellPeriodicLift T a hT f x * phase x) T :=
    (cellPeriodicLift_periodic T a hT f).mul hphase
  have hshift : (∫ x in (0 : ℝ)..T,
      cellPeriodicLift T a hT f x * phase x) =
      (∫ x in a..a + T, cellPeriodicLift T a hT f x * phase x) :=
    by simpa only [zero_add] using hprod.intervalIntegral_add_eq 0 a
  have hlocal : (Set.Ioo a (a + T)).EqOn
      (fun x => cellPeriodicLift T a hT f x * phase x)
      (fun x => f x * phase x) := by
    intro x hx
    change cellPeriodicLift T a hT f x * phase x = f x * phase x
    rw [cellPeriodicLift_eq_of_mem_Ioo T a hT f hx]
  have hcell : (∫ x in a..a + T,
      cellPeriodicLift T a hT f x * phase x) =
      (∫ x in a..a + T, f x * phase x) :=
    intervalIntegral.integral_congr_Ioo_of_le (le_add_of_nonneg_right hT.le) hlocal
  have hsprod : Function.support (fun x => f x * phase x) ⊆ Set.Ioc a (a + T) := by
    intro x hx
    have hfx : f x ≠ 0 := by
      intro hzero
      exact hx (by simp [hzero])
    exact Set.Ioo_subset_Ioc_self (hs hfx)
  have hline : (∫ x in a..a + T, f x * phase x) =
      ∫ x : ℝ, f x * phase x :=
    intervalIntegral.integral_eq_integral_of_support_subset hsprod
  unfold periodicFourierCoeff cellFourierCoeff
  change (((Real.sqrt T : ℝ) : ℂ)⁻¹) *
      (∫ x in (0 : ℝ)..T, cellPeriodicLift T a hT f x * phase x) =
    (((Real.sqrt T : ℝ) : ℂ)⁻¹) * (∫ x : ℝ, f x * phase x)
  rw [hshift, hcell, hline]

theorem localCellFourierCoeff_sub (T : ℝ) (f g : ℝ → ℂ)
    (hf : Continuous f) (hcf : HasCompactSupport f)
    (hg : Continuous g) (hcg : HasCompactSupport g) (n : ℤ) :
    cellFourierCoeff T (fun x => f x - g x) n =
      cellFourierCoeff T f n - cellFourierCoeff T g n := by
  let phase : ℝ → ℂ := fun x => Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℂ)))
  have hphase : Continuous phase := by fun_prop
  have hfi : Integrable (fun x => f x * phase x) :=
    (hf.mul hphase).integrable_of_hasCompactSupport hcf.mul_right
  have hgi : Integrable (fun x => g x * phase x) :=
    (hg.mul hphase).integrable_of_hasCompactSupport hcg.mul_right
  unfold cellFourierCoeff
  have hmul (x : ℝ) : (f x - g x) * phase x = f x * phase x - g x * phase x := sub_mul _ _ _
  simp only [phase, hmul]
  rw [integral_sub hfi hgi]
  ring

/-- Fourier coordinate of the m-th cutoff of a local field. -/
noncomputable def localCircleCoordinate {σ : ℝ} (sys : GevreyCutoffSystem σ)
    (w : PositiveWeight) (u : LocalSpace sys w) (m : ℕ) :
    WeightedCircle w (sys.T m) := by
  let c : ℤ → ℂ := cellFourierCoeff (sys.T m)
    (cutoffLocalization sys m u.1.toFun)
  have hfinite : coeffNormSq w (sys.T m) c < ⊤ := by
    simpa [c, localNormSq, cellWeightedNormSq, cutoffLocalization] using u.2 m
  have hsum := summable_of_coeffNormSq_lt_top w (sys.T m) c hfinite
  have hmem : c ∈ NlsGge.Pilot.weightedSubmodule
      (fun n : ℤ => w.toFun (freq (sys.T m) n)) :=
    (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _
      (fun n => (w.nonneg _)) _).2 hsum
  exact (⟨c, hmem⟩ : NlsGge.Pilot.weightedSubmodule _)

theorem localCircleCoordinate_apply {σ : ℝ} (sys : GevreyCutoffSystem σ)
    (w : PositiveWeight) (u : LocalSpace sys w) (m : ℕ) (n : ℤ) :
    ((localCircleCoordinate sys w u m : ℤ → ℂ) n) =
      cellFourierCoeff (sys.T m) (cutoffLocalization sys m u.1.toFun) n := rfl

/-- Every logarithmic coefficient sequence lies in a fixed, polynomially
weaker convex-reference circle carrier. The sequence itself is unchanged. -/
theorem logWeightedCircle_to_convexCircle
    {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hsc : NlsGge.Signed.IsConvexReference p b sc) (q T : ℝ)
    (c : LogWeightedCircle (NlsGge.Signed.evenSeries sc)
      (hsc.evenSeries_pos hp) q T) :
    ∃ cP : WeightedCircle
      (NlsGge.InfiniteVolume.convexSobolevWeight hp hsc (|q| + 1 / 2)) T,
      (cP : ℤ → ℂ) = (c : ℤ → ℂ) := by
  let hS := hsc.evenSeries_pos hp
  let wLog := logSobolevWeight (NlsGge.Signed.evenSeries sc) hS q
  let wPoly := NlsGge.InfiniteVolume.convexSobolevWeight hp hsc (|q| + 1 / 2)
  let C : ℝ := (Real.exp 1 + 1) ^ |q|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hcmp (n : ℤ) :
      wPoly.toFun (freq T n) ≤ C * wLog.toFun (freq T n) := by
    simpa [C, wPoly, wLog, hS, NlsGge.InfiniteVolume.convexSobolevWeight] using
      sobolevWeight_le_logWeight (NlsGge.Signed.evenSeries sc) hS q (freq T n)
  have hlog := NlsGge.Pilot.weightedHilbert_hasSum
    (fun n : ℤ => wLog.toFun (freq T n)) c
  have hsum : Summable
      (fun n : ℤ => wPoly.toFun (freq T n) * ‖(c : ℤ → ℂ) n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (wPoly.nonneg _) (sq_nonneg _)) (fun n => ?_)
      (hlog.summable.mul_left C)
    calc
      wPoly.toFun (freq T n) * ‖(c : ℤ → ℂ) n‖ ^ 2 ≤
          C * (wLog.toFun (freq T n) * ‖(c : ℤ → ℂ) n‖ ^ 2) :=
        (mul_le_mul_of_nonneg_right (hcmp n) (sq_nonneg _)).trans_eq (by ring)
      _ = C * (wLog.toFun (freq T n) * ‖(c : ℤ → ℂ) n‖ ^ 2) := rfl
  have hmem := (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _
    (fun n => wPoly.nonneg _) _).2 hsum
  let cP : WeightedCircle wPoly T :=
    (⟨(c : ℤ → ℂ), hmem⟩ : NlsGge.Pilot.weightedSubmodule
      (fun n : ℤ => wPoly.toFun (freq T n)))
  exact ⟨cP, rfl⟩

/-- A convex-reference Fourier coordinate recovers the continuous zero
extension on its containing period cell. This is the reconstruction bridge
used before applying an ST-07 multiplier to local coordinates. -/
theorem convexFieldOfCoeffs_eq_cellPeriodicLift
    {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hsc : NlsGge.Signed.IsConvexReference p b sc) (s T a : ℝ) (hT : 0 < T)
    (f : ℝ → ℂ) (hf : Continuous f)
    (hcell : Function.support f ⊆ Set.Ioo a (a + T))
    (c : WeightedCircle (NlsGge.InfiniteVolume.convexSobolevWeight hp hsc s) T)
    (hc : (c : ℤ → ℂ) = cellFourierCoeff T f) :
    NlsGge.InfiniteVolume.convexFieldOfCoeffs hp hb hsc s hT c =
      cellPeriodicLift T a hT f := by
  let fper := cellPeriodicLift T a hT f
  have ha : f a = 0 := by
    by_contra hne
    have hs : a ∈ Function.support f := by
      change f a ≠ 0
      exact hne
    have : a ∈ Set.Ioo a (a + T) := hcell hs
    simpa using this
  have hbnd : f (a + T) = 0 := by
    by_contra hne
    have hs : a + T ∈ Function.support f := by
      change f (a + T) ≠ 0
      exact hne
    have : a + T ∈ Set.Ioo a (a + T) := hcell hs
    simpa using this
  have hcoeff : periodicFourierCoeff T fper = (c : ℤ → ℂ) := by
    funext n
    rw [periodicFourierCoeff_cellPeriodicLift T a hT f hcell n, hc]
  have hnorm : periodicWeightedNormSq
      (NlsGge.InfiniteVolume.convexSobolevWeight hp hsc s) T fper =
      ENNReal.ofReal (‖c‖ ^ 2) := by
    change coeffNormSq (NlsGge.InfiniteVolume.convexSobolevWeight hp hsc s) T
      (periodicFourierCoeff T fper) = _
    rw [hcoeff]
    exact coeffNormSq_eq _ _ c
  have hfinite : periodicWeightedNormSq
      (NlsGge.InfiniteVolume.convexSobolevWeight hp hsc s) T fper < ⊤ := by
    rw [hnorm]
    exact ENNReal.ofReal_lt_top
  obtain ⟨c', hc', hrealize⟩ :=
    NlsGge.InfiniteVolume.convexFieldOfCoeffs_realizes hp hb hsc s hT fper
      (cellPeriodicLift_continuous T a hT f (by rw [ha, hbnd]) hf.continuousOn)
      (cellPeriodicLift_periodic T a hT f) hfinite
  have hcc : c' = c := by
    apply Subtype.ext
    funext n
    rw [hc', hcoeff]
  simpa [fper, hcc] using hrealize

/-- Difference of local Fourier coordinates records exactly the local
seminorm of the difference field. -/
theorem localDistSq_eq_coordinateDistSq {σ : ℝ} (sys : GevreyCutoffSystem σ)
    (w : PositiveWeight) (u v : LocalSpace sys w) (m : ℕ) :
    localDistSq sys w m u.1 v.1 =
      ENNReal.ofReal (‖localCircleCoordinate sys w u m -
        localCircleCoordinate sys w v m‖ ^ 2) := by
  have hu : ContDiff ℝ ∞ u.1.toFun :=
    contDiffOn_univ.mp (by simpa using u.1.contDiffOn)
  have hv : ContDiff ℝ ∞ v.1.toFun :=
    contDiffOn_univ.mp (by simpa using v.1.contDiffOn)
  have hcu : Continuous (cutoffLocalization sys m u.1.toFun) := by
    change Continuous (fun x => (sys.ζ m x : ℂ) * u.1.toFun x)
    exact (Complex.continuous_ofReal.comp (sys.smooth m).continuous).mul hu.continuous
  have hcv : Continuous (cutoffLocalization sys m v.1.toFun) := by
    change Continuous (fun x => (sys.ζ m x : ℂ) * v.1.toFun x)
    exact (Complex.continuous_ofReal.comp (sys.smooth m).continuous).mul hv.continuous
  have hccu : HasCompactSupport (cutoffLocalization sys m u.1.toFun) := by
    change HasCompactSupport (fun x => sys.ζ m x • u.1.toFun x)
    exact (sys.compact m).smul_right
  have hccv : HasCompactSupport (cutoffLocalization sys m v.1.toFun) := by
    change HasCompactSupport (fun x => sys.ζ m x • v.1.toFun x)
    exact (sys.compact m).smul_right
  have hcut : (fun x => cutoffLocalization sys m u.1.toFun x -
      cutoffLocalization sys m v.1.toFun x) =
      cutoffLocalization sys m (fun x => u.1.toFun x - v.1.toFun x) := by
    funext x
    simp only [cutoffLocalization]
    ring
  have hseq : ((localCircleCoordinate sys w u m -
      localCircleCoordinate sys w v m : WeightedCircle w (sys.T m)) : ℤ → ℂ) =
      cellFourierCoeff (sys.T m)
        (cutoffLocalization sys m (fun x => u.1.toFun x - v.1.toFun x)) := by
    funext n
    change (localCircleCoordinate sys w u m : ℤ → ℂ) n -
      (localCircleCoordinate sys w v m : ℤ → ℂ) n = _
    rw [localCircleCoordinate_apply, localCircleCoordinate_apply]
    calc
      _ = cellFourierCoeff (sys.T m)
          (fun x => cutoffLocalization sys m u.1.toFun x -
            cutoffLocalization sys m v.1.toFun x) n := by
              symm
              exact localCellFourierCoeff_sub (sys.T m)
                (cutoffLocalization sys m u.1.toFun)
                (cutoffLocalization sys m v.1.toFun) hcu hccu hcv hccv n
      _ = cellFourierCoeff (sys.T m)
          (cutoffLocalization sys m (fun x => u.1.toFun x - v.1.toFun x)) n := by
              rw [hcut]
  change coeffNormSq w (sys.T m)
      (cellFourierCoeff (sys.T m)
        (cutoffLocalization sys m (fun x => u.1.toFun x - v.1.toFun x))) = _
  rw [← hseq]
  exact coeffNormSq_eq w (sys.T m)
    (localCircleCoordinate sys w u m - localCircleCoordinate sys w v m)

lemma localCircleCoordinate_ball {σ : ℝ} (sys : GevreyCutoffSystem σ)
    (w : PositiveWeight) (m : ℕ) (v : LocalSpace sys w) {ε : ℝ} (hε : 0 < ε) :
    {u : LocalSpace sys w | localDistSq sys w m u.1 v.1 < ENNReal.ofReal (ε ^ 2)} =
      {u | dist (localCircleCoordinate sys w u m)
        (localCircleCoordinate sys w v m) < ε} := by
  ext u
  simp only [Set.mem_setOf_eq, localDistSq_eq_coordinateDistSq, dist_eq_norm]
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  constructor
  · intro h
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h
  · intro h
    exact pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)

/-- Every cutoff Fourier coordinate is continuous for the source seminorm
topology; its inverse images of metric balls are exactly the declared local
seminorm balls. -/
theorem continuous_localCircleCoordinate {σ : ℝ} (sys : GevreyCutoffSystem σ)
    (w : PositiveWeight) (m : ℕ) :
    Continuous (fun u : LocalSpace sys w => localCircleCoordinate sys w u m) := by
  rw [continuous_def]
  intro O hO
  rw [isOpen_iff_forall_mem_open]
  intro u₀ hu₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO _ hu₀
  refine ⟨{u : LocalSpace sys w |
    localDistSq sys w m u.1 u₀.1 < ENNReal.ofReal (ε ^ 2)}, ?_, ?_, ?_⟩
  · intro u hu
    rw [localCircleCoordinate_ball sys w m u₀ hε] at hu
    exact hball hu
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨m, u₀, ε, hε, rfl⟩
  · change localDistSq sys w m u₀.1 u₀.1 < ENNReal.ofReal (ε ^ 2)
    rw [localDistSq_eq_coordinateDistSq]
    simp only [sub_self, norm_zero, zero_pow, ENNReal.ofReal_zero]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by
      simpa using sq_pos_of_pos hε)

/-- Each concrete weighted Fourier circle is a separable complete Hilbert
space.  The isometry to the countable `ℓ²` carrier supplies separability. -/
theorem lp_two_complex_separableSpace :
    SeparableSpace (lp (fun _ : ℤ => ℂ) 2) := by
  set S : Set (lp (fun _ : ℤ => ℂ) 2) :=
    Set.range (fun i : ℤ => lp.single (E := fun _ : ℤ => ℂ) 2 i (1 : ℂ))
  have hS : IsSeparable S := (Set.countable_range _).isSeparable
  have hspan : IsSeparable (Submodule.span ℂ S : Set (lp (fun _ : ℤ => ℂ) 2)) :=
    hS.span
  have hcl : closure (Submodule.span ℂ S : Set (lp (fun _ : ℤ => ℂ) 2)) =
      Set.univ := by
    refine Set.eq_univ_of_forall (fun f => ?_)
    have hf := lp.hasSum_single (E := fun _ : ℤ => ℂ) (p := 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f
    refine mem_closure_of_tendsto hf (Filter.Eventually.of_forall (fun s => ?_))
    refine Submodule.sum_mem _ (fun i _ => ?_)
    have e : lp.single (E := fun _ : ℤ => ℂ) 2 i (f i) =
        (f i) • lp.single (E := fun _ : ℤ => ℂ) 2 i (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← isSeparable_univ_iff, ← hcl]
  exact isSeparable_closure.2 hspan

theorem lp_two_complex_secondCountable :
    SecondCountableTopology (lp (fun _ : ℤ => ℂ) 2) := by
  haveI := lp_two_complex_separableSpace
  infer_instance

theorem polishSpace_weightedCircle (w : PositiveWeight) (T : ℝ) :
    PolishSpace (WeightedCircle w T) := by
  let e := NlsGge.Pilot.weightedIsometry
    (fun n : ℤ => w.toFun (freq T n))
  letI : Countable ℤ := inferInstance
  letI : SecondCountableTopology ℂ := inferInstance
  letI : SecondCountableTopology (lp (fun _ : ℤ => ℂ) 2) :=
    lp_two_complex_secondCountable
  letI : SecondCountableTopology (WeightedCircle w T) :=
    e.toHomeomorph.secondCountableTopology
  letI : CompleteSpace (WeightedCircle w T) := inferInstance
  letI : Filter.IsCountablyGenerated (𝓤 (WeightedCircle w T)) := inferInstance
  letI : T0Space (WeightedCircle w T) := inferInstance
  exact
    { toSecondCountableTopology := inferInstance
      toIsCompletelyMetrizableSpace :=
        @TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable
          (WeightedCircle w T) inferInstance inferInstance inferInstance inferInstance }

/-- The closed compatible-array space generated by any continuous weighted
circle restriction maps is Polish. -/
theorem polishSpace_weightedCutoffArray {σ : ℝ} (sys : GevreyCutoffSystem σ)
    (w : PositiveWeight)
    (A : ∀ m, WeightedCircle w (sys.T (m + 1)) →L[ℂ] WeightedCircle w (sys.T m)) :
    PolishSpace {c : ∀ m, WeightedCircle w (sys.T m) //
      cutoffArrayCompatible (fun m x => A m x) c} := by
  letI : ∀ m, PolishSpace (WeightedCircle w (sys.T m)) :=
    fun m => polishSpace_weightedCircle w (sys.T m)
  exact polishSpace_cutoffArrayCompatible (fun m x => A m x)
    (fun m => (A m).continuous)

/-- ST-07's approved cross-circle multiplication clause, specialized exactly
to adjacent cutoffs, is the only external premise in the polynomial compatible
array Polish result.  Its coefficient identity is retained to make the chosen
maps usable by the subsequent source reconstruction. -/
theorem polishSpace_weightedCutoffArray_of_ST07
    {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (sys : GevreyCutoffSystem σ) (s : ℝ)
    (hST07 : ∀ m : ℕ, ∃ A :
        WeightedCircle (NlsGge.InfiniteVolume.convexSobolevWeight
          (lt_trans (by norm_num) hp) hsc s) (sys.T (m + 1)) →L[ℂ]
        WeightedCircle (NlsGge.InfiniteVolume.convexSobolevWeight
          (lt_trans (by norm_num) hp) hsc s) (sys.T m),
      ∀ (c : WeightedCircle (NlsGge.InfiniteVolume.convexSobolevWeight
            (lt_trans (by norm_num) hp) hsc s) (sys.T (m + 1))) (n : ℤ),
        ((A c : ℤ → ℂ) n) = cellFourierCoeff (sys.T m)
          (fun x => (sys.ζ m x : ℂ) *
            NlsGge.InfiniteVolume.convexFieldOfCoeffs
              (lt_trans (by norm_num) hp) hb hsc s (sys.T_pos (m + 1)) c x) n) :
    PolishSpace {c : ∀ m, WeightedCircle
        (NlsGge.InfiniteVolume.convexSobolevWeight
          (lt_trans (by norm_num) hp) hsc s) (sys.T m) //
      cutoffArrayCompatible (fun m x => (Classical.choose (hST07 m)) x) c} := by
  let A : ∀ m, WeightedCircle
      (NlsGge.InfiniteVolume.convexSobolevWeight
        (lt_trans (by norm_num) hp) hsc s) (sys.T (m + 1)) →L[ℂ]
      WeightedCircle (NlsGge.InfiniteVolume.convexSobolevWeight
        (lt_trans (by norm_num) hp) hsc s) (sys.T m) :=
    fun m => Classical.choose (hST07 m)
  exact polishSpace_weightedCutoffArray sys
    (NlsGge.InfiniteVolume.convexSobolevWeight
      (lt_trans (by norm_num) hp) hsc s) A

/-- The source's ST-07 cross-circle multiplier clause, kept as an explicit
hypothesis rather than imported as a production theorem. This fixed-cell form
also handles a cutoff from a different exhaustion, whose source circle length
and containing target cell are prescribed independently. -/
theorem localWeighted_supported_multiplier_in_cell_of_ST07
    {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    (hσ₁ : 1 < σ) (hσp : σ < p / 2) {sc : ℕ → ℝ}
    (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (sys : GevreyCutoffSystem σ) (s : ℝ) (χ : ℝ → ℝ)
    (hχ : IsGevrey σ χ) (hχc : HasCompactSupport χ)
    (T a : ℝ) (hT : 0 < T) (hχcell : tsupport χ ⊆ Set.Ioo a (a + T))
    (hST07 : ∀ (ψ : ℝ → ℝ), IsGevrey σ ψ → HasCompactSupport ψ →
      ∀ (T L : ℝ) (hT : 0 < T) (hL : 0 < L),
        (∃ a : ℝ, tsupport ψ ⊆ Set.Ioo a (a + T)) →
        ∀ t h : ℝ,
          ∃ A : WeightedCircle
              (NlsGge.InfiniteVolume.convexSobolevWeight
                (lt_trans (by norm_num) hp) hsc t) L →L[ℂ]
              WeightedCircle
              (NlsGge.InfiniteVolume.convexSobolevWeight
                (lt_trans (by norm_num) hp) hsc t) T,
            ∀ (c : WeightedCircle
                (NlsGge.InfiniteVolume.convexSobolevWeight
                  (lt_trans (by norm_num) hp) hsc t) L) (n : ℤ),
              ((A c : ℤ → ℂ) n) = cellFourierCoeff T
                (fun x => (ψ x : ℂ) *
                  NlsGge.InfiniteVolume.convexFieldOfCoeffs
                    (lt_trans (by norm_num) hp) hb hsc t hL c (x + h)) n) :
    ∃ F : LocalSpace sys
          (NlsGge.InfiniteVolume.convexSobolevWeight
            (lt_trans (by norm_num) hp) hsc s) →
          SupportedWeightedCircle
            (NlsGge.InfiniteVolume.convexSobolevWeight
              (lt_trans (by norm_num) hp) hsc s) T a,
      Continuous F ∧
      ∀ (u : LocalSpace sys
          (NlsGge.InfiniteVolume.convexSobolevWeight
            (lt_trans (by norm_num) hp) hsc s)) (n : ℤ),
        ((F u).1 : ℤ → ℂ) n = cellFourierCoeff T
          (fun x => (χ x : ℂ) * u.1.toFun x) n := by
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.exists_norm_le
  let N : ℕ := ⌈R⌉₊ + 1
  let m : ℕ := N
  have hNpos : 0 < (N : ℝ) := by
    dsimp [N]
    positivity
  have hχbound : ∀ x ∈ tsupport χ, |x| < (N : ℝ) := by
    intro x hx
    have hxR : |x| ≤ R := by
      simpa [Real.norm_eq_abs] using hR x hx
    have hceil : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have hceilN : (⌈R⌉₊ : ℝ) < (N : ℝ) := by
      dsimp [N]
      push_cast
      linarith
    exact lt_of_le_of_lt (hxR.trans hceil) hceilN
  let w : PositiveWeight :=
    NlsGge.InfiniteVolume.convexSobolevWeight hp₀ hsc s
  have hL : 0 < sys.T m := sys.T_pos m
  obtain ⟨a₀, hcell₀⟩ := sys.cell m
  obtain ⟨A, hA⟩ := hST07 χ hχ hχc T (sys.T m) hT hL
    ⟨a, hχcell⟩ s 0
  have hlocalSupport (u : LocalSpace sys w) :
      Function.support (cutoffLocalization sys m u.1.toFun) ⊆
        Set.Ioo a₀ (a₀ + sys.T m) := by
    intro x hx
    have hζ : sys.ζ m x ≠ 0 := by
      intro hzero
      apply hx
      simp [cutoffLocalization, hzero]
    exact hcell₀ (subset_tsupport (sys.ζ m) hζ)
  have hlocalContinuous (u : LocalSpace sys w) :
      Continuous (cutoffLocalization sys m u.1.toFun) := by
    change Continuous (fun x => (sys.ζ m x : ℂ) * u.1.toFun x)
    exact (Complex.ofRealCLM.continuous.comp (sys.smooth m).continuous).mul
      (SmoothField.contDiff_toFun u.1).continuous
  have hrec (u : LocalSpace sys w) :
      NlsGge.InfiniteVolume.convexFieldOfCoeffs hp₀ hb hsc s hL
          (localCircleCoordinate sys w u m) =
        cellPeriodicLift (sys.T m) a₀ hL
          (cutoffLocalization sys m u.1.toFun) :=
    convexFieldOfCoeffs_eq_cellPeriodicLift hp₀ hb hsc s (sys.T m) a₀ hL
      (cutoffLocalization sys m u.1.toFun) (hlocalContinuous u) (hlocalSupport u)
      (localCircleCoordinate sys w u m)
      (funext fun n => localCircleCoordinate_apply sys w u m n)
  have hmul (u : LocalSpace sys w) :
      (fun x => (χ x : ℂ) *
        NlsGge.InfiniteVolume.convexFieldOfCoeffs hp₀ hb hsc s hL
          (localCircleCoordinate sys w u m) x) =
      (fun x => (χ x : ℂ) * u.1.toFun x) := by
    funext x
    by_cases hχx : χ x = 0
    · simp [hχx]
    · have hxχ : x ∈ tsupport χ := subset_tsupport χ hχx
      have hxbound := hχbound x hxχ
      have hζone : sys.ζ m x = 1 := by
        apply sys.eq_one
        simpa [m] using hxbound.le
      have hζmem : x ∈ Function.support (sys.ζ m) := by
        change sys.ζ m x ≠ 0
        rw [hζone]
        norm_num
      have hxcell : x ∈ Set.Ioo a₀ (a₀ + sys.T m) :=
        hcell₀ (subset_tsupport (sys.ζ m) hζmem)
      rw [hrec, cellPeriodicLift_eq_of_mem_Ioo (sys.T m) a₀ hL
        (cutoffLocalization sys m u.1.toFun) hxcell]
      simp [cutoffLocalization, hζone]
  have hχcomplexCompact :
      HasCompactSupport (fun x => (χ x : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact hχc.isCompact
    intro x hx
    change (χ x : ℂ) ≠ 0 at hx
    have hχx : χ x ≠ 0 := by
      intro hz
      apply hx
      simp [hz]
    exact subset_tsupport χ hχx
  let F : LocalSpace sys w → SupportedWeightedCircle w T a := fun u => by
    refine ⟨A (localCircleCoordinate sys w u m), ?_⟩
    refine ⟨(fun x => (χ x : ℂ) * u.1.toFun x), ?_, ?_, ?_, ?_⟩
    · exact (Complex.ofRealCLM.contDiff.comp hχ.1).mul
        (SmoothField.contDiff_toFun u.1)
    · exact hχcomplexCompact.mul_right
    · have hts : tsupport (fun x => (χ x : ℂ) * u.1.toFun x) ⊆ tsupport χ := by
        change tsupport (fun x => (χ x : ℂ) * u.1.toFun x) ⊆ tsupport χ
        apply closure_mono
        intro x hx
        change (χ x : ℂ) * u.1.toFun x ≠ 0 at hx
        have hχx : χ x ≠ 0 := by
          intro hz
          apply hx
          simp [hz]
        exact hχx
      exact hts.trans hχcell
    · intro n
      have hAn := hA (localCircleCoordinate sys w u m) n
      have hAn' :
          ((A (localCircleCoordinate sys w u m) : ℤ → ℂ) n) =
            cellFourierCoeff T
              (fun x => (χ x : ℂ) *
                NlsGge.InfiniteVolume.convexFieldOfCoeffs hp₀ hb hsc s hL
                  (localCircleCoordinate sys w u m) x) n := by
        simpa only [add_zero] using hAn
      exact hAn'.trans
        (congrArg (fun f : ℝ → ℂ => cellFourierCoeff T f n) (hmul u))
  have hFcont : Continuous F := by
    apply Continuous.subtype_mk
    exact A.continuous.comp (continuous_localCircleCoordinate sys w m)
  have hFcoeff (u : LocalSpace sys w) (n : ℤ) :
      ((F u).1 : ℤ → ℂ) n =
        cellFourierCoeff T (fun x => (χ x : ℂ) * u.1.toFun x) n := by
    change ((A (localCircleCoordinate sys w u m) : ℤ → ℂ) n) = _
    have hAn := hA (localCircleCoordinate sys w u m) n
    have hAn' :
        ((A (localCircleCoordinate sys w u m) : ℤ → ℂ) n) =
          cellFourierCoeff T
            (fun x => (χ x : ℂ) *
              NlsGge.InfiniteVolume.convexFieldOfCoeffs hp₀ hb hsc s hL
                (localCircleCoordinate sys w u m) x) n := by
      simpa only [add_zero] using hAn
    exact hAn'.trans
      (congrArg (fun f : ℝ → ℂ => cellFourierCoeff T f n) (hmul u))
  refine ⟨F, hFcont, ?_⟩
  intro u n
  exact hFcoeff u n

/-- The source-facing existential-cell form of the ST-07 supported multiplier. -/
theorem localWeighted_supported_multiplier_of_ST07
    {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    (hσ₁ : 1 < σ) (hσp : σ < p / 2) {sc : ℕ → ℝ}
    (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (sys : GevreyCutoffSystem σ) (s : ℝ) (χ : ℝ → ℝ)
    (hχ : IsGevrey σ χ) (hχc : HasCompactSupport χ)
    (hST07 : ∀ (ψ : ℝ → ℝ), IsGevrey σ ψ → HasCompactSupport ψ →
      ∀ (T L : ℝ) (hT : 0 < T) (hL : 0 < L),
        (∃ a : ℝ, tsupport ψ ⊆ Set.Ioo a (a + T)) →
        ∀ t h : ℝ,
          ∃ A : WeightedCircle
              (NlsGge.InfiniteVolume.convexSobolevWeight
                (lt_trans (by norm_num) hp) hsc t) L →L[ℂ]
              WeightedCircle
              (NlsGge.InfiniteVolume.convexSobolevWeight
                (lt_trans (by norm_num) hp) hsc t) T,
            ∀ (c : WeightedCircle
                (NlsGge.InfiniteVolume.convexSobolevWeight
                  (lt_trans (by norm_num) hp) hsc t) L) (n : ℤ),
              ((A c : ℤ → ℂ) n) = cellFourierCoeff T
                (fun x => (ψ x : ℂ) *
                  NlsGge.InfiniteVolume.convexFieldOfCoeffs
                    (lt_trans (by norm_num) hp) hb hsc t hL c (x + h)) n) :
    ∃ (T : ℝ), 0 < T ∧ ∃ (a : ℝ),
      tsupport χ ⊆ Set.Ioo a (a + T) ∧
      ∃ F : LocalSpace sys
          (NlsGge.InfiniteVolume.convexSobolevWeight
            (lt_trans (by norm_num) hp) hsc s) →
          SupportedWeightedCircle
            (NlsGge.InfiniteVolume.convexSobolevWeight
              (lt_trans (by norm_num) hp) hsc s) T a,
        Continuous F ∧
        ∀ (u : LocalSpace sys
            (NlsGge.InfiniteVolume.convexSobolevWeight
              (lt_trans (by norm_num) hp) hsc s)) (n : ℤ),
          ((F u).1 : ℤ → ℂ) n = cellFourierCoeff T
            (fun x => (χ x : ℂ) * u.1.toFun x) n := by
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.exists_norm_le
  let N : ℕ := ⌈R⌉₊ + 1
  let T : ℝ := 2 * (N : ℝ)
  let a : ℝ := -(N : ℝ)
  have hT : 0 < T := by dsimp [T]; positivity
  have hχcell : tsupport χ ⊆ Set.Ioo a (a + T) := by
    intro x hx
    have hxR : |x| ≤ R := by simpa [Real.norm_eq_abs] using hR x hx
    have hceil : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have hceilN : (⌈R⌉₊ : ℝ) < (N : ℝ) := by
      dsimp [N]
      push_cast
      linarith
    rcases abs_lt.mp (lt_of_le_of_lt (hxR.trans hceil) hceilN) with ⟨hlo, hhi⟩
    constructor
    · dsimp [a]
      linarith
    · dsimp [a, T]
      linarith
  obtain ⟨F, hFcont, hFcoeff⟩ :=
    localWeighted_supported_multiplier_in_cell_of_ST07 hp hb hσ₁ hσp hsc sys s χ
      hχ hχc T a hT hχcell hST07
  exact ⟨T, hT, a, hχcell, F, hFcont, hFcoeff⟩

/-- The source's ST-08 logarithmic cross-circle matrix clause, retained as an
explicit helper hypothesis. Its HasSum output is carried alongside the field
identity; no ST-08 result theorem is imported. This fixed-cell form supports
cutoffs from a second exhaustion. -/
theorem localLogWeighted_supported_multiplier_in_cell_of_ST08
    {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    (hσ₁ : 1 < σ) (hσp : σ < p / 2) {sc : ℕ → ℝ}
    (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (sys : GevreyCutoffSystem σ) (q : ℝ) (χ : ℝ → ℝ)
    (hχ : IsGevrey σ χ) (hχc : HasCompactSupport χ)
    (T a : ℝ) (hT : 0 < T) (hχcell : tsupport χ ⊆ Set.Ioo a (a + T))
    (hST08 : ∀ (ψ : ℝ → ℝ), IsGevrey σ ψ → HasCompactSupport ψ →
      ∀ (T L : ℝ) (hT : 0 < T) (hL : 0 < L),
        (∃ a : ℝ, tsupport ψ ⊆ Set.Ioo a (a + T)) →
        ∀ q' h : ℝ,
          ∃ A : LogWeightedCircle (NlsGge.Signed.evenSeries sc)
              (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q' L →L[ℂ]
              LogWeightedCircle (NlsGge.Signed.evenSeries sc)
              (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q' T,
            (∀ (c : LogWeightedCircle (NlsGge.Signed.evenSeries sc)
                (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q' L) (m : ℤ),
              HasSum (fun n : ℤ =>
                (((Real.sqrt (L * T) : ℝ) : ℂ)⁻¹) *
                  NlsGge.Thermodynamic.LogGaussianLocalization.cutoffFourier ψ
                    (freq T m - freq L n) *
                  Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ)) *
                  (c : ℤ → ℂ) n)
                ((A c : ℤ → ℂ) m)) ∧
            (∀ (f : NlsGge.Signed.Periodic.SmoothPeriodic L)
                (c : LogWeightedCircle (NlsGge.Signed.evenSeries sc)
                  (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q' L),
              (c : ℤ → ℂ) =
                NlsGge.Signed.Periodic.smoothFourierCoefficients L f →
              ∀ m : ℤ, ((A c : ℤ → ℂ) m) =
                cellFourierCoeff T
                  (NlsGge.Thermodynamic.LogGaussianLocalization.localizedField
                    ψ h f.val.toFun) m)) :
    ∃ F : LocalSpace sys
          (logSobolevWeight (NlsGge.Signed.evenSeries sc)
            (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q) →
          SupportedWeightedCircle
            (logSobolevWeight (NlsGge.Signed.evenSeries sc)
              (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q) T a,
      Continuous F ∧
      ∀ (u : LocalSpace sys
          (logSobolevWeight (NlsGge.Signed.evenSeries sc)
            (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q)) (n : ℤ),
        ((F u).1 : ℤ → ℂ) n = cellFourierCoeff T
          (fun x => (χ x : ℂ) * u.1.toFun x) n := by
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let S : ℝ → ℝ := NlsGge.Signed.evenSeries sc
  let hS : ∀ r, 0 < S r := hsc.evenSeries_pos hp₀
  let wLog : PositiveWeight := logSobolevWeight S hS q
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.exists_norm_le
  let N : ℕ := ⌈R⌉₊ + 1
  let m : ℕ := N
  have hχbound : ∀ x ∈ tsupport χ, |x| < (N : ℝ) := by
    intro x hx
    have hxR : |x| ≤ R := by
      simpa [Real.norm_eq_abs] using hR x hx
    have hceil : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have hceilN : (⌈R⌉₊ : ℝ) < (N : ℝ) := by
      dsimp [N]
      push_cast
      linarith
    exact lt_of_le_of_lt (hxR.trans hceil) hceilN
  have hL : 0 < sys.T m := sys.T_pos m
  obtain ⟨a₀, hcell₀⟩ := sys.cell m
  obtain ⟨A, hAseries, hAfield⟩ := hST08 χ hχ hχc T (sys.T m) hT hL
    ⟨a, hχcell⟩ q 0
  have hlocalSupport (u : LocalSpace sys wLog) :
      Function.support (cutoffLocalization sys m u.1.toFun) ⊆
        Set.Ioo a₀ (a₀ + sys.T m) := by
    intro x hx
    have hζ : sys.ζ m x ≠ 0 := by
      intro hzero
      apply hx
      simp [cutoffLocalization, hzero]
    exact hcell₀ (subset_tsupport (sys.ζ m) hζ)
  have hlocalContinuous (u : LocalSpace sys wLog) :
      Continuous (cutoffLocalization sys m u.1.toFun) := by
    change Continuous (fun x => (sys.ζ m x : ℂ) * u.1.toFun x)
    exact (Complex.ofRealCLM.continuous.comp (sys.smooth m).continuous).mul
      (SmoothField.contDiff_toFun u.1).continuous
  let cPoly (u : LocalSpace sys wLog) :=
    Classical.choose (logWeightedCircle_to_convexCircle
      hp₀ hb hsc q (sys.T m) (localCircleCoordinate sys wLog u m))
  have hrec (u : LocalSpace sys wLog) :
      NlsGge.InfiniteVolume.convexFieldOfCoeffs hp₀ hb hsc (|q| + 1 / 2) hL
          (cPoly u) =
        cellPeriodicLift (sys.T m) a₀ hL
          (cutoffLocalization sys m u.1.toFun) := by
    apply convexFieldOfCoeffs_eq_cellPeriodicLift hp₀ hb hsc
      (|q| + 1 / 2) (sys.T m) a₀ hL (cutoffLocalization sys m u.1.toFun)
      (hlocalContinuous u) (hlocalSupport u)
    exact (Classical.choose_spec (logWeightedCircle_to_convexCircle
      hp₀ hb hsc q (sys.T m) (localCircleCoordinate sys wLog u m))).trans
        (funext fun n => localCircleCoordinate_apply sys wLog u m n)
  let fPer (u : LocalSpace sys wLog) :
      NlsGge.Signed.Periodic.SmoothPeriodic (sys.T m) := by
    exact ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff
        (NlsGge.InfiniteVolume.convexFieldOfCoeffs
          hp₀ hb hsc (|q| + 1 / 2) hL (cPoly u))
        (NlsGge.InfiniteVolume.convexFieldOfCoeffs_contDiff
          hp₀ hb hsc (|q| + 1 / 2) hL (cPoly u)),
      NlsGge.InfiniteVolume.convexFieldOfCoeffs_periodic
        hp₀ hb hsc (|q| + 1 / 2) hL (cPoly u)⟩
  have hfcoeff (u : LocalSpace sys wLog) :
      ((localCircleCoordinate sys wLog u m : ℤ → ℂ)) =
        NlsGge.Signed.Periodic.smoothFourierCoefficients (sys.T m) (fPer u) := by
    rw [NlsGge.Signed.Periodic.smoothFourierCoefficients_eq_periodicFourierCoeff]
    have hcP := Classical.choose_spec (logWeightedCircle_to_convexCircle
      hp₀ hb hsc q (sys.T m) (localCircleCoordinate sys wLog u m))
    funext n
    change (localCircleCoordinate sys wLog u m : ℤ → ℂ) n =
      NlsGge.InfiniteVolume.periodicFourierCoeff (sys.T m)
        (NlsGge.InfiniteVolume.convexFieldOfCoeffs
          hp₀ hb hsc (|q| + 1 / 2) hL (cPoly u)) n
    rw [NlsGge.InfiniteVolume.periodicFourierCoeff_convexFieldOfCoeffs
      hp₀ hb hsc (|q| + 1 / 2) hL (cPoly u)]
    exact (congrFun hcP n).symm
  have hmul (u : LocalSpace sys wLog) :
      (fun x => (χ x : ℂ) * (fPer u).val.toFun x) =
        (fun x => (χ x : ℂ) * u.1.toFun x) := by
    change (fun x => (χ x : ℂ) *
      NlsGge.InfiniteVolume.convexFieldOfCoeffs
        hp₀ hb hsc (|q| + 1 / 2) hL (cPoly u) x) =
      (fun x => (χ x : ℂ) * u.1.toFun x)
    funext x
    by_cases hχx : χ x = 0
    · simp [hχx]
    · have hxχ : x ∈ tsupport χ := subset_tsupport χ hχx
      have hζone : sys.ζ m x = 1 := by
        apply sys.eq_one
        simpa [m] using (hχbound x hxχ).le
      have hζmem : x ∈ Function.support (sys.ζ m) := by
        change sys.ζ m x ≠ 0
        rw [hζone]
        norm_num
      have hxcell : x ∈ Set.Ioo a₀ (a₀ + sys.T m) :=
        hcell₀ (subset_tsupport (sys.ζ m) hζmem)
      rw [hrec u, cellPeriodicLift_eq_of_mem_Ioo (sys.T m) a₀ hL
        (cutoffLocalization sys m u.1.toFun) hxcell]
      simp [cutoffLocalization, hζone]
  have hlocalized (u : LocalSpace sys wLog) :
      NlsGge.Thermodynamic.LogGaussianLocalization.localizedField
          χ 0 (fPer u).val.toFun =
        (fun x => (χ x : ℂ) * u.1.toFun x) := by
    change (fun x => (χ x : ℂ) * (fPer u).val.toFun (x + 0)) = _
    simpa only [add_zero] using hmul u
  have hχcomplexCompact :
      HasCompactSupport (fun x => (χ x : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact hχc.isCompact
    intro x hx
    change (χ x : ℂ) ≠ 0 at hx
    have hχx : χ x ≠ 0 := by
      intro hz
      apply hx
      simp [hz]
    exact subset_tsupport χ hχx
  let F : LocalSpace sys wLog → SupportedWeightedCircle wLog T a := fun u => by
    let c := localCircleCoordinate sys wLog u m
    refine ⟨A c, ?_⟩
    refine ⟨(fun x => (χ x : ℂ) * u.1.toFun x), ?_, ?_, ?_, ?_⟩
    · exact (Complex.ofRealCLM.contDiff.comp hχ.1).mul
        (SmoothField.contDiff_toFun u.1)
    · exact hχcomplexCompact.mul_right
    · have hts : tsupport (fun x => (χ x : ℂ) * u.1.toFun x) ⊆ tsupport χ := by
        apply closure_mono
        intro x hx
        change (χ x : ℂ) * u.1.toFun x ≠ 0 at hx
        have hχx : χ x ≠ 0 := by
          intro hz
          apply hx
          simp [hz]
        exact hχx
      exact hts.trans hχcell
    · intro n
      exact (hAfield (fPer u) c (hfcoeff u) n).trans
        (congrArg (fun g : ℝ → ℂ => cellFourierCoeff T g n) (hlocalized u))
  have hFcont : Continuous F := by
    apply Continuous.subtype_mk
    exact A.continuous.comp (continuous_localCircleCoordinate sys wLog m)
  have hFcoeff (u : LocalSpace sys wLog) (n : ℤ) :
      ((F u).1 : ℤ → ℂ) n =
        cellFourierCoeff T (fun x => (χ x : ℂ) * u.1.toFun x) n := by
    change ((A (localCircleCoordinate sys wLog u m) : ℤ → ℂ) n) = _
    exact (hAfield (fPer u) (localCircleCoordinate sys wLog u m) (hfcoeff u) n).trans
      (congrArg (fun g : ℝ → ℂ => cellFourierCoeff T g n) (hlocalized u))
  refine ⟨F, hFcont, ?_⟩
  intro u n
  exact hFcoeff u n

/-- The source-facing existential-cell form of the ST-08 supported multiplier. -/
theorem localLogWeighted_supported_multiplier_of_ST08
    {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    (hσ₁ : 1 < σ) (hσp : σ < p / 2) {sc : ℕ → ℝ}
    (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (sys : GevreyCutoffSystem σ) (q : ℝ) (χ : ℝ → ℝ)
    (hχ : IsGevrey σ χ) (hχc : HasCompactSupport χ)
    (hST08 : ∀ (ψ : ℝ → ℝ), IsGevrey σ ψ → HasCompactSupport ψ →
      ∀ (T L : ℝ) (hT : 0 < T) (hL : 0 < L),
        (∃ a : ℝ, tsupport ψ ⊆ Set.Ioo a (a + T)) →
        ∀ q' h : ℝ,
          ∃ A : LogWeightedCircle (NlsGge.Signed.evenSeries sc)
              (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q' L →L[ℂ]
              LogWeightedCircle (NlsGge.Signed.evenSeries sc)
              (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q' T,
            (∀ (c : LogWeightedCircle (NlsGge.Signed.evenSeries sc)
                (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q' L) (m : ℤ),
              HasSum (fun n : ℤ =>
                (((Real.sqrt (L * T) : ℝ) : ℂ)⁻¹) *
                  NlsGge.Thermodynamic.LogGaussianLocalization.cutoffFourier ψ
                    (freq T m - freq L n) *
                  Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ)) *
                  (c : ℤ → ℂ) n)
                ((A c : ℤ → ℂ) m)) ∧
            (∀ (f : NlsGge.Signed.Periodic.SmoothPeriodic L)
                (c : LogWeightedCircle (NlsGge.Signed.evenSeries sc)
                  (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q' L),
              (c : ℤ → ℂ) =
                NlsGge.Signed.Periodic.smoothFourierCoefficients L f →
              ∀ m : ℤ, ((A c : ℤ → ℂ) m) =
                cellFourierCoeff T
                  (NlsGge.Thermodynamic.LogGaussianLocalization.localizedField
                    ψ h f.val.toFun) m)) :
    ∃ (T : ℝ), 0 < T ∧ ∃ (a : ℝ),
      tsupport χ ⊆ Set.Ioo a (a + T) ∧
      ∃ F : LocalSpace sys
          (logSobolevWeight (NlsGge.Signed.evenSeries sc)
            (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q) →
          SupportedWeightedCircle
            (logSobolevWeight (NlsGge.Signed.evenSeries sc)
              (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q) T a,
        Continuous F ∧
        ∀ (u : LocalSpace sys
            (logSobolevWeight (NlsGge.Signed.evenSeries sc)
              (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) q)) (n : ℤ),
          ((F u).1 : ℤ → ℂ) n = cellFourierCoeff T
            (fun x => (χ x : ℂ) * u.1.toFun x) n := by
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.exists_norm_le
  let N : ℕ := ⌈R⌉₊ + 1
  let T : ℝ := 2 * (N : ℝ)
  let a : ℝ := -(N : ℝ)
  have hT : 0 < T := by dsimp [T]; positivity
  have hχbound : ∀ x ∈ tsupport χ, |x| < (N : ℝ) := by
    intro x hx
    have hxR : |x| ≤ R := by simpa [Real.norm_eq_abs] using hR x hx
    have hceil : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have hceilN : (⌈R⌉₊ : ℝ) < (N : ℝ) := by
      dsimp [N]
      push_cast
      linarith
    exact lt_of_le_of_lt (hxR.trans hceil) hceilN
  have hχcell : tsupport χ ⊆ Set.Ioo a (a + T) := by
    intro x hx
    rcases abs_lt.mp (hχbound x hx) with ⟨hlo, hhi⟩
    constructor
    · dsimp [a]
      linarith
    · dsimp [a, T]
      linarith
  obtain ⟨F, hFcont, hFcoeff⟩ :=
    localLogWeighted_supported_multiplier_in_cell_of_ST08 hp hb hσ₁ hσp hsc sys q χ
      hχ hχc T a hT hχcell hST08
  exact ⟨T, hT, a, hχcell, F, hFcont, hFcoeff⟩

end NlsGge.InfiniteVolume
