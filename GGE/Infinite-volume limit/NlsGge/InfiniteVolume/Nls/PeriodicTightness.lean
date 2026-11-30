import NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceReduction
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.PSeries

/-! Supporting facts for NS-09 / NS-14, round 54.
These establish the periodic equation and its closed-limit passage, and generic
continuous-test/shift limit lemmas. Uniform canonical moments, compact containment,
canonical stationarity and finite-charge rectangle estimates remain open.
No source node is certified by these supporting results. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic
namespace NlsGge.InfiniteVolume.Nls

/-- The SAME Borel trajectory solves the pointwise normalized cubic equation. -/
theorem periodic_trajectory_isSolution
    (hFlow : PeriodicLawsConditional.FlowStatement) (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) :
    IsSolution
      ((PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose u) := by
  let S := (hFlow L hL).choose
  let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose
  have he (t x : ℝ) : (T u).toFun (t, x) = (S t u).val.toFun x :=
    (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose_spec.2.1 u (t, x)
  intro t x
  have ht := (hFlow L hL).choose_spec.2.2.2.2.1 u t x
  have hd : deriv (fun s => (T u).toFun (s, x)) t =
      -Complex.I * (-iteratedDeriv 2 (S t u).val.toFun x +
        2 * ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (S t u).val.toFun x) := by
    rw [show (fun s => (T u).toFun (s, x)) =
      (fun s => (S s u).val.toFun x) from funext (fun s => he s x)]
    exact ht.deriv
  change Complex.I * deriv (fun s => (T u).toFun (s, x)) t +
    iteratedDeriv 2 (fun y => (T u).toFun (t, y)) x -
      2 * (T u).toFun (t, x) ^ 2 * star ((T u).toFun (t, x)) = 0
  rw [hd, show (fun y => (T u).toFun (t, y)) = (S t u).val.toFun from funext (he t), he t x]
  have hn : ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) =
      (S t u).val.toFun x * star ((S t u).val.toFun x) := by
    change ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) =
      (S t u).val.toFun x * (starRingEnd ℂ) ((S t u).val.toFun x)
    rw [Complex.mul_conj']
    push_cast
    ring
  rw [hn]
  linear_combination (iteratedDeriv 2 (S t u).val.toFun x -
    2 * (S t u).val.toFun x ^ 2 * star ((S t u).val.toFun x)) * Complex.I_sq

/-- Every initial probability gives full solution mass under the SAME
periodic trajectory; no canonical moments or invariance are assumed. -/
theorem periodic_trajectory_solution_full
    (hFlow : PeriodicLawsConditional.FlowStatement) (L : ℝ) (hL : 0 < L)
    (ν : ProbabilityMeasure (SmoothPeriodic L)) :
    ((ν : Measure (SmoothPeriodic L)).map
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose)
      {u | IsSolution u} = 1 := by
  rw [Measure.map_apply (periodic_trajectory_measurable hFlow L hL)
    isClosed_isSolution.measurableSet]
  have he : (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose ⁻¹'
      {u | IsSolution u} = Set.univ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact periodic_trajectory_isSolution hFlow L hL u
  rw [he, measure_univ]

/-- Closedness of the actual equation passes full solution mass to a weak
limit. This is independent of tightness and of the canonical initial law. -/
theorem solution_full_of_path_laws_tendsto
    (Pn : ℕ → ProbabilityMeasure SmoothNlsPath) (P : ProbabilityMeasure SmoothNlsPath)
    (hweak : Tendsto Pn atTop (𝓝 P))
    (hfull : ∀ n, (Pn n : Measure SmoothNlsPath) {u | IsSolution u} = 1) :
    (P : Measure SmoothNlsPath) {u | IsSolution u} = 1 := by
  let : PolishSpace SmoothNlsPath := SmoothNlsPath.polishSpace_smoothNlsPath
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak isClosed_isSolution
  simp only [hfull, limsup_const] at h
  exact le_antisymm (prob_le_one) h

/-- Every weak cluster of actual periodic trajectories solves the equation,
for arbitrary periodic initial probabilities. Canonical moment estimates and
stationarity are separate obligations. -/
theorem periodic_cluster_solution_full
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (Lseq : ℕ → {L : ℝ // 0 < L}) (P : ProbabilityMeasure SmoothNlsPath)
    (hweak : Tendsto (fun n => (ν (Lseq n)).map
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
        hFlow (Lseq n).val (Lseq n).property).2.choose) atTop (𝓝 P)) :
    (P : Measure SmoothNlsPath) {u | IsSolution u} = 1 := by
  apply solution_full_of_path_laws_tendsto _ P hweak
  intro n
  exact periodic_trajectory_solution_full hFlow (Lseq n).val (Lseq n).property (ν (Lseq n))

/-- Each fixed continuous path shift preserves invariance under weak limits.
This generic lemma does not prove invariance of the approximating laws. -/
theorem pathShift_invariant_of_path_laws_tendsto
    (Pn : ℕ → ProbabilityMeasure SmoothNlsPath) (P : ProbabilityMeasure SmoothNlsPath)
    (hweak : Tendsto Pn atTop (𝓝 P)) (s y θ : ℝ)
    (hshift : ∀ n, (Pn n : Measure SmoothNlsPath).map (pathShift s y θ) = Pn n) :
    (P : Measure SmoothNlsPath).map (pathShift s y θ) = P := by
  let : PolishSpace SmoothNlsPath := SmoothNlsPath.polishSpace_smoothNlsPath
  have hc : Continuous (pathShift s y θ) :=
    continuous_pathShift.comp
      ((continuous_const : Continuous (fun _ : SmoothNlsPath => (s, y, θ))).prodMk continuous_id)
  have hm : (fun n => (Pn n).map (pathShift s y θ)) = Pn := by
    funext n
    apply Subtype.ext
    exact hshift n
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Pn P hweak hc
  rw [hm] at h
  exact congrArg (fun ρ : ProbabilityMeasure SmoothNlsPath => (ρ : Measure SmoothNlsPath))
    (tendsto_nhds_unique h hweak)

/-- Numerical damping series at the original source exponent. Finiteness
is proved in ENNReal before any possible conversion to a real sum. -/
theorem damping_series_lt_top (p a : ℝ) (ha : p / 2 < a) :
    (∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a))) < ⊤ := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (p / 2 - 1 - a)) :=
    Real.summable_nat_rpow.mpr (by linarith only [ha])
  have ht := (summable_nat_add_iff 1).mpr hs
  have ht' : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (p / 2 - 1 - a)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using ht
  exact ht'.tsum_ofReal_lt_top

/-- Generic continuous finite-cutoff passage used in the rectangle proof.
It is a lemma about arbitrary continuous nonnegative functions, not an
assumption or realization of the missing canonical rectangle estimate. -/
theorem lintegral_ofReal_le_of_path_laws_tendsto
    (Pn : ℕ → ProbabilityMeasure SmoothNlsPath) (P : ProbabilityMeasure SmoothNlsPath)
    (hweak : Tendsto Pn atTop (𝓝 P)) (H : SmoothNlsPath → ℝ)
    (hc : Continuous H) (hn : ∀ u, 0 ≤ H u) (B : ℝ≥0∞)
    (hB : ∀ n, (∫⁻ u, ENNReal.ofReal (H u) ∂(Pn n : Measure SmoothNlsPath)) ≤ B) :
    (∫⁻ u, ENNReal.ofReal (H u) ∂(P : Measure SmoothNlsPath)) ≤ B := by
  let : PolishSpace SmoothNlsPath := SmoothNlsPath.polishSpace_smoothNlsPath
  apply (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hc hn
    (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hG)).trans
  exact liminf_le_of_frequently_le' (Filter.Eventually.of_forall hB).frequently

end NlsGge.InfiniteVolume.Nls
