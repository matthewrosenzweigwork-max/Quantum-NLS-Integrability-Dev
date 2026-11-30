import NlsGge.Signed.PeriodicGaussian
/-! Actual physical finite-jet map continuity and its literal squared norm.
These topological and algebraic lemmas do not assert the still-open Gaussian-law
and covariance-trace realization. -/
open MeasureTheory ProbabilityTheory
open NlsGge.Signed NlsGge.Signed.Periodic
open scoped Topology
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- Derivative evaluation on the actual admitted smooth periodic carrier. -/
theorem smoothPeriodic_continuous_iterated_eval (L : ℝ) (j : ℕ) :
    Continuous (fun p : SmoothPeriodic L × ℝ => iteratedDeriv j p.1.val.toFun p.2) := by
  let : LocallyCompactSpace (((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
    (⊤ : TopologicalSpace.Opens ℝ).isOpen.locallyCompactSpace
  have hjetall : Continuous (fun u : NlsGge.InfiniteVolume.SmoothLocal =>
      fun k : ℕ => u.jet k) := continuous_induced_dom
  have hjet : Continuous (fun u : SmoothPeriodic L => u.val.jet j) :=
    (continuous_apply j).comp (hjetall.comp continuous_subtype_val)
  have heval := (hjet.comp continuous_fst).eval
    (continuous_snd.subtype_mk (fun x => Set.mem_univ x))
  change Continuous (fun p : SmoothPeriodic L × ℝ => iteratedDeriv j p.1.val.toFun p.2) at heval
  exact heval

/-- Every actual finite weighted jet map is continuous. -/
theorem smoothPeriodic_continuous_weighted_jet
    (L : ℝ) (a : ℕ → ℝ) (x : ℝ) (J : ℕ) :
    Continuous (fun u : SmoothPeriodic L => WithLp.toLp 2
      (fun j : Fin (J + 1) => (Real.sqrt (a j) : ℂ) * iteratedDeriv j u.val.toFun x)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  exact continuous_const.mul
    ((smoothPeriodic_continuous_iterated_eval L j).comp
      (continuous_id.prodMk continuous_const))

/-- The weighted-jet squared norm is the literal finite physical derivative sum. -/
theorem smoothPeriodic_weighted_jet_norm_sq
    (L : ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (x : ℝ) (J : ℕ)
    (u : SmoothPeriodic L) :
    ‖(WithLp.toLp 2 (fun j : Fin (J + 1) =>
      (Real.sqrt (a j) : ℂ) * iteratedDeriv j u.val.toFun x) : EuclideanSpace ℂ (Fin (J + 1)))‖ ^ 2 =
      ∑ j ∈ Finset.range (J + 1), a j * ‖iteratedDeriv j u.val.toFun x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ j : Fin (J + 1), ‖(Real.sqrt (a j) : ℂ) * iteratedDeriv j u.val.toFun x‖ ^ 2) = _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (ha _)]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => a j * ‖iteratedDeriv j u.val.toFun x‖ ^ 2) (J + 1)

end NlsGge.InfiniteVolume.PositiveEnergy
