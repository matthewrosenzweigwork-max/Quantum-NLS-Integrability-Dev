import NlsGge.InfiniteVolume.Moments.ReferenceReservesSobolev
import NlsGge.Signed.ReferenceIndependenceTrace
import NlsGge.Signed.FiniteTiltsFP05Interp

/-!
# FP-05 piece: the finite polynomial charge in a fixed high Sobolev space (hard-chain, round 42)

`proof:FP-05`: "Weak convergence in a sufficiently high Sobolev space also handles all its appearances with the
continuous fixed-charge functional `G_P`".
* `sobolevIncl`: the continuous inclusion `H^M → H^m` (`m ≤ M`), compatible with the smooth embeddings.
* `polyChargeSobolev`: the continuous extension of `G_P` to `H^M` (`M ≥ 1`, `M ≥ deg P`), built from the hierarchy's
  built `physicalChargeSobolev`; it agrees with `G_P` on smooth fields.
* `test_lift`: every bounded continuous `H^m` test is a bounded continuous `H^M` test on smooth fields.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume.Moments.ReferenceReserves

namespace NlsGge.Signed.Periodic.FiniteTiltsFP05

noncomputable section

theorem physicalSobolevWeight_mono (L : ℝ) {m M : ℕ} (hmM : m ≤ M) (n : ℤ) :
    physicalSobolevWeight L m n ≤ 1 * physicalSobolevWeight L M n := by
  rw [one_mul]
  unfold physicalSobolevWeight
  exact pow_le_pow_right₀ (by nlinarith [sq_nonneg (physicalFrequency L n)]) hmM

/-- the inclusion `H^M → H^m` -/
def sobolevIncl (L : ℝ) {m M : ℕ} (hmM : m ≤ M) : PeriodicSobolev L M → PeriodicSobolev L m :=
  NlsGge.Pilot.weightedComparisonContinuous (physicalSobolevWeight L M) (physicalSobolevWeight L m) 1
    zero_le_one (physicalSobolevWeight_mono L hmM)

theorem continuous_sobolevIncl (L : ℝ) {m M : ℕ} (hmM : m ≤ M) : Continuous (sobolevIncl L hmM) :=
  (NlsGge.Pilot.weightedComparisonContinuous (physicalSobolevWeight L M) (physicalSobolevWeight L m) 1
    zero_le_one (physicalSobolevWeight_mono L hmM)).continuous

theorem sobolevIncl_embedding (L : ℝ) (hL : 0 < L) {m M : ℕ} (hmM : m ≤ M) (u : SmoothPeriodic L) :
    sobolevIncl L hmM (physicalSobolevEmbedding L hL M u) = physicalSobolevEmbedding L hL m u :=
  Subtype.ext rfl

/-- every bounded continuous `H^m` test, read on `H^M` -/
def test_lift (L : ℝ) {m M : ℕ} (hmM : m ≤ M) (H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ) :
    BoundedContinuousFunction (PeriodicSobolev L M) ℝ :=
  H.compContinuous ⟨sobolevIncl L hmM, continuous_sobolevIncl L hmM⟩

theorem test_lift_apply (L : ℝ) (hL : 0 < L) {m M : ℕ} (hmM : m ≤ M)
    (H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ) (u : SmoothPeriodic L) :
    test_lift L hmM H (physicalSobolevEmbedding L hL M u) = H (physicalSobolevEmbedding L hL m u) := by
  show H (sobolevIncl L hmM (physicalSobolevEmbedding L hL M u)) = _
  rw [sobolevIncl_embedding]

/-- continuous extension of `G_P` to `H^M` -/
def polyChargeSobolev (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) (M : ℕ) (hM : 1 ≤ M)
    (hPM : ∀ j ∈ P.support, j ≤ M) (x : PeriodicSobolev L M) : ℝ :=
  ∑ j ∈ P.support.attach, P j.1 * physicalChargeSobolev L hL M j.1 hM (hPM j.1 j.2) x

theorem continuous_polyChargeSobolev (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) (M : ℕ) (hM : 1 ≤ M)
    (hPM : ∀ j ∈ P.support, j ≤ M) : Continuous (polyChargeSobolev P L hL M hM hPM) :=
  continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_physicalChargeSobolev L hL M j.1 hM (hPM j.1 j.2))

theorem polyChargeSobolev_smooth (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) (M : ℕ) (hM : 1 ≤ M)
    (hPM : ∀ j ∈ P.support, j ≤ M) (u : SmoothPeriodic L) :
    polyChargeSobolev P L hL M hM hPM (physicalSobolevEmbedding L hL M u) = polyCharge P L u := by
  unfold polyChargeSobolev polyCharge
  simp_rw [physicalChargeSobolev_smooth]
  exact Finset.sum_attach P.support (fun j => P j * periodCharge j L u.val.toFun)

theorem measurable_polyCharge (P : ℕ →₀ ℝ) (L : ℝ) : Measurable (polyCharge P L) :=
  Finset.measurable_sum _ fun j _ =>
    ((FiniteGap.measurable_periodCharge_smoothLocal L j).comp measurable_subtype_coe).const_mul (P j)

end

end NlsGge.Signed.Periodic.FiniteTiltsFP05
