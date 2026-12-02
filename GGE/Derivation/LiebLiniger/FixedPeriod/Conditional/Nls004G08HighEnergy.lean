import LiebLiniger.FixedPeriod.Conditional.Nls004G08PerGap
import NlsGge.Schur.ActualSchurBallIntegral38V1

/-! NLS-004 G08 P3: summation over the high modes (cut ii) for the literal geometric symbol.
The per-gap bound is a hypothesis here (`hgb`); it is discharged by P2 and the domination step by P4.
Support only; no canonicality of Schur coordinates is asserted. -/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge NlsGge.Weights NlsGge.Pilot NlsGge.Schur
open NlsGge.Analysis NlsGge.SpectralFoundations

/-- The geometric weighted gap action of the labelled gap of `planeField38 N z` at `-n`,
with the literal symbol `V b c`. -/
def planeGapActionV (b : ℝ) (c : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) (n : ℤ) : ℝ :=
  (2 / Real.pi) * ∫ lam in actualGapLowerE02_38 (planeField38 N z) (-n)..
      actualGapUpperE02_38 (planeField38 N z) (-n),
    V b c (2 * lam) * actualGapHeightE02_38 (planeField38 N z) lam

/-- The geometric gap action is the coefficient-free gap action of the geometric numerator. -/
theorem planeGapActionV_eq_geomAction (b : ℝ) (c : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) (n : ℤ) :
    planeGapActionV b c N z n = planeGapAction38 (geom b c) N z n := by
  simp only [planeGapActionV, planeGapAction38, V, weight_geom_eq_dilated]

/-- F:eq:highenergy on the plane for the literal geometric symbol, given the per-gap bound
`hgb` and the conditional domination hypothesis `hgap`. -/
theorem geom_ball_highEnergy (b lo up : ℝ) (Kb Cb : ℝ)
    (hgb : ∀ d : BoundedCoefficients lo up, ∀ R : ℝ, 1 ≤ R → ∀ n : ℤ, Kb * R ^ 3 ≤ |(n : ℝ)| →
      ∀ w : WeightedHilbert (sobolevModeWeight (1 : ℝ)), ‖w‖ ≤ R →
        actualSchurRho38 Cb R n * rate b d.val n *
            ‖actualSchurQn38 R n (w, actualH1Conj38 w)‖ ^ 2 ≤
          (2 / Real.pi) * ∫ lam in
              actualGapLowerE02_38 (physicalH1ComplexCarrierToL2Actual22 w) (-n)..
              actualGapUpperE02_38 (physicalH1ComplexCarrierToL2Actual22 w) (-n),
            V b d.val (2 * lam) *
              actualGapHeightE02_38 (physicalH1ComplexCarrierToL2Actual22 w) lam)
    (d : BoundedCoefficients lo up) (R : ℝ) (hR : 1 ≤ R) (N M : ℕ) (K : ℝ)
    (hMK : ∀ n : ℤ, ¬ n.natAbs ≤ M →
      Kb * R ^ 3 ≤ |(n : ℝ)| ∧ actualSchurCenterThresholdConstant38 * R ^ 3 ≤ |(n : ℝ)| ∧
        K * R ^ 3 ≤ |(n : ℝ)|)
    (E : FourierPlane N → ℝ)
    (hgap : ∀ z : FourierPlane N, planeH1Norm38 N z < R → ∀ S : Finset ℤ,
      (∀ n ∈ S, K * R ^ 3 ≤ |(n : ℝ)| ∧ |n| ≤ N) →
      ∑ n ∈ S, planeGapActionV b d.val N z n ≤ E z)
    (z : FourierPlane N) (hz : planeH1Norm38 N z < R) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * N + 1) => (M : ℤ) < |modeIndex N i|),
        actualSchurRho38 Cb R (modeIndex N i) * rate b d.val (modeIndex N i) *
          ‖actualSchurBallMap38 N M z i‖ ^ 2 ≤ E z := by
  set s := Finset.univ.filter (fun i : Fin (2 * N + 1) => (M : ℤ) < |modeIndex N i|) with hs
  set w := planeH1Embedding38 N z with hw
  have hwR : ‖w‖ ≤ R := hz.le
  have hw2 : ‖actualH1Conj38 w‖ ≤ R := by rw [actualH1Conj38_norm]; exact hwR
  have hhigh : ∀ i ∈ s, ¬ (modeIndex N i).natAbs ≤ M := by
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    rw [natAbs_le_iff_abs_le38]; exact not_le.mpr this
  have hterm : ∀ i ∈ s, actualSchurRho38 Cb R (modeIndex N i) * rate b d.val (modeIndex N i) *
      ‖actualSchurBallMap38 N M z i‖ ^ 2 ≤ planeGapActionV b d.val N z (modeIndex N i) := by
    intro i hi
    obtain ⟨h1, h2, -⟩ := hMK (modeIndex N i) (hhigh i hi)
    rw [actualSchurBallMap38_high N M z i (hhigh i hi),
      actualSchurQnCanonical38_eq R hR (modeIndex N i) h2 (w, actualH1Conj38 w) hwR hw2]
    exact hgb d R hR (modeIndex N i) h1 w hwR
  calc _ ≤ ∑ i ∈ s, planeGapActionV b d.val N z (modeIndex N i) := Finset.sum_le_sum hterm
    _ = ∑ n ∈ s.image (modeIndex N), planeGapActionV b d.val N z n :=
        (Finset.sum_image (fun i _ j _ h => modeIndex_injective N h)).symm
    _ ≤ E z := by
        apply hgap z hz
        intro n hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        refine ⟨(hMK _ (hhigh i hi)).2.2, ?_⟩
        exact abs_le.mpr ⟨(modeIndex_bounds N i).1, (modeIndex_bounds N i).2⟩

end LiebLiniger.FixedPeriod.Conditional.Nls004
