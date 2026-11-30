import NlsGge.InfiniteVolume.PositiveEnergy.TruncationLimit

/-!
# MO-15 (A3b, part 2): the finite-plane word majorant for the full periodized multiplier

Proof-internal helper of `thm:MO-15`.  Output `remainder_le_tsum`: for a finite Fourier plane
`u = ∑ c_n e^{iξ_n x}` and a smooth multiplier `ψ`, `tsupport ψ ⊆ [0,L]`, with absolutely summable
lattice coefficients `d_n`, the localized remainder is bounded by the word majorant summed over the
FULL coefficient series (in `ℝ≥0∞`, so no summability of the majorant is needed).
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff FourierTransform

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive NlsGge.Hierarchy.Positive.FourierWords
open NlsGge.Hierarchy.Positive.DerivativePlacement

noncomputable section

theorem offB_nonneg {ι : Type*} [Fintype ι] (L : ℝ) (hL : 0 ≤ L) (c : ι → ℂ) (ξ : ι → ℝ)
    (q w : ℝ) (hw : 0 ≤ w) (j : ℕ) (n0 : ι) : 0 ≤ offB L c ξ q w j n0 := by
  unfold offB; unfold offBound
  beta_reduce
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun lab _ => ?_
  refine mul_nonneg (by simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]; positivity)
    (Finset.sum_nonneg fun e _ => ?_)
  split_ifs
  · unfold tripleH
    positivity
  · exact le_rfl

/-- the symmetric majorant term of mode `n` -/
def modeBound {ι : Type*} [Fintype ι] (L : ℝ) (c : ι → ℂ) (ξ : ι → ℝ) (ψ : ℝ → ℝ) (j : ℕ)
    (n : ℤ) : ℝ :=
  ∑ n0 : ι, (offB L c ξ (2 * Real.pi * n / L) (‖latticeCoeff ψ L n‖ / 2) j n0 +
    offB L c ξ (-(2 * Real.pi * n / L)) (‖latticeCoeff ψ L n‖ / 2) j n0)

theorem modeBound_nonneg {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 ≤ L) (c : ι → ℂ) (ξ : ι → ℝ)
    (ψ : ℝ → ℝ) (j : ℕ) (n : ℤ) : 0 ≤ modeBound L c ξ ψ j n :=
  Finset.sum_nonneg fun n0 _ => add_nonneg
    (offB_nonneg L hL c ξ _ _ (by positivity) j n0) (offB_nonneg L hL c ξ _ _ (by positivity) j n0)

theorem truncated_bound {ι : Type*} [Fintype ι] (c : ι → ℂ) (ξ : ι → ℝ) {L : ℝ} (hL : 0 < L)
    (hξ : ∀ n, OnLattice L (ξ n)) (ψ : ℝ → ℝ) (N : ℕ) (j : ℕ) :
    |localizedRemainder j (truncReal ψ L N) L (fourierSeries c ξ)| ≤
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, modeBound L c ξ ψ j n := by
  have h := localizedRemainder_fourier_le c ξ (truncD ψ L N) (truncQ L N) hL hξ
    (fun b => truncQ_onLattice N b) (truncReal_contDiff ψ L N) (truncReal_periodic hL ψ N)
    (truncReal_eq ψ L N) j
  refine h.trans (le_of_eq ?_)
  simp only [offBound_eq_offB, norm_truncD]
  rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [truncQ, if_true, Bool.false_eq_true, if_false]
  rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
    (fun n : ℤ => ∑ n0 : ι, offB L c ξ (2 * Real.pi * (n : ℝ) / L) (‖latticeCoeff ψ L n‖ / 2) j n0),
    Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
    (fun n : ℤ => ∑ n0 : ι, offB L c ξ (-(2 * Real.pi * (n : ℝ) / L)) (‖latticeCoeff ψ L n‖ / 2) j n0)]
  unfold modeBound
  simp only [Finset.sum_add_distrib]

/-- **A3b output.**  Finite-plane bound with the full coefficient series (in `ℝ≥0∞`). -/
theorem remainder_le_tsum {ι : Type*} [Fintype ι] (c : ι → ℂ) (ξ : ι → ℝ) {L : ℝ} (hL : 0 < L)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ Set.Icc 0 L)
    (hsum : Summable (fun n : ℤ => ‖latticeCoeff ψ L n‖)) (hξ : ∀ n, OnLattice L (ξ n)) (j : ℕ) :
    ENNReal.ofReal |localizedRemainder j ψ L (fourierSeries c ξ)| ≤
      ∑' n : ℤ, ENNReal.ofReal (modeBound L c ξ ψ j n) := by
  have hu : ContDiff ℝ ∞ (fourierSeries c ξ) := by
    unfold fourierSeries
    exact ContDiff.sum fun n _ => contDiff_const.mul (contDiff_planeWave _)
  have hid : Continuous (iteratedDeriv j (fourierSeries c ξ)) := by
    rw [iteratedDeriv_fourierSeries]
    exact continuous_finset_sum _ fun n _ => continuous_const.mul (contDiff_planeWave _).continuous
  have hF : Continuous (fun x => density j (fourierSeries c ξ) x -
      ‖iteratedDeriv j (fourierSeries c ξ) x‖ ^ 2) :=
    (continuous_density hu j).sub (hid.norm.pow 2)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn hF.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hL.le⟩)
  set tail : ℕ → ℝ := fun N => (∑' n : ℤ, ‖latticeCoeff ψ L n‖) -
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖latticeCoeff ψ L n‖ with htail
  have key : ∀ N : ℕ, |localizedRemainder j ψ L (fourierSeries c ξ)| ≤
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, modeBound L c ξ ψ j n) + L * (tail N * M) := by
    intro N
    have hsub := localizedRemainder_sub (j := j) (L := L) (u := fourierSeries c ξ) hψ.continuous
      (truncReal_contDiff ψ L N).continuous hF
    have hint : |∫ x in (0 : ℝ)..L, (ψ x - truncReal ψ L N x) * (density j (fourierSeries c ξ) x -
        ‖iteratedDeriv j (fourierSeries c ξ) x‖ ^ 2)| ≤ (tail N * M) * |L - 0| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
      rw [Set.uIoc_of_le hL.le] at hx
      have hx' : x ∈ Set.Icc 0 L := ⟨hx.1.le, hx.2⟩
      rw [norm_mul]
      have h1 : ‖ψ x - truncReal ψ L N x‖ ≤ tail N := by
        refine le_trans ?_ (truncSeries_tail hψ hL hs hsum N hx')
        have : ψ x - truncReal ψ L N x = ((ψ x : ℂ) - truncSeries ψ L N x).re := by
          simp [truncReal]
        rw [this, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _
      exact mul_le_mul h1 (hM x hx') (norm_nonneg _) ((norm_nonneg _).trans h1)
    have h2 := truncated_bound c ξ hL hξ ψ N j
    have h3 : localizedRemainder j ψ L (fourierSeries c ξ) =
        localizedRemainder j (truncReal ψ L N) L (fourierSeries c ξ) + ∫ x in (0 : ℝ)..L,
          (ψ x - truncReal ψ L N x) * (density j (fourierSeries c ξ) x -
          ‖iteratedDeriv j (fourierSeries c ξ) x‖ ^ 2) := by linarith
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [sub_zero, abs_of_pos hL] at hint
    nlinarith
  have hT := truncSeries_tail_tendsto (ψ := ψ) (L := L) hsum
  have hlim : Filter.Tendsto (fun N : ℕ => (∑' n : ℤ, ENNReal.ofReal (modeBound L c ξ ψ j n)) +
      ENNReal.ofReal (L * (tail N * M))) Filter.atTop
      (nhds ((∑' n : ℤ, ENNReal.ofReal (modeBound L c ξ ψ j n)) + 0)) := by
    refine Filter.Tendsto.const_add _ ?_
    have h0 : Filter.Tendsto (fun N : ℕ => L * (tail N * M)) Filter.atTop (nhds (L * (0 * M))) :=
      (hT.mul_const M).const_mul L
    have h1 := ENNReal.tendsto_ofReal h0
    simpa using h1
  rw [add_zero] at hlim
  refine ge_of_tendsto' hlim fun N => ?_
  have e1 : ENNReal.ofReal (∑ n ∈ Finset.Icc (-(N : ℤ)) N, modeBound L c ξ ψ j n) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ENNReal.ofReal (modeBound L c ξ ψ j n) :=
    ENNReal.ofReal_sum_of_nonneg fun n _ => modeBound_nonneg hL.le c ξ ψ j n
  have e2 : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ENNReal.ofReal (modeBound L c ξ ψ j n) ≤
      ∑' n : ℤ, ENNReal.ofReal (modeBound L c ξ ψ j n) := ENNReal.sum_le_tsum _
  calc ENNReal.ofReal |localizedRemainder j ψ L (fourierSeries c ξ)|
      ≤ ENNReal.ofReal ((∑ n ∈ Finset.Icc (-(N : ℤ)) N, modeBound L c ξ ψ j n) +
          L * (tail N * M)) := ENNReal.ofReal_le_ofReal (key N)
    _ ≤ ENNReal.ofReal (∑ n ∈ Finset.Icc (-(N : ℤ)) N, modeBound L c ξ ψ j n) +
          ENNReal.ofReal (L * (tail N * M)) := ENNReal.ofReal_add_le
    _ ≤ _ := by rw [e1]; gcongr

end

end NlsGge.InfiniteVolume.PositiveEnergy
