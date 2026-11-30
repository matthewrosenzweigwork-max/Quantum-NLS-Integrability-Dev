import NlsGge.InfiniteVolume.PositiveEnergy.DiagonalSector
import NlsGge.InfiniteVolume.PositiveEnergy.LocalizedRemainders

/-!
# MO-15 (A2): exact word expansion of the finite-plane localized remainder and its bound
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff Classical

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement WordSymbol
open NlsGge.InfiniteVolume.PositiveEnergy.OffDiag

noncomputable section

theorem continuous_density {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    Continuous (density j u) := by
  have h : density j u = fun x => ∑ k ∈ Finset.range (j + 1), ‖seedIterate u j k x‖ ^ 2 := by
    funext x
    rw [density_eq_pointwiseSqNorm, pointwiseSqNorm_eq_sum (N := j + 1)
      (fun k hk => iterate_zeroBasedSeed_support u j k (by omega))]
  rw [h]
  exact continuous_finset_sum _ fun k _ => ((contDiff_seedIterate hu j k).continuous.norm).pow 2

theorem key_pow (a b : ℝ) (j : ℕ) :
    (Complex.I * (a : ℂ)) ^ j * conj ((Complex.I * (b : ℂ)) ^ j) =
      (((-a : ℝ)) : ℂ) ^ j * (((-b : ℝ)) : ℂ) ^ j := by
  rw [map_pow, ← mul_pow, ← mul_pow]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  linear_combination (-(a : ℂ) * (b : ℂ)) * Complex.I_sq

/-- the diagonal words give the `u^{(j)}` sector -/
theorem diag_sector_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ℂ) (ξ : ι → ℝ)
    (d : κ → ℂ) (qφ : κ → ℝ) {L : ℝ} (hL : 0 < L) (hξ : ∀ n, OnLattice L (ξ n))
    (hq : ∀ b, OnLattice L (qφ b)) {φ : ℝ → ℝ}
    (hφd : ∀ x, (φ x : ℂ) = ∑ b, d b * planeWave (qφ b) x) (j : ℕ) :
    ∑ n0 : ι, ∑ b : κ, wordTerm L c ξ d qφ j n0 b ((fun _ => none), (fun _ => none)) =
      ((∫ x in (0 : ℝ)..L, φ x * ‖iteratedDeriv j (fourierSeries c ξ) x‖ ^ 2 : ℝ) : ℂ) := by
  rw [integral_phi_sq_fourier c ξ d qφ hL hξ hq hφd j]
  simp only [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n0 _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [wordTerm_allNone, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : ξ n0 + qφ b = ξ m
  · have h' : qφ b + ξ n0 + -ξ m = 0 := by linarith
    simp only [h, h', if_true]
    have := key_pow (ξ n0) (ξ m) j
    linear_combination (-(L : ℂ) * d b * c n0 * conj (c m)) * this
  · have h' : ¬ (qφ b + ξ n0 + -ξ m = 0) := fun h2 => h (by linarith)
    simp [h, h']

theorem offLen_eq_zero_iff {ι : Type*} {j : ℕ} (x : (Fin j → Letter ι) × (Fin j → Letter ι)) :
    ¬ (0 < offLen x) ↔ x = ((fun _ => none), (fun _ => none)) := by
  constructor
  · intro h
    have h0 : offLen x = 0 := by omega
    unfold offLen offs at h0
    have h1 := List.eq_nil_of_length_eq_zero h0
    rw [List.filterMap_eq_nil_iff] at h1
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := h1 (x.1 i) (by simp [List.mem_append, List.mem_ofFn])
      simpa using this
    · have := h1 (x.2 i) (by simp [List.mem_append, List.mem_ofFn])
      simpa using this
  · rintro rfl
    simp [offLen, offs]

theorem sum_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (j : ℕ)
    (F : ι → κ → (Fin j → Letter ι) × (Fin j → Letter ι) → ℂ) :
    ∑ p : ι × (Fin j → Letter ι) × κ, ∑ w2 : Fin j → Letter ι, F p.1 p.2.2 (p.2.1, w2) =
      ∑ n0 : ι, ∑ b : κ, ∑ x : (Fin j → Letter ι) × (Fin j → Letter ι), F n0 b x := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n0 _ => ?_
  rw [Finset.sum_comm]

/-- Exact identity: the finite-plane localized remainder is the sum of the off-diagonal word terms. -/
theorem localizedRemainder_fourier_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ℂ) (ξ : ι → ℝ)
    (d : κ → ℂ) (qφ : κ → ℝ) {L : ℝ} (hL : 0 < L) (hξ : ∀ n, OnLattice L (ξ n))
    (hq : ∀ b, OnLattice L (qφ b)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφp : Function.Periodic φ L)
    (hφd : ∀ x, (φ x : ℂ) = ∑ b, d b * planeWave (qφ b) x) (j : ℕ) :
    ((NlsGge.InfiniteVolume.PositiveEnergy.localizedRemainder j φ L (fourierSeries c ξ) : ℝ) : ℂ) =
      ∑ n0 : ι, ∑ b : κ, ∑ x ∈ Finset.univ.filter
        (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) => 0 < offLen x),
          wordTerm L c ξ d qφ j n0 b x := by
  have hu : ContDiff ℝ ∞ (fourierSeries c ξ) := by
    unfold fourierSeries
    exact ContDiff.sum fun n _ => contDiff_const.mul (contDiff_planeWave _)
  have hid : Continuous (iteratedDeriv j (fourierSeries c ξ)) := by
    rw [iteratedDeriv_fourierSeries]
    exact continuous_finset_sum _ fun n _ => continuous_const.mul (contDiff_planeWave _).continuous
  have h1 : IntervalIntegrable (fun x => φ x * density j (fourierSeries c ξ) x) MeasureTheory.volume 0 L :=
    (hφ.continuous.mul (continuous_density hu j)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => φ x * ‖iteratedDeriv j (fourierSeries c ξ) x‖ ^ 2)
      MeasureTheory.volume 0 L :=
    (hφ.continuous.mul (hid.norm.pow 2)).intervalIntegrable _ _
  have hrem : NlsGge.InfiniteVolume.PositiveEnergy.localizedRemainder j φ L (fourierSeries c ξ) =
      (∫ x in (0 : ℝ)..L, φ x * density j (fourierSeries c ξ) x) -
        ∫ x in (0 : ℝ)..L, φ x * ‖iteratedDeriv j (fourierSeries c ξ) x‖ ^ 2 := by
    unfold NlsGge.InfiniteVolume.PositiveEnergy.localizedRemainder
    rw [← intervalIntegral.integral_sub h1 h2]
    congr 1; funext x; ring
  rw [hrem, Complex.ofReal_sub,
    localized_charge_word_expansion_pair c ξ d qφ hL hξ hq hφ hφp hφd j,
    ← diag_sector_eq c ξ d qφ hL hξ hq hφd j]
  have hre := sum_reindex j (fun n0 b x => wordTerm L c ξ d qφ j n0 b x)
  have e1 : (∑ p : ι × (Fin j → Letter ι) × κ, ∑ w2 : Fin j → Letter ι,
      statePair L c ξ (evalL c ξ (List.ofFn w2) (mulState d qφ p.2.2
        (evalL c ξ (List.ofFn p.2.1) (some (0, c p.1, ξ p.1)))))) =
      ∑ n0 : ι, ∑ b : κ, ∑ x : (Fin j → Letter ι) × (Fin j → Letter ι),
        wordTerm L c ξ d qφ j n0 b x := hre
  rw [e1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n0 _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) => 0 < offLen x)]
  have : Finset.univ.filter (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) => ¬ (0 < offLen x)) =
      {((fun _ => none), (fun _ => none))} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and]
    exact offLen_eq_zero_iff x
  rw [this, Finset.sum_singleton]
  ring

/-- Bound of the finite-plane localized remainder by the explicit word majorant. -/
theorem localizedRemainder_fourier_le {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ℂ) (ξ : ι → ℝ)
    (d : κ → ℂ) (qφ : κ → ℝ) {L : ℝ} (hL : 0 < L) (hξ : ∀ n, OnLattice L (ξ n))
    (hq : ∀ b, OnLattice L (qφ b)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφp : Function.Periodic φ L)
    (hφd : ∀ x, (φ x : ℂ) = ∑ b, d b * planeWave (qφ b) x) (j : ℕ) :
    |NlsGge.InfiniteVolume.PositiveEnergy.localizedRemainder j φ L (fourierSeries c ξ)| ≤
      ∑ n0 : ι, ∑ b : κ, offBound L c ξ d qφ j n0 b := by
  have h := localizedRemainder_fourier_eq c ξ d qφ hL hξ hq hφ hφp hφd j
  have h2 := congrArg norm h
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  rw [h2]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n0 _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (norm_sum_le _ _).trans ?_
  exact offdiag_sum_bound L hL.le c ξ d qφ j n0 b

end

end FourierWords
end NlsGge.Hierarchy.Positive
