import NlsGge.InfiniteVolume.PositiveEnergy.FinitePlaneBound

/-!
# MO-15 (adapter G1, part 4): finite-plane bound summed over the full multiplier series
-/

set_option autoImplicit false
open scoped ENNReal ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive NlsGge.Hierarchy.Positive.FourierWords NlsGge.InfiniteVolume
open NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic NlsGge.Hierarchy.Positive.WordSymbol

noncomputable section

theorem multiplierFT_neg' (ψ : ℝ → ℝ) (q : ℝ) :
    multiplierFT ψ (-q) = (starRingEnd ℂ) (multiplierFT ψ q) := by
  unfold multiplierFT
  rw [← integral_conj]
  congr 1; funext x
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofReal]

theorem norm_latticeCoeff_neg (ψ : ℝ → ℝ) (L : ℝ) (n : ℤ) :
    ‖latticeCoeff ψ L (-n)‖ = ‖latticeCoeff ψ L n‖ := by
  unfold latticeCoeff
  have : (2 * Real.pi * ((-n : ℤ) : ℝ) / L) = -(2 * Real.pi * (n : ℝ) / L) := by push_cast; ring
  rw [this, multiplierFT_neg', norm_mul, norm_mul, Complex.norm_conj]

theorem multMode_eq (φ : ℝ → ℝ) (τ L : ℝ) (hL : 0 < L) (m : ℤ) :
    multMode φ τ L m = ‖latticeCoeff (fun x => φ (x - τ)) L m‖ := by
  unfold multMode latticeCoeff freq
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]

theorem finitePlane_G1 {L : ℝ} (hL : 0 < L) (cc : ℤ → ℂ) {S : Finset ℤ} (β : ℤ → ℝ)
    (hβ : ∀ n, ‖cc n‖ ≤ β n) (hβe : ∀ n, β (-n) = β n) {φ : ℝ → ℝ} (τ : ℝ)
    (hψ : ContDiff ℝ ∞ (fun x => φ (x - τ)))
    (hs : tsupport (fun x => φ (x - τ)) ⊆ Set.Icc 0 L)
    (hsum : Summable (fun n : ℤ => ‖latticeCoeff (fun x => φ (x - τ)) L n‖)) (j : ℕ) :
    ENNReal.ofReal |localizedRemainder j (fun x => φ (x - τ)) L
        (fourierSeries (planeCoeff L cc (S := S)) (planeFreq L))| ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) *
        ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m) *
          ∑ p : Paths k, sectorT j k L m (fun _ => β) := by
  set ψ : ℝ → ℝ := fun x => φ (x - τ) with hψdef
  have h0 := remainder_le_tsum (planeCoeff L cc (S := S)) (planeFreq L) hL hψ hs hsum
    (fun n => ⟨(n : ℤ), rfl⟩) j
  refine h0.trans ?_
  have hmode : ∀ m : ℤ, ENNReal.ofReal (modeBound L (planeCoeff L cc (S := S)) (planeFreq L) ψ j m) ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((L⁻¹) ^ k * (‖latticeCoeff ψ L m‖ / 2)) *
        (∑ p : Paths k, sectorT j k L m (fun _ => β) +
          ∑ p : Paths k, sectorT j k L (-m) (fun _ => β)) := by
    intro m
    unfold modeBound
    have hw : 0 ≤ ‖latticeCoeff ψ L m‖ / 2 := by positivity
    have e1 := offB_sum_le' hL cc (S := S) β hβ hβe j m (‖latticeCoeff ψ L m‖ / 2) hw
    have e2 := offB_sum_le' hL cc (S := S) β hβ hβe j (-m) (‖latticeCoeff ψ L m‖ / 2) hw
    rw [freq_neg] at e2
    have hnn : ∀ q : ℝ, 0 ≤ ∑ n0 : S, offB L (planeCoeff L cc (S := S)) (planeFreq L) q
        (‖latticeCoeff ψ L m‖ / 2) j n0 :=
      fun q => Finset.sum_nonneg fun n0 _ => offB_nonneg L hL.le _ _ _ _ hw j n0
    rw [Finset.sum_add_distrib, ENNReal.ofReal_add (hnn _) (hnn _)]
    have e1' : ENNReal.ofReal (∑ n0 : S, offB L (planeCoeff L cc (S := S)) (planeFreq L)
        (2 * Real.pi * m / L) (‖latticeCoeff ψ L m‖ / 2) j n0) ≤ _ := e1
    refine (add_le_add e1' e2).trans (le_of_eq ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add]
  -- reassemble the sum over modes
  have hsym : ∀ (k : ℕ), ∑' m : ℤ, ENNReal.ofReal ((L⁻¹) ^ k * (‖latticeCoeff ψ L m‖ / 2)) *
      (∑ p : Paths k, sectorT j k L m (fun _ => β) + ∑ p : Paths k, sectorT j k L (-m) (fun _ => β)) =
      ENNReal.ofReal ((L ^ k)⁻¹) * ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m) *
        ∑ p : Paths k, sectorT j k L m (fun _ => β) := by
    intro k
    set A : ℤ → ℝ≥0∞ := fun m => ∑ p : Paths k, sectorT j k L m (fun _ => β) with hA
    set c : ℤ → ℝ≥0∞ := fun m => ENNReal.ofReal ((L⁻¹) ^ k * (‖latticeCoeff ψ L m‖ / 2)) with hc
    have hcs : ∀ m, c (-m) = c m := fun m => by simp only [hc, norm_latticeCoeff_neg]
    have h1 : ∑' m : ℤ, c m * A (-m) = ∑' m : ℤ, c m * A m := by
      rw [← (Equiv.neg ℤ).tsum_eq (fun m => c m * A (-m))]
      refine tsum_congr fun m => ?_
      simp only [Equiv.neg_apply, neg_neg, hcs]
    have h2 : ∀ m, ENNReal.ofReal ((L ^ k)⁻¹) * ENNReal.ofReal (multMode φ τ L m) =
        c m + c m := by
      intro m
      rw [multMode_eq φ τ L hL, ← ENNReal.ofReal_mul (by positivity), hc]
      simp only
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [inv_pow]; ring
    calc ∑' m : ℤ, c m * (A m + A (-m)) = ∑' m : ℤ, c m * A m + ∑' m : ℤ, c m * A (-m) := by
          simp_rw [mul_add]; exact ENNReal.tsum_add
      _ = ∑' m : ℤ, (c m + c m) * A m := by
          rw [h1, ← ENNReal.tsum_add]; simp_rw [add_mul]
      _ = _ := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun m => ?_
          rw [← h2, mul_assoc]
  calc ∑' m : ℤ, ENNReal.ofReal (modeBound L (planeCoeff L cc (S := S)) (planeFreq L) ψ j m)
      ≤ ∑' m : ℤ, ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((L⁻¹) ^ k * (‖latticeCoeff ψ L m‖ / 2)) *
        (∑ p : Paths k, sectorT j k L m (fun _ => β) +
          ∑ p : Paths k, sectorT j k L (-m) (fun _ => β)) := ENNReal.tsum_le_tsum hmode
    _ = ∑ k ∈ Finset.Icc 1 j, ∑' m : ℤ, ENNReal.ofReal ((L⁻¹) ^ k * (‖latticeCoeff ψ L m‖ / 2)) *
        (∑ p : Paths k, sectorT j k L m (fun _ => β) +
          ∑ p : Paths k, sectorT j k L (-m) (fun _ => β)) := by
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ = _ := Finset.sum_congr rfl fun k _ => hsym k

end

end NlsGge.InfiniteVolume.PositiveEnergy
