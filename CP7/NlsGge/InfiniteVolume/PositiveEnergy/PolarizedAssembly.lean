import NlsGge.InfiniteVolume.PositiveEnergy.PolarizedSector
import NlsGge.InfiniteVolume.PositiveEnergy.FinitePlaneG1

/-!
# MO-15 (W6c, part 5): finite-plane derivative bound for a trigonometric multiplier, in `sectorT` form
-/

set_option autoImplicit false
open scoped ENNReal ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive NlsGge.Hierarchy.Positive.FourierWords NlsGge.InfiniteVolume
open NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic NlsGge.Hierarchy.Positive.WordSymbol

noncomputable section

/-- slot-polarized symmetric majorants: slot `i₀` carries `βh`, the others `βc` -/
def betaPol {N : ℕ} (βc βh : ℤ → ℝ) (i₀ : Fin N) : Fin N → ℤ → ℝ :=
  fun i t => if i = i₀ then βh t else βc t

theorem tsum_tupleTermA_le (L : ℝ) (j k : ℕ) (m : ℤ) (β : Fin (2 * k + 2) → ℤ → ℝ) :
    ∑' n, tupleTermA L j k m β n ≤ sectorT j k L m β := by
  unfold sectorT
  refine ENNReal.tsum_le_tsum fun n => ?_
  unfold tupleTermA
  split_ifs
  · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hH := tupleH_nonneg L m n
    unfold hierCoeff
    show _ ≤ (16:ℝ) ^ k * ((2 * j - k).choose k : ℝ) * (Hfreq L m n) ^ (2 * j - 2 * k)
    have : Hfreq L m n = tupleH L m n := rfl
    rw [this]
    have h4 : (4 : ℝ) ^ k ≤ 16 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h0 : 0 ≤ ((2 * j - k).choose k : ℝ) * tupleH L m n ^ (2 * j - 2 * k) := by positivity
    calc (4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * tupleH L m n ^ (2 * j - 2 * k)
        = 4 ^ k * (((2 * j - k).choose k : ℝ) * tupleH L m n ^ (2 * j - 2 * k)) := by ring
      _ ≤ 16 ^ k * (((2 * j - k).choose k : ℝ) * tupleH L m n ^ (2 * j - 2 * k)) := by gcongr
      _ = _ := by ring
  · exact le_rfl

theorem polBound_sum_le {L : ℝ} (hL : 0 < L) (cc hh : ℤ → ℂ) {S : Finset ℤ} (βc βh : ℤ → ℝ)
    (hc : ∀ n, ‖cc n‖ ≤ βc n) (hhh : ∀ n, ‖hh n‖ ≤ βh n) (hc0 : ∀ n, 0 ≤ βc n)
    (hh0 : ∀ n, 0 ≤ βh n) (hce : ∀ n, βc (-n) = βc n)
    (hhe : ∀ n, βh (-n) = βh n) (j : ℕ) (m' : ℤ) (w : ℝ) (hw : 0 ≤ w) :
    ENNReal.ofReal (∑ n0 : S, polBound L (planeCoeff L cc (S := S)) (planeCoeff L hh (S := S))
        (planeFreq L) (freq L m') w j n0) ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((L⁻¹) ^ k * w) *
        ∑ x : Paths k × Fin (2 * k + 2), sectorT j k L m' (betaPol βc βh x.2) := by
  set γ : S → ℂ := planeCoeff L cc (S := S) with hγ
  set η : S → ℂ := planeCoeff L hh (S := S) with hη
  have hnn : ∀ k (p : Paths k) (i₀ : Fin (2 * k + 2)), 0 ≤ ∑ n0 : S, ∑ lab : Fin (2 * k) → S,
      polSector L (planeFreq L) (freq L m') w j k p n0 lab
        (alphaPol (fun n => ‖γ n‖) (fun n => ‖η n‖) i₀) :=
    fun k p i₀ => Finset.sum_nonneg fun n0 _ => Finset.sum_nonneg fun lab _ =>
      polSector_nonneg hL _ _ hw j k p n0 lab _ (fun i n => alphaPol_nonneg γ η i₀ i n)
  have hswap : ∀ k (p : Paths k), ∑ n0 : S, ∑ lab : Fin (2 * k) → S, ∑ i₀ : Fin (2 * k + 2),
      polSector L (planeFreq L) (freq L m') w j k p n0 lab
        (alphaPol (fun n => ‖γ n‖) (fun n => ‖η n‖) i₀) =
      ∑ i₀ : Fin (2 * k + 2), ∑ n0 : S, ∑ lab : Fin (2 * k) → S,
        polSector L (planeFreq L) (freq L m') w j k p n0 lab
          (alphaPol (fun n => ‖γ n‖) (fun n => ‖η n‖) i₀) := by
    intro k p
    rw [Finset.sum_congr rfl (fun n0 _ => Finset.sum_comm)]
    exact Finset.sum_comm
  unfold polBound
  rw [Finset.sum_comm]
  have hk : ∀ k ∈ Finset.Icc 1 j, ∑ n0 : S, ∑ p : Paths k, ∑ lab : Fin (2 * k) → S,
      ∑ i₀ : Fin (2 * k + 2), polSector L (planeFreq L) (freq L m') w j k p n0 lab
        (alphaPol (fun n => ‖γ n‖) (fun n => ‖η n‖) i₀) =
      ∑ p : Paths k, ∑ i₀ : Fin (2 * k + 2), ∑ n0 : S, ∑ lab : Fin (2 * k) → S,
        polSector L (planeFreq L) (freq L m') w j k p n0 lab
          (alphaPol (fun n => ‖γ n‖) (fun n => ‖η n‖) i₀) := by
    intro k _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => hswap k p
  rw [Finset.sum_congr rfl hk]
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg fun i₀ _ => hnn k p i₀)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => Finset.sum_nonneg fun i₀ _ => hnn k p i₀)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i₀ _ => hnn k p i₀), Finset.mul_sum]
  refine Finset.sum_le_sum fun i₀ _ => ?_
  refine (polSector_le hL (S := S) (alphaPol (fun n => ‖γ n‖) (fun n => ‖η n‖) i₀)
    (betaPol βc βh i₀) (fun i n => alphaPol_nonneg γ η i₀ i n)
    (fun i n => by unfold betaPol; split_ifs <;> [exact hh0 n; exact hc0 n])
    (fun i n => ?_) (fun i n => ?_) j p m' w hw).trans (mul_le_mul' le_rfl (tsum_tupleTermA_le L j k m' _))
  · unfold alphaPol betaPol
    split_ifs
    · beta_reduce
      rw [hη, norm_planeCoeff L hL]
      exact mul_le_mul_of_nonneg_left (hhh _) (by positivity)
    · beta_reduce
      rw [hγ, norm_planeCoeff L hL]
      exact mul_le_mul_of_nonneg_left (hc _) (by positivity)
  · unfold betaPol
    split_ifs
    · exact hhe n
    · exact hce n

theorem polBound_nonneg {L : ℝ} (hL : 0 < L) {S : Finset ℤ} (γ η : S → ℂ) (q w : ℝ) (hw : 0 ≤ w)
    (j : ℕ) (n0 : S) : 0 ≤ polBound L γ η (planeFreq L) q w j n0 := by
  unfold polBound
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun lab _ =>
    Finset.sum_nonneg fun i₀ _ => ?_
  exact polSector_nonneg hL q w hw j k p n0 lab _ (fun i n => alphaPol_nonneg γ η i₀ i n)

theorem sym_tsum {L : ℝ} (hL : 0 < L) (φ : ℝ → ℝ) (τ : ℝ) (k : ℕ) (A : ℤ → ℝ≥0∞) :
    ∑' m : ℤ, ENNReal.ofReal ((L⁻¹) ^ k * (‖latticeCoeff (fun x => φ (x - τ)) L m‖ / 2)) *
        (A m + A (-m)) =
      ENNReal.ofReal ((L ^ k)⁻¹) * ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m) * A m := by
  set ψ : ℝ → ℝ := fun x => φ (x - τ) with hψdef
  set c : ℤ → ℝ≥0∞ := fun m => ENNReal.ofReal ((L⁻¹) ^ k * (‖latticeCoeff ψ L m‖ / 2)) with hc
  have hcs : ∀ m, c (-m) = c m := fun m => by simp only [hc, norm_latticeCoeff_neg]
  have h1 : ∑' m : ℤ, c m * A (-m) = ∑' m : ℤ, c m * A m := by
    rw [← (Equiv.neg ℤ).tsum_eq (fun m => c m * A (-m))]
    refine tsum_congr fun m => ?_
    simp only [Equiv.neg_apply, neg_neg, hcs]
  have h2 : ∀ m, ENNReal.ofReal ((L ^ k)⁻¹) * ENNReal.ofReal (multMode φ τ L m) = c m + c m := by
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

/-- **W6c, finite-plane / trigonometric-multiplier derivative bound in `sectorT` form.** -/
theorem trig_deriv_le {L : ℝ} (hL : 0 < L) (cc hh : ℤ → ℂ) {S : Finset ℤ} (βc βh : ℤ → ℝ)
    (hc : ∀ n, ‖cc n‖ ≤ βc n) (hhh : ∀ n, ‖hh n‖ ≤ βh n) (hc0 : ∀ n, 0 ≤ βc n)
    (hh0 : ∀ n, 0 ≤ βh n) (hce : ∀ n, βc (-n) = βc n) (hhe : ∀ n, βh (-n) = βh n)
    (φ : ℝ → ℝ) (τ : ℝ) (M j : ℕ) {g' : ℝ}
    (hg : HasDerivAt (fun t : ℝ => localizedRemainder j (truncReal (fun x => φ (x - τ)) L M) L
      (fourierSeries (aff (planeCoeff L cc (S := S)) (planeCoeff L hh (S := S)) t) (planeFreq L))) g' 0) :
    ENNReal.ofReal |g'| ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) *
        ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m) *
          ∑ x : Paths k × Fin (2 * k + 2), sectorT j k L m (betaPol βc βh x.2) := by
  set ψ : ℝ → ℝ := fun x => φ (x - τ) with hψdef
  set γ : S → ℂ := planeCoeff L cc (S := S) with hγ
  set η : S → ℂ := planeCoeff L hh (S := S) with hη
  have hb := finite_plane_deriv_le hL γ η (planeFreq L) (fun n => ⟨(n : ℤ), rfl⟩) (truncD ψ L M)
    (truncQ L M) (fun b => truncQ_onLattice M b) (truncReal_contDiff ψ L M)
    (truncReal_periodic hL ψ M) (truncReal_eq ψ L M) j hg
  set P : ℝ → ℤ → ℝ := fun q m => ∑ n0 : S, polBound L γ η (planeFreq L) q
    (‖latticeCoeff ψ L m‖ / 2) j n0 with hP
  have hPnn : ∀ q m, 0 ≤ P q m := fun q m =>
    Finset.sum_nonneg fun n0 _ => polBound_nonneg hL γ η q _ (by positivity) j n0
  have hsum : ∑ n0 : S, ∑ b : TruncIdx M, polBound L γ η (planeFreq L) (truncQ L M b)
      ‖truncD ψ L M b‖ j n0 =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (P (2 * Real.pi * (m : ℝ) / L) m +
        P (-(2 * Real.pi * (m : ℝ) / L)) m) := by
    rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [truncQ, if_true, Bool.false_eq_true, if_false, norm_truncD]
    rw [Finset.sum_coe_sort (Finset.Icc (-(M : ℤ)) M)
      (fun m : ℤ => ∑ n0 : S, polBound L γ η (planeFreq L) (2 * Real.pi * (m : ℝ) / L)
        (‖latticeCoeff ψ L m‖ / 2) j n0),
      Finset.sum_coe_sort (Finset.Icc (-(M : ℤ)) M)
      (fun m : ℤ => ∑ n0 : S, polBound L γ η (planeFreq L) (-(2 * Real.pi * (m : ℝ) / L))
        (‖latticeCoeff ψ L m‖ / 2) j n0)]
    simp only [hP, Finset.sum_add_distrib]
  set A : (k : ℕ) → ℤ → ℝ≥0∞ := fun k m =>
    ∑ x : Paths k × Fin (2 * k + 2), sectorT j k L m (betaPol βc βh x.2) with hA
  have hmode : ∀ m : ℤ, ENNReal.ofReal (P (2 * Real.pi * (m : ℝ) / L) m) +
      ENNReal.ofReal (P (-(2 * Real.pi * (m : ℝ) / L)) m) ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((L⁻¹) ^ k * (‖latticeCoeff ψ L m‖ / 2)) *
        (A k m + A k (-m)) := by
    intro m
    have hw : 0 ≤ ‖latticeCoeff ψ L m‖ / 2 := by positivity
    have e1 := polBound_sum_le hL cc hh (S := S) βc βh hc hhh hc0 hh0 hce hhe j m _ hw
    have e2 := polBound_sum_le hL cc hh (S := S) βc βh hc hhh hc0 hh0 hce hhe j (-m) _ hw
    rw [freq_neg] at e2
    have e1' : ENNReal.ofReal (P (2 * Real.pi * (m : ℝ) / L) m) ≤ _ := e1
    refine (add_le_add e1' e2).trans (le_of_eq ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add]
  calc ENNReal.ofReal |g'| ≤ ENNReal.ofReal (∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        (P (2 * Real.pi * (m : ℝ) / L) m + P (-(2 * Real.pi * (m : ℝ) / L)) m)) :=
        ENNReal.ofReal_le_ofReal (hsum ▸ hb)
    _ = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (ENNReal.ofReal (P (2 * Real.pi * (m : ℝ) / L) m) +
          ENNReal.ofReal (P (-(2 * Real.pi * (m : ℝ) / L)) m)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => add_nonneg (hPnn _ _) (hPnn _ _))]
        exact Finset.sum_congr rfl fun m _ => ENNReal.ofReal_add (hPnn _ _) (hPnn _ _)
    _ ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ∑ k ∈ Finset.Icc 1 j,
          ENNReal.ofReal ((L⁻¹) ^ k * (‖latticeCoeff ψ L m‖ / 2)) * (A k m + A k (-m)) :=
        Finset.sum_le_sum fun m _ => hmode m
    _ ≤ ∑' m : ℤ, ∑ k ∈ Finset.Icc 1 j,
          ENNReal.ofReal ((L⁻¹) ^ k * (‖latticeCoeff ψ L m‖ / 2)) * (A k m + A k (-m)) :=
        ENNReal.sum_le_tsum _
    _ = ∑ k ∈ Finset.Icc 1 j, ∑' m : ℤ,
          ENNReal.ofReal ((L⁻¹) ^ k * (‖latticeCoeff ψ L m‖ / 2)) * (A k m + A k (-m)) := by
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ = _ := Finset.sum_congr rfl fun k _ => sym_tsum hL φ τ k (A k)

end

end NlsGge.InfiniteVolume.PositiveEnergy
