import NlsGge.Signed.ScalarRemainderTailsHomog
import NlsGge.Signed.ScalarRemainderTailsWordDegree
import NlsGge.InfiniteVolume.PositiveEnergy.WeightedLimit
import NlsGge.InfiniteVolume.PositiveEnergy.FinitePlaneBound
import NlsGge.Sobolev.WeightedProjection

/-!
# FP-10 clause (3), entire series: degree-wise word-sector bound of the homogeneous components
(hard-chain, round 39)

For `c ∈ X_{S,s,T}` (convex carrier) and the degree-`n` component `p_{j,n}(c) = homCMM j n (c,…,c)`:
* `homCMM_proj_eq`: on every Fourier projection `P_N c`, `p_{j,n}(P_N c)` is the real part of the degree-`n` word
  sum (`wordDeg`) of the certified exact word expansion (`localizedRemainder_fourier_eq`): both sides are the
  coefficients of `t ↦ R_{j,T}(t P_N c)` (`coeff_eq_of_poly_eq`).
* `homCMM_zero`: `p_{j,n} = 0` unless `n = 2k+2`, `1 ≤ k ≤ j`.
* `homCMM_bound`: `|p_{j,2k+2}(c)| ≤ T^{-k} Σ_{paths} T_{j,k,T}(0, β_c)` — the single-`k` part of the certified
  sector bound (`fiber_bound`, `sector_le`), passed to all of `X_{S,s,T}` by continuity along projections.
-/

set_option autoImplicit false
open scoped ENNReal ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive NlsGge.Hierarchy.Positive.FourierWords NlsGge.InfiniteVolume
open NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic NlsGge.Hierarchy.Positive.WordSymbol
open NlsGge.Signed

noncomputable section

/-- single-degree finite-plane sector bound -/
theorem planeDeg_le {L : ℝ} (hL : 0 < L) (cc : ℤ → ℂ) {S : Finset ℤ} (β : ℤ → ℝ)
    (hβ : ∀ n, ‖cc n‖ ≤ β n) (hβe : ∀ n, β (-n) = β n) (j k : ℕ) (hk1 : 1 ≤ k) (hkj : k ≤ j) :
    ENNReal.ofReal (∑ n0 : S, ‖wordDeg L (planeCoeff L cc (S := S)) (planeFreq L)
        (fun _ : Unit => (1 : ℂ)) (fun _ => (0 : ℝ)) j n0 () (2 * k + 2)‖) ≤
      ENNReal.ofReal ((L ^ k)⁻¹) * ∑ p : Paths k, sectorT j k L 0 (fun _ => β) := by
  set c : S → ℂ := planeCoeff L cc (S := S) with hc
  have hf : freq L 0 = 0 := by simp [freq]
  -- each degree part is bounded by the fiber sum of the certified bound
  have hdeg : ∀ n0 : S, ‖wordDeg L c (planeFreq L) (fun _ : Unit => (1 : ℂ)) (fun _ => (0 : ℝ)) j n0 ()
      (2 * k + 2)‖ ≤ ∑ p : Paths k, ∑ lab : Fin (2 * k) → S,
        sectorTerm L c (freq L 0) 1 j k p n0 lab := by
    intro n0
    unfold wordDeg
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_filter_ne_zero]
    have hset : (Finset.univ.filter (fun x : (Fin j → Letter S) × (Fin j → Letter S) =>
        0 < offLen x ∧ offLen x + 2 = 2 * k + 2)).filter
          (fun x => ‖wordTerm L c (planeFreq L) (fun _ : Unit => (1 : ℂ)) (fun _ => (0 : ℝ)) j n0 () x‖ ≠ 0) =
        Finset.univ.filter (fun x : (Fin j → Letter S) × (Fin j → Letter S) =>
          offLen x = 2 * k ∧ wordTerm L c (planeFreq L) (fun _ : Unit => (1 : ℂ)) (fun _ => (0 : ℝ))
            j n0 () x ≠ 0) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, norm_eq_zero]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    rw [hset]
    refine (fiber_bound L hL.le c (planeFreq L) (fun _ : Unit => (1 : ℂ)) (fun _ => (0 : ℝ)) j n0 () k
      hk1 hkj).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun lab _ => ?_
    unfold sectorTerm
    rw [hf]
    simp only [norm_one, mul_one]
  have hnn : ∀ p : Paths k, 0 ≤ ∑ n0 : S, ∑ lab : Fin (2 * k) → S,
      sectorTerm L c (freq L 0) 1 j k p n0 lab :=
    fun p => Finset.sum_nonneg fun n0 _ => Finset.sum_nonneg fun lab _ =>
      sectorTerm_nonneg hL _ _ _ zero_le_one j k p n0 lab
  have hsum : ∑ n0 : S, ‖wordDeg L c (planeFreq L) (fun _ : Unit => (1 : ℂ)) (fun _ => (0 : ℝ)) j n0 ()
      (2 * k + 2)‖ ≤ ∑ p : Paths k, ∑ n0 : S, ∑ lab : Fin (2 * k) → S,
        sectorTerm L c (freq L 0) 1 j k p n0 lab := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun n0 _ => hdeg n0
  refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => hnn p), Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have hts : ∑' n, tupleTerm L j k 0 β n ≤ MO15Analytic.sectorT j k L 0 (fun _ => β) := by
    unfold MO15Analytic.sectorT
    refine ENNReal.tsum_le_tsum fun n => ?_
    unfold tupleTerm
    split_ifs
    · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have hH := tupleH_nonneg L 0 n
      unfold MO15Analytic.hierCoeff
      show _ ≤ (16:ℝ) ^ k * ((2 * j - k).choose k : ℝ) * (MO15Analytic.Hfreq L 0 n) ^ (2 * j - 2 * k)
      have : MO15Analytic.Hfreq L 0 n = tupleH L 0 n := rfl
      rw [this]
      have h4 : (4 : ℝ) ^ k ≤ 16 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have h0 : 0 ≤ ((2 * j - k).choose k : ℝ) * tupleH L 0 n ^ (2 * j - 2 * k) := by positivity
      calc (4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * tupleH L 0 n ^ (2 * j - 2 * k)
          = 4 ^ k * (((2 * j - k).choose k : ℝ) * tupleH L 0 n ^ (2 * j - 2 * k)) := by ring
        _ ≤ 16 ^ k * (((2 * j - k).choose k : ℝ) * tupleH L 0 n ^ (2 * j - 2 * k)) := by gcongr
        _ = _ := by ring
    · exact le_rfl
  refine (sector_le hL cc β hβ hβe j k p 0 1 zero_le_one).trans (le_of_eq_of_le ?_ (mul_le_mul' le_rfl hts))
  rw [mul_one, inv_pow]

variable {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc) (s : ℝ)
  {T : ℝ} (hT : 0 < T)

include hb hT in
theorem homCMM_smul_diag (j n : ℕ) (t : ℝ) (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    homCMM hp hb hS s hT j n (fun _ => t • c) = t ^ n * homCMM hp hb hS s hT j n (fun _ => c) := by
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

include hb hT in
theorem homCMM_diag_eq_zero (j n : ℕ) (hn : (remPoly j).totalDegree < n)
    (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    homCMM hp hb hS s hT j n (fun _ => c) = 0 := by
  rw [homCMM_diag, MvPolynomial.homogeneousComponent_eq_zero _ _ hn, map_zero, map_zero]

theorem coe_real_smul {w : PositiveWeight} {L : ℝ} (t : ℝ) (y : WeightedCircle w L) :
    ((t • y : WeightedCircle w L) : ℤ → ℂ) = fun n => (t : ℂ) * (y : ℤ → ℂ) n := by
  rw [← Complex.coe_smul]
  rfl

theorem proj_real_smul {w : PositiveWeight} {L : ℝ} (N : ℕ) (t : ℝ) (y : WeightedCircle w L) :
    NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) (t • y) =
      t • NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) y := by
  rw [← Complex.coe_smul, ← Complex.coe_smul]
  exact (NlsGge.Pilot.weightedProjectionLinear _ (NlsGge.Pilot.symmetricModes N)).map_smul (t : ℂ) y

include hb hT in
/-- the remainder along the ray `t ↦ t P_N c` is the real part of the graded word sum -/
theorem remainder_ray_words (j N : ℕ) (c : WeightedCircle (convexSobolevWeight hp hS s) T) (t : ℝ) :
    weightedRemainder hp hb hS s hT j (fun _ => (1 : ℝ))
        (t • NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c) =
      ∑ n ∈ Finset.range (2 * j + 3), (∑ n0 : NlsGge.Pilot.symmetricModes N,
        wordDeg T (planeCoeff T (c : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N)) (planeFreq T)
          (fun _ : Unit => (1 : ℂ)) (fun _ => (0 : ℝ)) j n0 () n).re * t ^ n := by
  rw [← proj_real_smul]
  unfold weightedRemainder
  rw [field_projection hp hb hS s hT]
  have hcoef : planeCoeff T ((t • c : WeightedCircle (convexSobolevWeight hp hS s) T) : ℤ → ℂ)
      (S := NlsGge.Pilot.symmetricModes N) =
      fun m => (t : ℂ) * planeCoeff T (c : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N) m := by
    funext m
    rw [coe_real_smul]
    unfold planeCoeff
    ring
  rw [hcoef]
  have h := localizedRemainder_fourier_eq
    (fun m => (t : ℂ) * planeCoeff T (c : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N) m) (planeFreq T)
    (fun _ : Unit => (1 : ℂ)) (fun _ => (0 : ℝ)) hT (fun n => ⟨(n : ℤ), rfl⟩)
    (fun _ => ⟨0, by simp⟩) (φ := fun _ => (1 : ℝ)) contDiff_const (fun _ => rfl)
    (fun x => by simp [NlsGge.Hierarchy.Positive.DerivativePlacement.planeWave]) j
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  simp_rw [wordSum_smul] at h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re] at hre
  rw [hre, Complex.re_sum]
  simp_rw [Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n0 _ => ?_
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_comm]

include hb hT in
/-- `p_{j,n}(P_N c)` is the real part of the degree-`n` word sum -/
theorem homCMM_proj_eq (j n N : ℕ) (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    homCMM hp hb hS s hT j n (fun _ => NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c) =
      (∑ n0 : NlsGge.Pilot.symmetricModes N,
        wordDeg T (planeCoeff T (c : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N)) (planeFreq T)
          (fun _ : Unit => (1 : ℂ)) (fun _ => (0 : ℝ)) j n0 () n).re := by
  set y := NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c with hy
  set D := (remPoly j).totalDegree with hD
  set N0 := D + 2 * j + 3 with hN0
  set A : ℕ → ℝ := fun n => homCMM hp hb hS s hT j n (fun _ => y) with hA
  set Bw : ℕ → ℝ := fun n => (∑ n0 : NlsGge.Pilot.symmetricModes N,
        wordDeg T (planeCoeff T (c : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N)) (planeFreq T)
          (fun _ : Unit => (1 : ℂ)) (fun _ => (0 : ℝ)) j n0 () n).re with hBw
  have hAz : ∀ n, D < n → A n = 0 := fun n hn => homCMM_diag_eq_zero hp hb hS s hT j n hn y
  have hBz : ∀ n, 2 * j + 2 < n → Bw n = 0 := by
    intro n hn
    simp only [hBw]
    rw [Finset.sum_eq_zero fun n0 _ => wordDeg_eq_zero _ _ _ _ _ j n0 () n (fun k _ hk => by omega)]
    simp
  have hL : ∀ t : ℝ, ∑ m ∈ Finset.range N0, A m * t ^ m =
      weightedRemainder hp hb hS s hT j (fun _ => (1 : ℝ)) (t • y) := by
    intro t
    rw [weightedRemainder_eq_sum_homCMM hp hb hS s hT j (t • y)]
    simp_rw [homCMM_smul_diag hp hb hS s hT j _ t y]
    symm
    rw [← Finset.sum_range_add_sum_Ico _ (show D + 1 ≤ N0 by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico (D + 1) N0) fun m hm => by
      rw [hAz m (by simp [Finset.mem_Ico] at hm; omega), zero_mul], add_zero]
    exact Finset.sum_congr rfl fun m _ => by simp only [hA]; ring
  have hR : ∀ t : ℝ, ∑ m ∈ Finset.range N0, Bw m * t ^ m =
      weightedRemainder hp hb hS s hT j (fun _ => (1 : ℝ)) (t • y) := by
    intro t
    rw [hy, remainder_ray_words hp hb hS s hT j N c t]
    rw [← Finset.sum_range_add_sum_Ico _ (show 2 * j + 3 ≤ N0 by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico (2 * j + 3) N0) fun m hm => by
      rw [hBz m (by simp [Finset.mem_Ico] at hm; omega), zero_mul], add_zero]
  by_cases hn : n < N0
  · exact NlsGge.Signed.Periodic.ScalarTails.coeff_eq_of_poly_eq A Bw (fun t => (hL t).trans (hR t).symm) n hn
  · change A n = Bw n
    rw [hAz n (by omega), hBz n (by omega)]

include hb hT in
theorem homCMM_continuous_diag (j n : ℕ) :
    Continuous (fun c : WeightedCircle (convexSobolevWeight hp hS s) T =>
      homCMM hp hb hS s hT j n (fun _ => c)) :=
  (homCMM hp hb hS s hT j n).cont.comp (continuous_pi fun _ => continuous_id)

include hb hT in
/-- `p_{j,n} = 0` unless `n = 2k+2`, `1 ≤ k ≤ j` -/
theorem homCMM_zero (j n : ℕ) (hn : ∀ k, 1 ≤ k → k ≤ j → n ≠ 2 * k + 2)
    (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    homCMM hp hb hS s hT j n (fun _ => c) = 0 := by
  have hlim := ((homCMM_continuous_diag hp hb hS s hT j n).tendsto c).comp
    (NlsGge.Pilot.weightedProjection_tendsto _ c)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun N => ?_)
  simp only [Function.comp_apply]
  rw [homCMM_proj_eq hp hb hS s hT j n N c,
    Finset.sum_eq_zero fun n0 _ => wordDeg_eq_zero _ _ _ _ _ j n0 () n hn]
  simp

include hb hT in
/-- **degree-wise sector bound**: `|p_{j,2k+2}(c)| ≤ T^{-k} Σ_paths T_{j,k,T}(0, β_c)` on `X_{S,s,T}` -/
theorem homCMM_bound (j k : ℕ) (hk1 : 1 ≤ k) (hkj : k ≤ j)
    (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    ENNReal.ofReal |homCMM hp hb hS s hT j (2 * k + 2) (fun _ => c)| ≤
      ENNReal.ofReal ((T ^ k)⁻¹) * ∑ _p : Paths k, sectorT j k T 0
        (fun _ t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖) := by
  have hlim := ENNReal.tendsto_ofReal ((continuous_abs.tendsto _).comp
    (((homCMM_continuous_diag hp hb hS s hT j (2 * k + 2)).tendsto c).comp
      (NlsGge.Pilot.weightedProjection_tendsto _ c)))
  refine le_of_tendsto' hlim fun N => ?_
  simp only [Function.comp_apply]
  rw [homCMM_proj_eq hp hb hS s hT j (2 * k + 2) N c]
  refine le_trans (ENNReal.ofReal_le_ofReal ((Complex.abs_re_le_norm _).trans (norm_sum_le _ _)))
    (planeDeg_le hT (c : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N)
      (fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖) (fun t => le_max_left _ _)
      (fun t => by simp [max_comm]) j k hk1 hkj)

end

end NlsGge.InfiniteVolume.PositiveEnergy
