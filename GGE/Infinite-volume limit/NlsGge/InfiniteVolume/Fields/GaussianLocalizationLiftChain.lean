import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftCommutator
import NlsGge.InfiniteVolume.Fields.LocalizationOperators

/-!
# ST-07 R5 (signed worker): the harmonic lift as a weighted-space statement

(1) `commutator_clm_identity`: for the commutator CLM `A` of `exists_convex_commutator`,
`A ((χ₁ m)^) = (χ₀ m)^` as sequences.
(2) `lift_chain_bound`: along a nested chain `χ_0 ≺ χ_1 ≺ ... ≺ χ_N`, the weighted-space norm of
`(χ_0 m)^` at level `s - N d` is bounded by a constant (independent of `m`) times the norm of
`(χ_N m)^` at level `s`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace NlsGge.Probability.Lift

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.InfiniteVolume.PositiveEnergy
  NlsGge.Signed NlsGge.Thermodynamic.GaussianLocalization

/-- Transport of the commutator CLM to a level given by an equation. -/
theorem exists_convex_commutator_at {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) {T : ℝ} (hT : 0 < T) {t t' : ℝ}
    (ht : t - (1 - 2 / p) = t') :
    ∃ A : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc t) T →L[ℂ]
        WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc t') T,
      ∀ (z : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc t) T) (m : ℤ),
        HasSum (fun n : ℤ =>
          (((evenSeries sc (freq T m) - evenSeries sc (freq T n)) /
              evenSeries sc (freq T m) : ℝ) : ℂ) *
            ((T⁻¹ : ℝ) : ℂ) * multiplierFT χ (freq T m - freq T n) *
              (z : ℤ → ℂ) n) ((A z : ℤ → ℂ) m) := by
  subst ht
  exact exists_convex_commutator hp hb hsc hσ hσp hχ hc hT t

/-- The commutator CLM maps `(χ₁ m)^` to `(χ₀ m)^`. -/
theorem commutator_clm_identity {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (hσ1 : 1 ≤ σ) (hσp : σ < p / 2)
    {χ0 χ1 : ℝ → ℝ} (h0 : IsGevrey σ χ0) (hc0 : HasCompactSupport χ0) (h1 : IsGevrey σ χ1)
    {T a : ℝ} (hT : 0 < T) (hsupp0 : tsupport χ0 ⊆ Ioo a (a + T))
    (hsupp1 : tsupport χ1 ⊆ Ioo a (a + T))
    (hone : ∀ x ∈ tsupport χ0, χ1 x = 1) {m : ℝ → ℂ} (hm : Continuous m) {I : Set ℝ}
    (hI : tsupport χ0 ⊆ I)
    (hloc : ∀ h : ℝ → ℝ, IsGevrey σ h → HasCompactSupport h → tsupport h ⊆ I →
      ∫ x : ℝ, m x * ((∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) h x : ℝ) : ℂ) = 0)
    {t t' : ℝ} (ht : t - (1 - 2 / p) = t')
    (A : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc t) T →L[ℂ]
        WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc t') T)
    (hA : ∀ (z : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc t) T)
        (k : ℤ), HasSum (fun n : ℤ =>
          (((evenSeries sc (freq T k) - evenSeries sc (freq T n)) /
              evenSeries sc (freq T k) : ℝ) : ℂ) *
            ((T⁻¹ : ℝ) : ℂ) * multiplierFT χ0 (freq T k - freq T n) *
              (z : ℤ → ℂ) n) ((A z : ℤ → ℂ) k))
    (z : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc t) T)
    (hz : (z : ℤ → ℂ) = cellFourierCoeff T (fun x => (χ1 x : ℂ) * m x)) :
    (A z : ℤ → ℂ) = cellFourierCoeff T (fun x => (χ0 x : ℂ) * m x) := by
  funext k
  have h1' := hA z k
  rw [hz] at h1'
  have h2 := commutator_identity_tested (lt_trans (by norm_num) hp) hσ1 (by linarith) hb hsc
    h0 hc0 h1 hT hsupp0 hsupp1 hone hm hI hloc k
  exact h1'.unique h2

/-- **Harmonic lift (R5).**  Along a nested Gevrey chain `χ_0 ≺ ... ≺ χ_N` in one cell of the
circle of length `T`, for every continuous `m` harmonic on `I ⊇ tsupport χ_i` (`i < N`) against
compact real Gevrey tests, `(χ_0 m)^` lies in the weighted space of level `s - N d`
(`d = 1 - 2/p`) with norm at most `C ‖(χ_N m)^‖_{level s}`; `C` does not depend on `m`. -/
theorem lift_chain_bound {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (hσ1 : 1 ≤ σ) (hσp : σ < p / 2)
    {T a : ℝ} (hT : 0 < T) (N : ℕ) (χ : ℕ → ℝ → ℝ)
    (hχG : ∀ i, i ≤ N → IsGevrey σ (χ i)) (hχc : ∀ i, i ≤ N → HasCompactSupport (χ i))
    (hsupp : ∀ i, i ≤ N → tsupport (χ i) ⊆ Ioo a (a + T))
    (hnest : ∀ i, i < N → ∀ x ∈ tsupport (χ i), χ (i + 1) x = 1)
    (I : Set ℝ) (hI : ∀ i, i < N → tsupport (χ i) ⊆ I) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℝ → ℂ, Continuous m →
      (∀ h : ℝ → ℝ, IsGevrey σ h ∧ HasCompactSupport h → tsupport h ⊆ I →
        Integrable (fun x : ℝ => m x * ((∑' j : ℕ, sc j * (-1 : ℝ) ^ j *
          iteratedDeriv (2 * j) h x : ℝ) : ℂ)) ∧
        ∫ x : ℝ, m x * ((∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) h x : ℝ) : ℂ) = 0) →
      ∀ zN : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T,
        (zN : ℤ → ℂ) = cellFourierCoeff T (fun x => (χ N x : ℂ) * m x) →
        ∃ z0 : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc
            (s - N * (1 - 2 / p))) T,
          (z0 : ℤ → ℂ) = cellFourierCoeff T (fun x => (χ 0 x : ℂ) * m x) ∧ ‖z0‖ ≤ C * ‖zN‖ := by
  have hσ0 : 0 < σ := by linarith
  have P : ∀ j : ℕ, j ≤ N → ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, t = s - j * (1 - 2 / p) →
      ∀ m : ℝ → ℂ, Continuous m →
      (∀ h : ℝ → ℝ, IsGevrey σ h → HasCompactSupport h → tsupport h ⊆ I →
        ∫ x : ℝ, m x * ((∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) h x : ℝ) : ℂ) = 0) →
      ∀ zN : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T,
        (zN : ℤ → ℂ) = cellFourierCoeff T (fun x => (χ N x : ℂ) * m x) →
        ∃ z : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc t) T,
          (z : ℤ → ℂ) = cellFourierCoeff T (fun x => (χ (N - j) x : ℂ) * m x) ∧
            ‖z‖ ≤ K * ‖zN‖ := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨1, zero_le_one, fun t ht m hm hH zN hzN => ?_⟩
      have : t = s := by simpa using ht
      subst this
      exact ⟨zN, by simpa using hzN, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨K, hK0, hK⟩ := ih (by omega)
      have hi : N - j = (N - (j + 1)) + 1 := by omega
      obtain ⟨A, hA⟩ := exists_convex_commutator_at (t := s - j * (1 - 2 / p))
        (t' := s - (j + 1 : ℕ) * (1 - 2 / p)) hp hb hsc hσ0 hσp
        (hχG (N - (j + 1)) (by omega)) (hχc (N - (j + 1)) (by omega)) hT
        (by push_cast; ring)
      refine ⟨‖A‖ * K, mul_nonneg (norm_nonneg _) hK0, fun t ht m hm hH zN hzN => ?_⟩
      subst ht
      obtain ⟨z1, hz1, hz1n⟩ := hK _ rfl m hm hH zN hzN
      rw [hi] at hz1
      refine ⟨A z1, ?_, ?_⟩
      · exact commutator_clm_identity hp hb hsc hσ1 hσp (hχG _ (by omega)) (hχc _ (by omega))
          (hχG _ (by omega)) hT (hsupp _ (by omega)) (hsupp _ (by omega))
          (hnest _ (by omega)) hm (hI _ (by omega)) hH (by push_cast; ring) A hA z1 hz1
      · calc ‖A z1‖ ≤ ‖A‖ * ‖z1‖ := A.le_opNorm z1
          _ ≤ ‖A‖ * (K * ‖zN‖) := mul_le_mul_of_nonneg_left hz1n (norm_nonneg _)
          _ = ‖A‖ * K * ‖zN‖ := by ring
  obtain ⟨K, hK0, hK⟩ := P N le_rfl
  refine ⟨K, hK0, fun m hm hH zN hzN => ?_⟩
  obtain ⟨z, hz, hzn⟩ := hK _ rfl m hm (fun h hg hc hs => (hH h ⟨hg, hc⟩ hs).2) zN hzN
  exact ⟨z, by simpa using hz, hzn⟩

end NlsGge.Probability.Lift
