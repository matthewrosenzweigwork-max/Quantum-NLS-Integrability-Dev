import NlsGge.Signed.ScalarRemainderTailsXS

/-!
# FP-10: total (J = 0) hierarchy sums and clause (2') on Fourier projections (hard-chain, round 38)

* `derivTails_XS`: clause (2') including every Fourier projection `P_N c`, `P_N h` (contractions).
* `scalarTotal_XS`, `derivTotal_XS`: the whole absolute series `Σ_j a_j |R_{j,L}(c)|`, `Σ_j a_j |DR_{j,L}(c)[h]|`
  is bounded on norm balls uniformly in `L ≥ 1` (first conjunct of `uniform_tail_periodic`, the `j = 0` term
  vanishes because its sector sum over `Icc 1 0` is empty).  These are the source's two numerical majorants.
-/

set_option autoImplicit false
open scoped ENNReal ContDiff

namespace NlsGge.Signed.Periodic.ScalarTails

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
open NlsGge.Hierarchy.Positive.WordSymbol NlsGge.Signed

noncomputable section

/-- **FP-10 clause (2') on `X_{S,s,L}`**, including every Fourier projection. -/
theorem derivTails_XS {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r)
    {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    ∀ M : ℝ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ L : ℝ, 1 ≤ L →
      ∀ c h : WeightedCircle (sobolevWeight S hSpos s) L, ‖c‖ ≤ M → ‖h‖ ≤ 1 →
        (∑' j : ℕ, (if J < j then ENNReal.ofReal (a j *
          |fderiv ℝ (fun c : WeightedCircle (sobolevWeight S hSpos s) L =>
            NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
              ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2) c h|) else 0)
          ≤ ENNReal.ofReal ε) ∧
        ∀ N : ℕ, ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j *
          |fderiv ℝ (fun c : WeightedCircle (sobolevWeight S hSpos s) L =>
            NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
              ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2)
            (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c)
            (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h)|) else 0)
          ≤ ENNReal.ofReal ε := by
  intro M ε hε
  obtain ⟨J₀, hJ₀⟩ := derivTails_XS_main hp hb hcS hlow hSpos ha0 haB hs1 hs2 M ε hε
  refine ⟨J₀, fun J hJ L hL c h hc hh => ⟨hJ₀ J hJ L hL c h hc hh, fun N => ?_⟩⟩
  exact hJ₀ J hJ L hL _ _ ((NlsGge.Pilot.weightedProjection_norm_le _ _ c).trans hc)
    ((NlsGge.Pilot.weightedProjection_norm_le _ _ h).trans hh)

/-- Slot bound on `X_{F,s,L}` from a ball of `X_{S,s,L}` (shared by the two totals). -/
theorem slot_ball_XS {p b : ℝ} (hp0 : 0 < p) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) (s : ℝ) (M : ℝ) {L : ℝ}
    (v : WeightedCircle (sobolevWeight S hSpos s) L) (hv : ‖v‖ ≤ max M 1) :
    ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight hp0 (isConvexReference_factorialWeight p b) s).toFun
        (freq L t) * (max ‖(v : ℤ → ℂ) t‖ ‖(v : ℤ → ℂ) (-t)‖) ^ 2) ≤
      ENNReal.ofReal ((Real.sqrt (2 * cS⁻¹) * max M 1) ^ 2) := by
  have hF := isConvexReference_factorialWeight p b
  have h1 := slot_norm_le hp0 hF s (inclF hp0 hcS hlow hSpos s L v)
  have hcoe : ((inclF hp0 hcS hlow hSpos s L v : WeightedCircle
      (convexSobolevWeight hp0 hF s) L) : ℤ → ℂ) = (v : ℤ → ℂ) :=
    funext fun n => NlsGge.Pilot.weightedComparison_apply _ _ cS⁻¹ (inv_nonneg.mpr hcS.le)
      (weight_comparison hp0 hcS hlow hSpos s L) v n
  rw [hcoe] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 := NlsGge.Pilot.weightedComparison_norm_sq_le _ _ cS⁻¹ (inv_nonneg.mpr hcS.le)
    (weight_comparison hp0 hcS hlow hSpos s L) v
  have h3 : ‖v‖ ^ 2 ≤ (max M 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have h4 : (Real.sqrt (2 * cS⁻¹) * max M 1) ^ 2 = 2 * cS⁻¹ * (max M 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hci : 0 ≤ cS⁻¹ := inv_nonneg.mpr hcS.le
  have h5 : ‖(inclF hp0 hcS hlow hSpos s L v : WeightedCircle (convexSobolevWeight hp0 hF s) L)‖ ^ 2
      ≤ cS⁻¹ * ‖v‖ ^ 2 := h2
  rw [h4]
  nlinarith [mul_le_mul_of_nonneg_left h3 hci]

/-- Whole scalar series bounded on balls, uniformly in `L ≥ 1`. -/
theorem scalarTotal_XS {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r)
    {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) (M : ℝ) :
    ∃ T : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ c : WeightedCircle (sobolevWeight S hSpos s) L, ‖c‖ ≤ M →
      ∑' j : ℕ, ENNReal.ofReal (a j *
          |NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2|)
        ≤ ENNReal.ofReal T := by
  have hp0 : 0 < p := by linarith
  have hF := isConvexReference_factorialWeight p b
  obtain ⟨⟨T, hT⟩, _⟩ := uniform_tail_periodic hp hb hF (s := s) (by linarith) hs2 (B := B)
    (fun j => ⟨ha0 j, haB j⟩) 4 (Real.sqrt (2 * cS⁻¹) * max M 1) (by norm_num)
  refine ⟨T, fun L hL c hc => ?_⟩
  have hL0 : 0 < L := by linarith
  set bc : ℤ → ℝ := fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖ with hbc
  have hslot := slot_ball_XS hp0 hcS hlow hSpos s M c (hc.trans (le_max_left _ _))
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_)
    (hT 0 L hL (fun k => Paths k) (fun k => by
        have := card_paths_le k
        calc (Fintype.card (Paths k) : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast this
          _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega))
      (fun k _ _ t => bc t)
      (fun k x i t => le_trans (norm_nonneg _) (le_max_left _ _))
      (fun k x i => hslot))
  rw [ENNReal.ofReal_mul (ha0 j)]
  have hG := mul_le_mul' (le_refl (ENNReal.ofReal (a j))) (periodicG1_XS hp0 hb hcS hlow hSpos s hL0 j c)
  by_cases hj : 0 < j
  · simp only [if_pos hj]; exact hG
  · have hj0 : j = 0 := by omega
    subst hj0
    simp only [lt_irrefl, if_false]
    refine hG.trans (le_of_eq ?_)
    simp

/-- Whole common-direction derivative series bounded on balls, uniformly in `L ≥ 1`. -/
theorem derivTotal_XS {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r)
    {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) (M : ℝ) :
    ∃ T : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ c h : WeightedCircle (sobolevWeight S hSpos s) L, ‖c‖ ≤ M → ‖h‖ ≤ 1 →
      ∑' j : ℕ, ENNReal.ofReal (a j *
          |fderiv ℝ (fun c : WeightedCircle (sobolevWeight S hSpos s) L =>
            NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
              ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2) c h|)
        ≤ ENNReal.ofReal T := by
  have hp0 : 0 < p := by linarith
  have hF := isConvexReference_factorialWeight p b
  obtain ⟨⟨T, hT⟩, _⟩ := uniform_tail_periodic hp hb hF (s := s) (by linarith) hs2 (B := B)
    (fun j => ⟨ha0 j, haB j⟩) 8 (Real.sqrt (2 * cS⁻¹) * max M 1) (by norm_num)
  refine ⟨T, fun L hL c h hc hh => ?_⟩
  have hL0 : 0 < L := by linarith
  set bc : ℤ → ℝ := fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖ with hbc
  set bh : ℤ → ℝ := fun t => max ‖(h : ℤ → ℂ) t‖ ‖(h : ℤ → ℂ) (-t)‖ with hbh
  have hcc := slot_ball_XS hp0 hcS hlow hSpos s M c (hc.trans (le_max_left _ _))
  have hhh := slot_ball_XS hp0 hcS hlow hSpos s M h (hh.trans (le_max_right _ _))
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_)
    (hT 0 L hL (fun k => Paths k × Fin (2 * k + 2)) (fun k => card_slot_family_le k)
      (fun k x i t => betaPol bc bh x.2 i t)
      (fun k x i t => by
        unfold betaPol; split_ifs <;> exact (norm_nonneg _).trans (le_max_left _ _))
      (fun k x i => by
        unfold betaPol
        by_cases hix : i = x.2
        · simp only [hix, if_true]; exact hhh
        · simp only [hix, if_false]; exact hcc))
  rw [ENNReal.ofReal_mul (ha0 j)]
  have hG := mul_le_mul' (le_refl (ENNReal.ofReal (a j))) (derivBoundXS hp0 hb hcS hlow hSpos s hL0 j c h)
  by_cases hj : 0 < j
  · simp only [if_pos hj]; exact hG
  · have hj0 : j = 0 := by omega
    subst hj0
    simp only [lt_irrefl, if_false]
    refine hG.trans (le_of_eq ?_)
    simp

end

end NlsGge.Signed.Periodic.ScalarTails
