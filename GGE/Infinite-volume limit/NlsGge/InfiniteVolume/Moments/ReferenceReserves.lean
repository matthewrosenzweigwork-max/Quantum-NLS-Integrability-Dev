import NlsGge.Signed.FixedChargeReserves
import NlsGge.InfiniteVolume.Moments.CovarianceMoments
import NlsGge.Signed.ChargeInterpolationProofFinal
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Dependency-independent ingredients for MO-13 and MO-04


These are deterministic reference/product and charge-absorption lemmas. They
assert no canonical law, partition identification, or physical convergence.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Hierarchy.Positive

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- The uniform margin and coefficient bound, including reserve index zero. -/
theorem uniform_reference_decrement {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η) :
    ∀ j : ℕ, IsConvexReferenceWith p b (decrementSeq p b σ j (η / 4))
      (B + η / 4) (3 * η / 4) := by
  intro j
  convert (FixedCharge.reference_decrement hp hb hσ j).1 using 1
  ring

/-- Literal Finsupp coefficient spelling used by the approved MO-13 packet. -/
theorem singleton_decrement_eq (p b : ℝ) (σ : ℕ → ℝ) (η : ℝ) (j : ℕ) :
    (fun i => σ i + (Finsupp.single j (-(η * factorialWeight p b j / 4)) : ℕ →₀ ℝ) i) =
      decrementSeq p b σ j (η / 4) := by
  funext i
  by_cases hi : i = j
  · subst i
    simp only [Finsupp.single_eq_same, decrementSeq, ite_true]
    ring
  · simp only [Finsupp.single_apply, Ne.symm hi, ite_false, add_zero,
      decrementSeq, hi, sub_zero]

/-- Nonnegative summable deficits give summable logarithms and the actual
proper-complex product, with no square root in any factor. -/
theorem log_ratio_product {ι : Type*} (a δ : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hδ : ∀ i, 0 ≤ δ i)
    (hsmall : ∀ i, δ i / a i ≤ 1 / 2)
    (hs : Summable (fun i => δ i / a i)) :
    (∀ i, 0 ≤ Real.log (a i / (a i - δ i))) ∧
    Summable (fun i => Real.log (a i / (a i - δ i))) ∧
    (∑' i, Real.log (a i / (a i - δ i))) ≤ 2 * ∑' i, δ i / a i ∧
    HasProd (fun i => a i / (a i - δ i))
      (Real.exp (∑' i, Real.log (a i / (a i - δ i)))) := by
  have hden : ∀ i, 0 < a i - δ i := by
    intro i
    have h := (div_le_iff₀ (ha i)).mp (hsmall i)
    linarith only [h, ha i]
  have hpos : ∀ i, 0 < a i / (a i - δ i) := fun i => div_pos (ha i) (hden i)
  have hnonneg : ∀ i, 0 ≤ Real.log (a i / (a i - δ i)) := by
    intro i
    apply Real.log_nonneg
    exact (one_le_div (hden i)).mpr (sub_le_self _ (hδ i))
  have hle : ∀ i, Real.log (a i / (a i - δ i)) ≤ 2 * (δ i / a i) := by
    intro i
    have h := Real.log_le_log (hpos i)
      (FixedCharge.ratio_le_exp (ha i) (hδ i) (hsmall i))
    rwa [Real.log_exp] at h
  have hlog : Summable (fun i => Real.log (a i / (a i - δ i))) :=
    Summable.of_nonneg_of_le hnonneg hle (hs.mul_left 2)
  refine ⟨hnonneg, hlog, ?_, Real.hasProd_of_hasSum_log hpos hlog.hasSum⟩
  calc (∑' i, Real.log (a i / (a i - δ i))) ≤ ∑' i, 2 * (δ i / a i) :=
      hlog.tsum_le_tsum hle (hs.mul_left 2)
    _ = _ := tsum_mul_left

/-- All-index, same-radius summable logarithms with their genuine product and
an extensive bound. The constant precedes both the charge index and period. -/
theorem all_index_log_product {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (L : ℝ), 1 ≤ L →
      let q := fun n : ℤ => evenSeries σ (physicalFrequency L n) /
        evenSeries (decrementSeq p b σ j (η / 4)) (physicalFrequency L n)
      (∀ n, 0 ≤ Real.log (q n)) ∧ Summable (fun n => Real.log (q n)) ∧
      HasProd q (Real.exp (∑' n, Real.log (q n))) ∧
      (∑' n, Real.log (q n)) ≤ C * L * ((j : ℝ) + 1) ^ (p / 2 - 1) := by
  have hp0 : 0 < p := by linarith only [hp]
  obtain ⟨C, hC, hcov⟩ := covariance_moments_same_radius p b η hp hb hσ.2.1
  have hη : 0 < η := hσ.2.1
  refine ⟨η * C / 2, by positivity, fun j L hL => ?_⟩
  let d : ℝ := η * factorialWeight p b j / 4
  let a : ℤ → ℝ := fun n => evenSeries σ (physicalFrequency L n)
  let δ : ℤ → ℝ := fun n => d * physicalFrequency L n ^ (2 * j)
  have hd : 0 ≤ d := div_nonneg
    (mul_nonneg hη.le (factorialWeight_nonneg p b j)) (by norm_num)
  have ha : ∀ n, 0 < a n := fun n =>
    IsConvexReference.evenSeries_pos hp0 ⟨B, η, hσ⟩ _
  have hδ : ∀ n, 0 ≤ δ n := fun n =>
    mul_nonneg hd (Even.pow_nonneg ⟨j, by omega⟩ _)
  have hsmall : ∀ n, δ n / a n ≤ 1 / 2 := fun n =>
    ((FixedCharge.reference_decrement hp hb hσ j).2 (physicalFrequency L n)).2.trans
      (by norm_num)
  have hmoment := (hcov σ B hσ.2.2.1 (convexReference_ge hp0 hσ) j L hL).2
  simp only [pow_abs_two_mul] at hmoment
  change Summable (fun n : ℤ => physicalFrequency L n ^ (2 * j) /
      evenSeries σ (physicalFrequency L n)) ∧
    (1 / L) * (∑' n : ℤ, physicalFrequency L n ^ (2 * j) /
      evenSeries σ (physicalFrequency L n)) ≤
      C * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) *
        ((j : ℝ) + 1) ^ (p / 2 - 1) at hmoment
  have hs : Summable (fun n => δ n / a n) := by
    simpa only [δ, a, mul_div_assoc] using hmoment.1.mul_left d
  obtain ⟨hnn, hlog, hbound, hprod⟩ := log_ratio_product a δ ha hδ hsmall hs
  have hdec : ∀ n, evenSeries (decrementSeq p b σ j (η / 4)) (physicalFrequency L n) =
      a n - δ n := by
    intro n
    rw [evenSeries_decrement hp0 hσ.2.2.1]
    dsimp only [a, δ, d]
    ring
  dsimp only
  simp_rw [hdec]
  refine ⟨hnn, hlog, hprod, hbound.trans ?_⟩
  have hsum : (∑' n, δ n / a n) =
      d * ∑' n : ℤ, physicalFrequency L n ^ (2 * j) / evenSeries σ (physicalFrequency L n) := by
    simp only [δ, a, mul_div_assoc, tsum_mul_left]
  rw [hsum]
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hm : (∑' n : ℤ, physicalFrequency L n ^ (2 * j) /
      evenSeries σ (physicalFrequency L n)) ≤
      L * (C * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) *
        ((j : ℝ) + 1) ^ (p / 2 - 1)) := by
    have ht := (mul_le_mul_of_nonneg_left hmoment.2 hL0.le)
    simpa only [← mul_assoc, mul_one_div_cancel hL0.ne', one_mul] using ht
  calc 2 * (d * ∑' n : ℤ, physicalFrequency L n ^ (2 * j) /
        evenSeries σ (physicalFrequency L n)) ≤
      2 * (d * (L * (C * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) *
        ((j : ℝ) + 1) ^ (p / 2 - 1)))) := by gcongr
    _ = η * C / 2 * L * ((j : ℝ) + 1) ^ (p / 2 - 1) := by
      dsimp only [d, factorialWeight]
      have hbpow : b ^ (2 * j) ≠ 0 := pow_ne_zero _ hb.ne'
      have hfac : (j.factorial : ℝ) ^ p ≠ 0 :=
        (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos j) p).ne'
      field_simp
      ring

/-- Uniform absorption on a compact set of coefficient vectors, for any finite
list of charge indices. Repeated indices and the empty list are permitted. -/
theorem compact_charge_absorption (r : ℕ) (J : Fin r → ℕ)
    (K : Set (Fin r → ℝ)) (hK : IsCompact K) (q : ℝ) (hq : 0 ≤ q)
    (k : ℕ) (hJ : ∀ i, J i < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ K, ∀ (L : ℝ), 0 < L → ∀ u : SmoothPeriodic L,
      q * |∑ i : Fin r, a i * periodCharge (J i) L u.val.toFun| ≤
        ε * periodCharge k L u.val.toFun + C * L := by
  obtain ⟨R, hR⟩ := hK.bddAbove_image (f := fun a => ‖a‖) continuous_norm.continuousOn
  let T : ℝ := q * max R 0
  have hT : 0 ≤ T := mul_nonneg hq (le_max_right _ _)
  obtain ⟨C, hC, hbound⟩ := NlsGge.Signed.CIProof.finite_sublinear_power_absorption
    (Finset.univ : Finset (Fin r)) (fun _ => T)
    (fun i => ((J i : ℝ) + 1) / ((k : ℝ) + 1)) (fun _ _ => hT)
    (fun i _ => by positivity)
    (fun i _ => by
      rw [div_lt_one (by positivity)]
      have hi : (J i : ℝ) < k := by exact_mod_cast hJ i
      linarith only [hi]) ε hε
  refine ⟨C, hC, fun a ha L hL u => ?_⟩
  let x : ℝ := periodCharge k L u.val.toFun / L
  have hx : 0 ≤ x := div_nonneg (periodCharge_nonneg k L hL.le _) hL.le
  have hcoeff : ∀ i, q * |a i| ≤ T := by
    intro i
    apply mul_le_mul_of_nonneg_left _ hq
    exact (le_trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i)
      (hR ⟨a, ha, rfl⟩)).trans (le_max_left _ _)
  have habs : q * |∑ i : Fin r, a i * periodCharge (J i) L u.val.toFun| ≤
      ∑ i : Fin r, T * periodCharge (J i) L u.val.toFun := by
    calc q * |∑ i : Fin r, a i * periodCharge (J i) L u.val.toFun| ≤
        q * ∑ i : Fin r, |a i * periodCharge (J i) L u.val.toFun| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hq
      _ = ∑ i : Fin r, (q * |a i|) * periodCharge (J i) L u.val.toFun := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (periodCharge_nonneg _ L hL.le _)]
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hcoeff i) (periodCharge_nonneg _ L hL.le _)
  have hinterp : ∀ i : Fin r, T * periodCharge (J i) L u.val.toFun ≤
      L * (T * x ^ (((J i : ℝ) + 1) / ((k : ℝ) + 1))) := by
    intro i
    have hi := (charge_interpolation.1 L hL u (J i) k (hJ i)).2.2
    rw [div_le_iff₀ hL] at hi
    calc T * periodCharge (J i) L u.val.toFun ≤
        T * (x ^ (((J i : ℝ) + 1) / ((k : ℝ) + 1)) * L) :=
        mul_le_mul_of_nonneg_left hi hT
      _ = _ := by ring
  calc q * |∑ i : Fin r, a i * periodCharge (J i) L u.val.toFun| ≤
      ∑ i : Fin r, T * periodCharge (J i) L u.val.toFun := habs
    _ ≤ ∑ i : Fin r, L * (T * x ^ (((J i : ℝ) + 1) / ((k : ℝ) + 1))) :=
      Finset.sum_le_sum fun i _ => hinterp i
    _ = L * ∑ i : Fin r, T * x ^ (((J i : ℝ) + 1) / ((k : ℝ) + 1)) :=
      (Finset.mul_sum ..).symm
    _ ≤ L * (ε * x + C) := mul_le_mul_of_nonneg_left (hbound x hx) hL.le
    _ = ε * periodCharge k L u.val.toFun + C * L := by dsimp only [x]; field_simp

/-- Simultaneous absorption of a finite physical tilt and a finite list of
charge strengths. The single constant precedes both period and parameters. -/
theorem compact_tilt_charge_absorption (m r : ℕ) (J : Fin r → ℕ)
    (K : Set ((Fin (m + 1) → ℝ) × (Fin r → ℝ))) (hK : IsCompact K)
    (q : ℝ) (hq : 0 ≤ q) (k : ℕ) (hmk : m < k) (hJ : ∀ i, J i < k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ K, ∀ (L : ℝ), 0 < L → ∀ u : SmoothPeriodic L,
      |∑ i : Fin (m + 1), a.1 i * periodCharge i.val L u.val.toFun| +
        q * (∑ i : Fin r, a.2 i * periodCharge (J i) L u.val.toFun) ≤
      ε * periodCharge k L u.val.toFun + C * L := by
  obtain ⟨C₁, hC₁, h₁⟩ := compact_charge_absorption (m + 1) (fun i => i.val)
    (Prod.fst '' K) (hK.image continuous_fst) 1 zero_le_one k
    (fun i => lt_of_le_of_lt (Nat.lt_succ_iff.mp i.2) hmk) (ε / 2)
    (half_pos hε)
  obtain ⟨C₂, hC₂, h₂⟩ := compact_charge_absorption r J
    (Prod.snd '' K) (hK.image continuous_snd) q hq k hJ (ε / 2) (half_pos hε)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun a ha L hL u => ?_⟩
  have hfirst := h₁ a.1 ⟨a, ha, rfl⟩ L hL u
  have hsecond := h₂ a.2 ⟨a, ha, rfl⟩ L hL u
  have hsecond' := mul_le_mul_of_nonneg_left
    (le_abs_self (∑ i : Fin r, a.2 i * periodCharge (J i) L u.val.toFun)) hq
  linarith only [hfirst, hsecond, hsecond']

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
