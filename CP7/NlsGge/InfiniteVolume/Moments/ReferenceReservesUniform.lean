import NlsGge.InfiniteVolume.Moments.ReferenceReservesPhysical
import NlsGge.Signed.FiniteGapLimitNorm

/-!
# Uniform finite free products and exact relative reserve ratios

MO-13 / FP-11: all-index control of the proper-complex free-product factor,
and the exact finite-gap moment identity in the relative normalization used
by FP-04. These identities do not assert positive lower bounds uniform in
active sets or convergence of canonical laws.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Same-radius, all-index free-product estimate, uniform over every finite
coordinate set. The constant precedes j, L and the active set; zero is retained. -/
theorem all_index_finite_free_ratio {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (L : ℝ), 1 ≤ L → ∀ Λ : Finset ℤ,
      (∏ n ∈ Λ, Real.pi /
        evenSeries (decrementSeq p b σ j (η / 4)) (physicalFrequency L n)) /
      (∏ n ∈ Λ, Real.pi / evenSeries σ (physicalFrequency L n)) ≤
        Real.exp (C * L * ((j : ℝ) + 1) ^ (p / 2 - 1)) := by
  obtain ⟨C, hC, hbound⟩ := all_index_log_product hp hb hσ
  refine ⟨C, hC, fun j L hL Λ => ?_⟩
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hbase : ∀ n : ℤ, 0 < evenSeries σ (physicalFrequency L n) :=
    fun n => IsConvexReference.evenSeries_pos hp0 ⟨B, η, hσ⟩ _
  have hdec : ∀ n : ℤ,
      0 < evenSeries (decrementSeq p b σ j (η / 4)) (physicalFrequency L n) :=
    fun n => IsConvexReference.evenSeries_pos hp0
      ⟨_, _, uniform_reference_decrement hp hb hσ j⟩ _
  rw [finite_free_partition_ratio Λ _ _ (fun n _ => hbase n) (fun n _ => hdec n)]
  obtain ⟨hnn, hs, -, hsum⟩ := hbound j L hL
  calc
    (∏ n ∈ Λ, evenSeries σ (physicalFrequency L n) /
        evenSeries (decrementSeq p b σ j (η / 4)) (physicalFrequency L n)) =
        Real.exp (∑ n ∈ Λ, Real.log (evenSeries σ (physicalFrequency L n) /
        evenSeries (decrementSeq p b σ j (η / 4)) (physicalFrequency L n))) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun n _ => (Real.exp_log (div_pos (hbase n) (hdec n))).symm
    _ ≤ Real.exp (C * L * ((j : ℝ) + 1) ^ (p / 2 - 1)) :=
      Real.exp_le_exp.mpr ((hs.sum_le_tsum Λ (fun n _ => hnn n)).trans hsum)

/-- Exact finite-gap moment expressed in FP-04's relative normalizers and the
proper-complex free-product ratio. This is an identity, with no unproved
uniform bound or limiting statement in its premises. -/
theorem finiteGap_relative_reserve (p b : ℝ) (σ : ℕ → ℝ) (ε : ℝ)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (j : ℕ)
    (hE : FiniteGap.FiniteGapEnergySummable σ L hL Λ)
    (hEd : FiniteGap.FiniteGapEnergySummable (decrementSeq p b σ j ε) L hL Λ)
    (hpos : 0 < FiniteGap.finiteGapPartition σ L hL Λ hE)
    (hfin : FiniteGap.finiteGapPartition σ L hL Λ hE < ⊤)
    (hdpos : 0 < FiniteGap.finiteGapPartition (decrementSeq p b σ j ε) L hL Λ hEd)
    (hdfin : FiniteGap.finiteGapPartition (decrementSeq p b σ j ε) L hL Λ hEd < ⊤)
    (ha : ∀ n ∈ Λ, 0 < evenSeries σ (physicalFrequency L n))
    (hc : ∀ n ∈ Λ, 0 < evenSeries (decrementSeq p b σ j ε) (physicalFrequency L n)) :
    Integrable (fun u : SmoothPeriodic L => Real.exp
      (ε * factorialWeight p b j * periodCharge j L u.val.toFun))
      (FiniteGap.finiteGapLaw σ L hL Λ hE hpos hfin) ∧
    (∫ u : SmoothPeriodic L, Real.exp
      (ε * factorialWeight p b j * periodCharge j L u.val.toFun)
      ∂FiniteGap.finiteGapLaw σ L hL Λ hE hpos hfin) =
      finiteGapRelNorm (decrementSeq p b σ j ε) L hL Λ hEd /
        finiteGapRelNorm σ L hL Λ hE *
      ∏ n ∈ Λ, evenSeries σ (physicalFrequency L n) /
        evenSeries (decrementSeq p b σ j ε) (physicalFrequency L n) := by
  have hi := finiteGap_reserve_integrable p b σ ε L hL Λ j
    hE hEd hpos hfin hdpos hdfin
  refine ⟨hi.2.1, hi.2.2.2.2.trans ?_⟩
  have hA : (∏ n ∈ Λ, Real.pi / evenSeries σ (physicalFrequency L n)) ≠ 0 :=
    (Finset.prod_pos (fun n hn => div_pos Real.pi_pos (ha n hn))).ne'
  have hC : (∏ n ∈ Λ, Real.pi /
      evenSeries (decrementSeq p b σ j ε) (physicalFrequency L n)) ≠ 0 :=
    (Finset.prod_pos (fun n hn => div_pos Real.pi_pos (hc n hn))).ne'
  have hZ : (FiniteGap.finiteGapPartition σ L hL Λ hE).toReal ≠ 0 :=
    (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  rw [← finite_free_partition_ratio Λ _ _ ha hc]
  unfold finiteGapRelNorm
  change _ = ((_ / (∏ n ∈ Λ, Real.pi /
    evenSeries (decrementSeq p b σ j ε) (physicalFrequency L n))) /
    (_ / (∏ n ∈ Λ, Real.pi / evenSeries σ (physicalFrequency L n)))) * _
  field_simp [hA, hC, hZ]

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
