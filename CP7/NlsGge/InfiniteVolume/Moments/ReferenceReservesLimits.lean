import NlsGge.InfiniteVolume.Moments.ReferenceReservesUniform
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Change of Gaussian reference along finite exhaustions

The finite products in proof:MO-13 converge to the actual proper-complex
product, along every increasing exhaustive family. The last two lemmas are
analytic limit identities about given scalar sequences and the actual finite-gap
laws. They do not construct a canonical limit or assume an uncertified FP theorem.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Every monotone exhaustion, including ones initially omitting zero, has the
same free Gaussian product limit. Each complex coordinate contributes a full ratio. -/
theorem free_ratio_tendsto {ι : Type*} (a c : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) (R : ℝ)
    (hprod : HasProd (fun i => a i / c i) R)
    (Λs : ℕ → Finset ι) (hΛ : Monotone Λs) (hexh : ∀ i, ∃ n, i ∈ Λs n) :
    Tendsto (fun n => (∏ i ∈ Λs n, Real.pi / c i) /
      (∏ i ∈ Λs n, Real.pi / a i)) atTop (𝓝 R) := by
  have ht : Tendsto (fun n => ∏ i ∈ Λs n, a i / c i) atTop (𝓝 R) :=
    hprod.comp (hΛ.tendsto_atTop_finset hexh)
  simpa only [finite_free_partition_ratio _ _ _ (fun i _ => ha i)
    (fun i _ => hc i)] using ht

/-- The all-index logarithmic bound and the exact Gaussian change of reference
hold simultaneously along EVERY increasing finite integer-mode exhaustion. -/
theorem all_index_free_ratio_tendsto {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (L : ℝ), 1 ≤ L →
      let q := fun n : ℤ => evenSeries σ (physicalFrequency L n) /
        evenSeries (decrementSeq p b σ j (η / 4)) (physicalFrequency L n)
      (∀ n, 0 ≤ Real.log (q n)) ∧ Summable (fun n => Real.log (q n)) ∧
      (∑' n, Real.log (q n)) ≤ C * L * ((j : ℝ) + 1) ^ (p / 2 - 1) ∧
      ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
        Tendsto (fun k =>
          (∏ n ∈ Λs k, Real.pi /
            evenSeries (decrementSeq p b σ j (η / 4)) (physicalFrequency L n)) /
          (∏ n ∈ Λs k, Real.pi / evenSeries σ (physicalFrequency L n)))
          atTop (𝓝 (Real.exp (∑' n, Real.log (q n)))) := by
  obtain ⟨C, hC, hbound⟩ := all_index_log_product hp hb hσ
  refine ⟨C, hC, fun j L hL => ?_⟩
  obtain ⟨hnn, hs, hprod, hsum⟩ := hbound j L hL
  refine ⟨hnn, hs, hsum, fun Λs hΛ hexh => ?_⟩
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  exact free_ratio_tendsto _ _
    (fun n => IsConvexReference.evenSeries_pos hp0 ⟨B, η, hσ⟩ _)
    (fun n => IsConvexReference.evenSeries_pos hp0
      ⟨_, _, uniform_reference_decrement hp hb hσ j⟩ _) _ hprod Λs hΛ hexh

/-- An exact finite normalization identity passes to limits of the three
scalar sequences. This lemma is independent of any field law or FP input. -/
theorem normalizer_tilt_identity_of_limits
    (Z₀ ZP M : ℕ → ℝ) (z₀ zP m : ℝ)
    (h₀ : Tendsto Z₀ atTop (𝓝 z₀)) (hP : Tendsto ZP atTop (𝓝 zP))
    (hM : Tendsto M atTop (𝓝 m)) (hid : ∀ n, ZP n = Z₀ n * M n) :
    zP = z₀ * m := by
  exact tendsto_nhds_unique hP ((h₀.mul hM).congr (fun n => (hid n).symm))

/-- Passing the finite-gap reserve ratio to already given normalizer and
moment limits. All actual energy/partition guards occur explicitly; the
convergence premises are analytic data, not claims that FP-04/06 are proved. -/
theorem finiteGap_reserve_identity_of_limits
    (p b : ℝ) (σ : ℕ → ℝ) (ε : ℝ) (L : ℝ) (hL : 0 < L) (j : ℕ)
    (Λs : ℕ → Finset ℤ) (hΛ : Monotone Λs) (hexh : ∀ n : ℤ, ∃ k, n ∈ Λs k)
    (hE : ∀ k, FiniteGap.FiniteGapEnergySummable σ L hL (Λs k))
    (hEd : ∀ k, FiniteGap.FiniteGapEnergySummable
      (decrementSeq p b σ j ε) L hL (Λs k))
    (hpos : ∀ k, 0 < FiniteGap.finiteGapPartition σ L hL (Λs k) (hE k))
    (hfin : ∀ k, FiniteGap.finiteGapPartition σ L hL (Λs k) (hE k) < ⊤)
    (hdpos : ∀ k, 0 < FiniteGap.finiteGapPartition
      (decrementSeq p b σ j ε) L hL (Λs k) (hEd k))
    (hdfin : ∀ k, FiniteGap.finiteGapPartition
      (decrementSeq p b σ j ε) L hL (Λs k) (hEd k) < ⊤)
    (ha : ∀ n : ℤ, 0 < evenSeries σ (physicalFrequency L n))
    (hc : ∀ n : ℤ, 0 < evenSeries (decrementSeq p b σ j ε) (physicalFrequency L n))
    (R Z Zd M : ℝ) (hZ : Z ≠ 0)
    (hprod : HasProd (fun n : ℤ => evenSeries σ (physicalFrequency L n) /
      evenSeries (decrementSeq p b σ j ε) (physicalFrequency L n)) R)
    (hbase : Tendsto (fun k => finiteGapRelNorm σ L hL (Λs k) (hE k)) atTop (𝓝 Z))
    (hdec : Tendsto (fun k => finiteGapRelNorm
      (decrementSeq p b σ j ε) L hL (Λs k) (hEd k)) atTop (𝓝 Zd))
    (hmoment : Tendsto (fun k => ∫ u : SmoothPeriodic L,
      Real.exp (ε * factorialWeight p b j * periodCharge j L u.val.toFun)
      ∂FiniteGap.finiteGapLaw σ L hL (Λs k) (hE k) (hpos k) (hfin k))
      atTop (𝓝 M)) :
    M = (Zd / Z) * R := by
  have hp : Tendsto (fun k => ∏ n ∈ Λs k, evenSeries σ (physicalFrequency L n) /
      evenSeries (decrementSeq p b σ j ε) (physicalFrequency L n)) atTop (𝓝 R) :=
    hprod.comp (hΛ.tendsto_atTop_finset hexh)
  have ht := (hdec.div hbase hZ).mul hp
  apply tendsto_nhds_unique hmoment
  exact ht.congr (fun k =>
    (finiteGap_relative_reserve p b σ ε L hL (Λs k) j (hE k) (hEd k)
      (hpos k) (hfin k) (hdpos k) (hdfin k)
      (fun n _ => ha n) (fun n _ => hc n)).2.symm)

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
