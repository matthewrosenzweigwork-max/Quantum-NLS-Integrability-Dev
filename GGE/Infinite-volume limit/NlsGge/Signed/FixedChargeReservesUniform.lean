import NlsGge.Signed.FixedChargeReservesFourier
import NlsGge.InfiniteVolume.Moments.ReferenceReservesUniform

/-!
# Uniform physical reference reserves from relative partition bounds

These supporting implications implement the finite-law estimate in proof:FP-11.
The actual uniform numerator bounds and denominator floors are explicit analytic
data. Their derivation from FP-04/06/13 remains open; no root is proved here.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FixedCharge
open CP7FP11Probe NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- The exact Fourier moment is the ratio of the two OWN-reference relative
normalizers times the proper-complex product S/Sdec, with no square roots. -/
theorem fourier_quarter_relative_reserve {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 0 < L) (N k : ℕ)
    (hE : FourierEnergySummable σ L hL N)
    (hEd : FourierEnergySummable (decrementSeq p b σ k (η / 4)) L hL N)
    (hpos : 0 < fourierPartition σ L hL N hE)
    (hfin : fourierPartition σ L hL N hE < ⊤)
    (_hdpos : 0 < fourierPartition (decrementSeq p b σ k (η / 4)) L hL N hEd)
    (_hdfin : fourierPartition (decrementSeq p b σ k (η / 4)) L hL N hEd < ⊤) :
    let G := ∏ n ∈ modes N, Real.pi / evenSeries σ (physicalFrequency L n)
    let Gd := ∏ n ∈ modes N, Real.pi /
      evenSeries (decrementSeq p b σ k (η / 4)) (physicalFrequency L n)
    let μ := fourierLaw σ L hL N hE hpos hfin
    let w := fun u : SmoothPeriodic L => Real.exp
      (η * factorialWeight p b k / 4 * periodCharge k L u.val.toFun)
    Integrable w μ ∧ (∫ u, w u ∂μ) =
      (((fourierPartition (decrementSeq p b σ k (η / 4)) L hL N hEd).toReal / Gd) /
        ((fourierPartition σ L hL N hE).toReal / G)) *
        ∏ n ∈ modes N, evenSeries σ (physicalFrequency L n) /
          evenSeries (decrementSeq p b σ k (η / 4)) (physicalFrequency L n) := by
  intro G Gd μ w
  obtain ⟨hE', hEd', hpos', hfin', hdpos', hdfin', h⟩ :=
    fourier_quarter_reserve hp hb hσ L hL N k
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have ha : ∀ n ∈ modes N, 0 < evenSeries σ (physicalFrequency L n) :=
    fun n _ => IsConvexReference.evenSeries_pos hp0 ⟨B, η, hσ⟩ _
  have hc : ∀ n ∈ modes N,
      0 < evenSeries (decrementSeq p b σ k (η / 4)) (physicalFrequency L n) :=
    fun n _ => IsConvexReference.evenSeries_pos hp0
      ⟨_, _, uniform_reference_decrement hp hb hσ k⟩ _
  have hG : G ≠ 0 := (Finset.prod_pos fun n hn => div_pos Real.pi_pos (ha n hn)).ne'
  have hGd : Gd ≠ 0 := (Finset.prod_pos fun n hn => div_pos Real.pi_pos (hc n hn)).ne'
  have hZ : (fourierPartition σ L hL N hE).toReal ≠ 0 :=
    (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  refine ⟨h.2.2.1, h.2.2.2.2.1.trans ?_⟩
  rw [← finite_free_partition_ratio (modes N) _ _ ha hc]
  change _ = ((_ / Gd) / (_ / G)) * (Gd / G)
  field_simp [hG, hGd, hZ]

/-- A uniform numerator bound and a positive denominator floor bound every
actual Fourier reserve, including cutoff zero. The period is any L>0. -/
theorem fourier_uniform_reserve_of_relative_bounds {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 0 < L) (k : ℕ)
    (hE : ∀ N, FourierEnergySummable σ L hL N)
    (hEd : ∀ N, FourierEnergySummable (decrementSeq p b σ k (η / 4)) L hL N)
    (hpos : ∀ N, 0 < fourierPartition σ L hL N (hE N))
    (hfin : ∀ N, fourierPartition σ L hL N (hE N) < ⊤)
    (hdpos : ∀ N, 0 < fourierPartition (decrementSeq p b σ k (η / 4)) L hL N (hEd N))
    (hdfin : ∀ N, fourierPartition (decrementSeq p b σ k (η / 4)) L hL N (hEd N) < ⊤)
    (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hden : ∀ N, c ≤ (fourierPartition σ L hL N (hE N)).toReal /
      ∏ n ∈ modes N, Real.pi / evenSeries σ (physicalFrequency L n))
    (hnum : ∀ N, (fourierPartition (decrementSeq p b σ k (η / 4)) L hL N (hEd N)).toReal /
      (∏ n ∈ modes N, Real.pi /
        evenSeries (decrementSeq p b σ k (η / 4)) (physicalFrequency L n)) ≤ C) :
    let ν := fun N => fourierLaw σ L hL N (hE N) (hpos N) (hfin N)
    let w := fun u : SmoothPeriodic L => Real.exp
      (η * factorialWeight p b k / 4 * periodCharge k L u.val.toFun)
    ∃ D : ℝ, 0 ≤ D ∧ (∀ N, Integrable w (ν N) ∧ (∫ u, w u ∂ν N) ≤ D) ∧
      (⨆ N, ∫⁻ u, ENNReal.ofReal (w u) ∂ν N) < ⊤ := by
  intro ν w
  let R := Real.exp (2 * (η * factorialWeight p b k / 4) *
    ∑' n : ℤ, physicalFrequency L n ^ (2 * k) / evenSeries σ (physicalFrequency L n))
  have hR : 0 ≤ R := (Real.exp_pos _).le
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hprod0 : ∀ N, 0 ≤ ∏ n ∈ modes N, evenSeries σ (physicalFrequency L n) /
      evenSeries (decrementSeq p b σ k (η / 4)) (physicalFrequency L n) := fun N =>
    Finset.prod_nonneg fun n _ => div_nonneg
      (IsConvexReference.evenSeries_pos hp0 ⟨B, η, hσ⟩ _).le
      (IsConvexReference.evenSeries_pos hp0 ⟨_, _, uniform_reference_decrement hp hb hσ k⟩ _).le
  have hbnd : ∀ N, Integrable w (ν N) ∧ (∫ u, w u ∂ν N) ≤ C / c * R := by
    intro N
    obtain ⟨hi, hid⟩ := fourier_quarter_relative_reserve hp hb hσ L hL N k
      (hE N) (hEd N) (hpos N) (hfin N) (hdpos N) (hdfin N)
    refine ⟨hi, ?_⟩
    rw [hid]
    exact mul_le_mul (div_le_div₀ hC (hnum N) hc (hden N))
      (reference_prod_ratio_bound hp hb hσ L hL k (modes N)) (hprod0 N) (div_nonneg hC hc.le)
  refine ⟨C / c * R, mul_nonneg (div_nonneg hC hc.le) hR, hbnd, ?_⟩
  have hsup : (⨆ N, ∫⁻ u, ENNReal.ofReal (w u) ∂ν N) ≤ ENNReal.ofReal (C / c * R) := by
    apply iSup_le
    intro N
    rw [← ofReal_integral_eq_lintegral_ofReal (hbnd N).1 (ae_of_all (ν N) fun u => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbnd N).2
  exact lt_of_le_of_lt hsup ENNReal.ofReal_lt_top

/-- The identical reserve estimate holds uniformly over ALL finite active
sets once the two actual relative-partition bounds have been supplied. -/
theorem finiteGap_uniform_reserve_of_relative_bounds {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 0 < L) (k : ℕ)
    (hE : ∀ Λ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
    (hEd : ∀ Λ, FiniteGap.FiniteGapEnergySummable (decrementSeq p b σ k (η / 4)) L hL Λ)
    (hpos : ∀ Λ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hE Λ))
    (hfin : ∀ Λ, FiniteGap.finiteGapPartition σ L hL Λ (hE Λ) < ⊤)
    (hdpos : ∀ Λ, 0 < FiniteGap.finiteGapPartition (decrementSeq p b σ k (η / 4)) L hL Λ (hEd Λ))
    (hdfin : ∀ Λ, FiniteGap.finiteGapPartition (decrementSeq p b σ k (η / 4)) L hL Λ (hEd Λ) < ⊤)
    (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hden : ∀ Λ, c ≤ finiteGapRelNorm σ L hL Λ (hE Λ))
    (hnum : ∀ Λ, finiteGapRelNorm (decrementSeq p b σ k (η / 4)) L hL Λ (hEd Λ) ≤ C) :
    let ν := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hE Λ) (hpos Λ) (hfin Λ)
    let w := fun u : SmoothPeriodic L => Real.exp
      (η * factorialWeight p b k / 4 * periodCharge k L u.val.toFun)
    ∃ D : ℝ, 0 ≤ D ∧ (∀ Λ, Integrable w (ν Λ) ∧ (∫ u, w u ∂ν Λ) ≤ D) ∧
      (⨆ Λ, ∫⁻ u, ENNReal.ofReal (w u) ∂ν Λ) < ⊤ := by
  intro ν w
  let R := Real.exp (2 * (η * factorialWeight p b k / 4) *
    ∑' n : ℤ, physicalFrequency L n ^ (2 * k) / evenSeries σ (physicalFrequency L n))
  have hR : 0 ≤ R := (Real.exp_pos _).le
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have ha : ∀ n : ℤ, 0 < evenSeries σ (physicalFrequency L n) :=
    fun n => IsConvexReference.evenSeries_pos hp0 ⟨B, η, hσ⟩ _
  have hdec : ∀ n : ℤ,
      0 < evenSeries (decrementSeq p b σ k (η / 4)) (physicalFrequency L n) :=
    fun n => IsConvexReference.evenSeries_pos hp0 ⟨_, _, uniform_reference_decrement hp hb hσ k⟩ _
  have hbnd : ∀ Λ, Integrable w (ν Λ) ∧ (∫ u, w u ∂ν Λ) ≤ C / c * R := by
    intro Λ
    obtain ⟨hi, hid⟩ := finiteGap_relative_reserve p b σ (η / 4) L hL Λ k
      (hE Λ) (hEd Λ) (hpos Λ) (hfin Λ) (hdpos Λ) (hdfin Λ)
      (fun n _ => ha n) (fun n _ => hdec n)
    have hd : η / 4 * factorialWeight p b k = η * factorialWeight p b k / 4 := by ring
    rw [hd] at hi hid
    refine ⟨hi, ?_⟩
    rw [hid]
    exact mul_le_mul (div_le_div₀ hC (hnum Λ) hc (hden Λ))
      (reference_prod_ratio_bound hp hb hσ L hL k Λ)
      (Finset.prod_nonneg fun n _ => div_nonneg (ha n).le (hdec n).le) (div_nonneg hC hc.le)
  refine ⟨C / c * R, mul_nonneg (div_nonneg hC hc.le) hR, hbnd, ?_⟩
  have hsup : (⨆ Λ, ∫⁻ u, ENNReal.ofReal (w u) ∂ν Λ) ≤ ENNReal.ofReal (C / c * R) := by
    apply iSup_le
    intro Λ
    rw [← ofReal_integral_eq_lintegral_ofReal (hbnd Λ).1 (ae_of_all (ν Λ) fun u => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbnd Λ).2
  exact lt_of_le_of_lt hsup ENNReal.ofReal_lt_top

end NlsGge.Signed.Periodic.FixedCharge
