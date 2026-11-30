import NlsGge.InfiniteVolume.Fields.Weighted
import Mathlib

/-!
# ST-07 bridge (b) (signed worker): Parseval pairing on a cell in the project's
orthonormal `cellFourierCoeff` convention.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle
open scoped Topology

noncomputable section

namespace NlsGge.Probability.Lift

theorem hasSum_inner_fourierCoeffOn {a b : ℝ} (hab : a < b) {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) (hg : MemLp g 2 (volume.restrict (Ioc a b))) :
    HasSum (fun i : ℤ => starRingEnd ℂ (fourierCoeffOn hab f i) * fourierCoeffOn hab g i)
      ((b - a)⁻¹ • ∫ x in a..b, starRingEnd ℂ (f x) * g x) := by
  have := Fact.mk (by linarith : 0 < b - a)
  rw [← add_sub_cancel a b] at hf hg
  have hf' := hf.memLp_liftIoc.haarAddCircle
  have hg' := hg.memLp_liftIoc.haarAddCircle
  have H := fourierBasis.hasSum_inner_mul_inner hf'.toLp hg'.toLp
  have e1 : ∀ (i : ℤ) (v : Lp ℂ 2 (@haarAddCircle (b - a) _)),
      inner ℂ (fourierBasis i) v = fourierCoeff v i := fun i v => by
    rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply]
  have hterm : ∀ i : ℤ, inner ℂ (hf'.toLp) (fourierBasis i) * inner ℂ (fourierBasis i) (hg'.toLp) =
      starRingEnd ℂ (fourierCoeffOn hab f i) * fourierCoeffOn hab g i := by
    intro i
    rw [← inner_conj_symm (hf'.toLp) (fourierBasis i), e1, e1,
      fourierCoeff_congr_ae hf'.coeFn_toLp, fourierCoeff_congr_ae hg'.coeFn_toLp]
    simp [fourierCoeff_liftIoc_eq]
  have hval : inner ℂ (hf'.toLp) (hg'.toLp) =
      (b - a)⁻¹ • ∫ x in a..b, starRingEnd ℂ (f x) * g x := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun t => inner ℂ ((hf'.toLp : Lp ℂ 2 _) t) ((hg'.toLp : Lp ℂ 2 _) t)) =ᵐ[haarAddCircle]
        fun t => liftIoc (b - a) a (fun x => starRingEnd ℂ (f x) * g x) t := by
      filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with t h1 h2
      rw [h1, h2]
      simp only [RCLike.inner_apply]
      change _ = starRingEnd ℂ (liftIoc (b - a) a f t) * liftIoc (b - a) a g t
      ring
    rw [integral_congr_ae hae, AddCircle.integral_haarAddCircle,
      AddCircle.integral_liftIoc_eq_intervalIntegral]
    simp [add_sub_cancel]
  rw [funext hterm, hval] at H
  exact H

theorem cellFourierCoeff_eq_fourierCoeffOn {T : ℝ} (hT : 0 < T) (a : ℝ) {f : ℝ → ℂ}
    (hf : ∀ x, x ∉ Ioc a (a + T) → f x = 0) (n : ℤ) :
    NlsGge.InfiniteVolume.cellFourierCoeff T f n =
      (Real.sqrt T : ℂ) * fourierCoeffOn (show a < a + T by linarith) f n := by
  have hab : a < a + T := by linarith
  have h1 : ∫ x : ℝ, f x * Complex.exp (-(Complex.I * (NlsGge.InfiniteVolume.freq T n : ℝ) * (x : ℝ))) =
      ∫ x in a..a + T, f x * Complex.exp (-(Complex.I * (NlsGge.InfiniteVolume.freq T n : ℝ) * (x : ℝ))) := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioc a (a + T)
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hf x hx]
  rw [fourierCoeffOn_eq_integral _ _ hab]
  unfold NlsGge.InfiniteVolume.cellFourierCoeff
  rw [h1]
  have hsq : (Real.sqrt T : ℂ) ^ 2 = (T : ℂ) := by exact_mod_cast Real.sq_sqrt hT.le
  have hs0 : (Real.sqrt T : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hT).ne'
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have h2 : ∫ x in a..a + T, fourier (-n) (x : AddCircle (a + T - a)) • f x =
      ∫ x in a..a + T, f x * Complex.exp (-(Complex.I * (NlsGge.InfiniteVolume.freq T n : ℝ) * (x : ℝ))) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 1
    rw [add_sub_cancel_left, fourier_coe_apply]
    congr 1
    simp only [NlsGge.InfiniteVolume.freq]
    push_cast
    field_simp
  rw [add_sub_cancel_left] at h2
  rw [show (a + T - a) = T by ring] at *
  rw [h2, one_div, Complex.real_smul]
  push_cast
  rw [← hsq]
  field_simp

/-- Parseval pairing in the project's orthonormal cell convention. -/
theorem hasSum_cellFourierCoeff_mul_conj {T : ℝ} (hT : 0 < T) (a : ℝ) {f g : ℝ → ℂ}
    (hfc : Continuous f) (hgc : Continuous g)
    (hf : ∀ x, x ∉ Ioc a (a + T) → f x = 0) (hg : ∀ x, x ∉ Ioc a (a + T) → g x = 0) :
    HasSum (fun n : ℤ => NlsGge.InfiniteVolume.cellFourierCoeff T f n *
        starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff T g n))
      (∫ x : ℝ, f x * starRingEnd ℂ (g x)) := by
  have hab : a < a + T := by linarith
  have hL2 : ∀ {u : ℝ → ℂ}, Continuous u → MemLp u 2 (volume.restrict (Ioc a (a + T))) := by
    intro u hu
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := a + T)).exists_bound_of_continuousOn hu.continuousOn
    refine MemLp.of_bound hu.aestronglyMeasurable C ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun x hx => hC x (Ioc_subset_Icc_self hx))
  have H := hasSum_inner_fourierCoeffOn hab (hL2 hgc) (hL2 hfc)
  have H2 := H.mul_left (T : ℂ)
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hsq : (Real.sqrt T : ℂ) ^ 2 = (T : ℂ) := by exact_mod_cast Real.sq_sqrt hT.le
  have hint : ∫ x : ℝ, f x * starRingEnd ℂ (g x) = ∫ x in a..a + T, starRingEnd ℂ (g x) * f x := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioc a (a + T)
    · simp [Set.indicator_of_mem hx, mul_comm]
    · simp [Set.indicator_of_notMem hx, hf x hx]
  rw [hint]
  convert H2 using 1
  · funext n
    rw [cellFourierCoeff_eq_fourierCoeffOn hT a hf, cellFourierCoeff_eq_fourierCoeffOn hT a hg,
      map_mul, Complex.conj_ofReal]
    rw [← hsq]
    ring
  · rw [show (a + T - a) = T by ring, Complex.real_smul]
    push_cast
    field_simp

end NlsGge.Probability.Lift
