import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishEmbed

/-!
# ST-06 (static block), O1: Fourier uniqueness on a period cell, and injectivity of `localEmbedding`

A continuous field whose topological support lies in an open period cell `(a, a+T)` and all of whose
cell Fourier coefficients on the circle of length `T` vanish is identically zero.  Proof: the field
descends to a continuous function on `AddCircle T` (`AddCircle.liftIco`; it vanishes at both ends of the
cell), whose Fourier coefficients vanish; the Fourier basis of `L²(AddCircle T)` gives zero in `L²`
and continuity gives zero.
-/

set_option autoImplicit false
open scoped ENNReal ContDiff Topology
open MeasureTheory AddCircle

namespace NlsGge.InfiniteVolume

open NlsGge.InfiniteVolume.Analysis

/-- A continuous function on the circle all of whose Fourier coefficients vanish is zero. -/
theorem circle_continuous_eq_zero_of_fourierCoeff {T : ℝ} [hT : Fact (0 < T)]
    (g : C(AddCircle T, ℂ)) (h : ∀ n : ℤ, fourierCoeff g n = 0) : g = 0 := by
  have hrepr : (fourierBasis (hT := hT)).repr
      (ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle T hT) ℂ g) = 0 := by
    ext n
    rw [fourierBasis_repr, fourierCoeff_toLp]
    simpa using h n
  have h0 : ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle T hT) ℂ g = 0 := by
    simpa using hrepr
  have h1 : ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle T hT) ℂ g =
      ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle T hT) ℂ 0 := by
    rw [h0]; simp
  exact ContinuousMap.toLp_injective _ h1

/-- Fourier uniqueness for a continuous field supported strictly inside one period cell. -/
theorem cell_fourier_unique {T : ℝ} (hT : 0 < T) {a : ℝ} (f : ℝ → ℂ) (hf : Continuous f)
    (hsupp : tsupport f ⊆ Set.Ioo a (a + T)) (h0 : ∀ n : ℤ, cellFourierCoeff T f n = 0) :
    f = 0 := by
  have : Fact (0 < T) := ⟨hT⟩
  have hz : ∀ x, x ∉ Set.Ioo a (a + T) → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))
  have hfa : f a = f (a + T) := by
    rw [hz a (by simp), hz (a + T) (by simp)]
  let g : C(AddCircle T, ℂ) :=
    ⟨AddCircle.liftIco T a f, AddCircle.liftIco_continuous hfa hf.continuousOn⟩
  have hg : ∀ x : ℝ, x ∈ Set.Ico a (a + T) → g (x : AddCircle T) = f x := fun x hx =>
    AddCircle.liftIco_coe_apply hx
  have hcoef : ∀ n : ℤ, fourierCoeff g n = 0 := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral g n a]
    have hint : ∫ x in a..a + T, @fourier T (-n) (x : AddCircle T) • g (x : AddCircle T) =
        ∫ x : ℝ, f x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ))) := by
      have e1 : ∫ x in a..a + T, @fourier T (-n) (x : AddCircle T) • g (x : AddCircle T) =
          ∫ x in a..a + T, f x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ))) := by
        refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx => ?_

        rw [hg x (Set.Ioo_subset_Ico_self hx), smul_eq_mul, mul_comm, fourier_coe_apply]
        congr 2
        unfold freq; push_cast; field_simp
      rw [e1, intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have : x ∉ Set.Ioo a (a + T) := fun h => hx (Set.Ioo_subset_Ioc_self h)
      rw [hz x this, zero_mul]
    rw [hint]
    have hsq : ((Real.sqrt T : ℝ) : ℂ)⁻¹ ≠ 0 := by
      have : (Real.sqrt T) ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
      simpa using this
    have h1 := h0 n
    unfold cellFourierCoeff at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left hsq
    rw [h2]; simp
  have hg0 := circle_continuous_eq_zero_of_fourierCoeff g hcoef
  funext x
  by_cases hx : x ∈ Set.Ioo a (a + T)
  · have := hg x (Set.Ioo_subset_Ico_self hx)
    rw [hg0] at this
    simpa using this.symm
  · exact hz x hx

/-- The product embedding of the local space is injective. -/
theorem localEmbedding_injective {σ : ℝ} (sys : GevreyCutoffSystem σ) (w : PositiveWeight) :
    Function.Injective (localEmbedding sys w) := by
  intro u v huv
  apply Subtype.ext
  apply SmoothField.ext
  funext x
  obtain ⟨m, hm⟩ := exists_nat_ge |x|
  have hcoef : ∀ n : ℤ, cellFourierCoeff (sys.T m)
      (cutoffLocalization sys m (fun x => u.1.toFun x - v.1.toFun x)) n = 0 := by
    intro n
    rw [cellFourierCoeff_sub]
    have := congrFun huv m
    have h2 : localCoords sys w u m = localCoords sys w v m := this
    have h3 := congrArg (fun c : WeightedCircle w (sys.T m) => (c : ℤ → ℂ) n) h2
    simp only [localCoords_apply] at h3
    rw [h3, sub_self]
  obtain ⟨c, hc⟩ := sys.cell m
  have hcont : Continuous (cutoffLocalization sys m (fun x => u.1.toFun x - v.1.toFun x)) :=
    (Complex.continuous_ofReal.comp (sys.smooth m).continuous).mul
      ((SmoothField.contDiff_toFun u.1).continuous.sub (SmoothField.contDiff_toFun v.1).continuous)
  have hsupp : tsupport (cutoffLocalization sys m (fun x => u.1.toFun x - v.1.toFun x)) ⊆
      Set.Ioo c (c + sys.T m) := by
    refine subset_trans ?_ hc
    refine (tsupport_mul_subset_left).trans ?_
    exact tsupport_comp_subset (g := fun r : ℝ => (r : ℂ)) (by simp) (sys.ζ m)
  have h0 := cell_fourier_unique (sys.T_pos m) _ hcont hsupp hcoef
  have h1 := congrFun h0 x
  simp only [cutoffLocalization, Pi.zero_apply, sys.eq_one m x hm, Complex.ofReal_one, one_mul] at h1
  exact sub_eq_zero.mp h1

end NlsGge.InfiniteVolume
