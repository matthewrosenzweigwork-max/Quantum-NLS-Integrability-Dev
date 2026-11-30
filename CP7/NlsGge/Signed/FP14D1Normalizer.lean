import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import NlsGge.Signed.LocalGalerkinFiniteSection
import NlsGge.Signed.FourierLikelihoodInProbability
import NlsGge.Signed.FourierLikelihoodLimitLocalized
import NlsGge.Signed.GeneralWeightGalerkin
import NlsGge.Signed.FiniteGapLimitContinuity

/-! FP-14 finite-N, round 2, PACKAGED fixed-N localized identity (author: fp14N-r2, 2026-11-21). NEW file.

import each other): the concrete `T_N`, its derivative/determinant, closed localized set, fixed-`R` threshold and the
fixed-`N` change of variables.
Part B: bridges B1 (Gaussian plane marginal), B2 (period-`L` frame ↔ unit `(cp38 N).V`, ball containment),
B3 (energy factorization of `fourierLikelihood`), and the packaged identity `fp14_fixedN_identity`
in the exact `Γ`/`coeff`/`ℓ`/`ι2`/`χ` conventions of `FP06LocalizedNormalizer`.
NO limit (N → ∞ or R → ∞) is stated or proved here (owner hold). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.ThirdConsultation.PDE

namespace NlsGge.Signed.Periodic.FP14FiniteNR2


/-- byte-identical copy of `FP14FiniteN.compressionAt` (fp14N_plane_adapter.lean, f1fa1af5), which is in turn a copy of
-/
def compressionAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (P : E →L[ℝ] E) (x : E) :
    LinearMap.range P.toLinearMap →ₗ[ℝ] LinearMap.range P.toLinearMap :=
  P.toLinearMap.rangeRestrict.comp
    ((fderiv ℝ T (P x)).toLinearMap.comp (LinearMap.range P.toLinearMap).subtype)

/-- byte-identical copy of `FP14FiniteN.planeMap` (fp14N_plane_adapter.lean, f1fa1af5). -/
def planeMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E → E) (P : E →L[ℝ] E) :
    LinearMap.range P.toLinearMap → LinearMap.range P.toLinearMap :=
  fun v => ⟨P (T v), LinearMap.mem_range_self _ _⟩

/-! ### (1) differentiability of the concrete `T` and of `T_N` -/

/-- The concrete `T = Φ𝓕⁻¹` on `h⁰` is differentiable everywhere. This is the `hTd` hypothesis of the reviewed adapter
lemmas, for every localized set. -/
theorem concreteT_differentiableAt (x : H0_38) : DifferentiableAt ℝ (actualBirkhoffInput38.TC 0) x :=
  actualBirkhoffInput38.differentiableAt_TC0 x

/-- `HasFDerivWithinAt` of `T_N` on any set `U`: the `hd` hypothesis of the reviewed generic lemmas, with
`φ = T_N` and `φ' = DT_N`. -/
theorem TN_hasFDerivWithinAt (N : ℕ) (U : Set (cp38 N).V) :
    ∀ x ∈ U, HasFDerivWithinAt (actualBirkhoffInput38.TN N) (actualBirkhoffInput38.DTN N x) U x :=
  fun x _ => (actualBirkhoffInput38.hasFDerivAt_TN N x).hasFDerivWithinAt

/-! ### (2) identification with the reviewed adapter's objects -/

/-- `T_N` is the adapter's `planeMap T P_N` (definitional). -/
theorem TN_eq_planeMap (N : ℕ) :
    actualBirkhoffInput38.TN N = planeMap (actualBirkhoffInput38.TC 0) (cp38 N).P := rfl

/-- `P_N` is idempotent (the adapter's `hP`). -/
theorem cp38_P_idem (N : ℕ) (x : H0_38) : (cp38 N).P ((cp38 N).P x) = (cp38 N).P x :=
  (cp38 N).PP_apply x

/-- The determinant of `DT_N` (as a continuous linear map) is `detTN`. -/
theorem DTN_det (N : ℕ) (x : (cp38 N).V) :
    (actualBirkhoffInput38.DTN N x).det = actualBirkhoffInput38.detTN N x := by
  unfold BirkhoffInput38.detTN
  rw [actualBirkhoffInput38.fderiv_TN N x, ContinuousLinearMap.det]

/-- `detTN` is the determinant of the adapter's / `finiteDensity`'s compression `compressionAt T P_N x`. -/
theorem detTN_eq_det_compressionAt (N : ℕ) (x : (cp38 N).V) :
    actualBirkhoffInput38.detTN N x =
      LinearMap.det (compressionAt (actualBirkhoffInput38.TC 0) (cp38 N).P (x : H0_38)) := by
  have hfix : (cp38 N).P (x : H0_38) = x := ((cp38 N).mem_V_iff _).1 x.2
  unfold BirkhoffInput38.detTN
  rw [actualBirkhoffInput38.fderiv_TN N x]
  have hfix' : projC38 ((0 : ℕ) : ℝ) N (x : H0_38) = x := hfix
  congr 1
  ext w
  simp [BirkhoffInput38.DTN, compressionAt, BirkhoffInput38.Lop, cp38_P, hfix']
  rfl

/-! ### (3) the localized set `ballV38 N R` is closed, hence measurable -/

theorem coe_mem_seqSobolev2 (N : ℕ) (x : (cp38 N).V) :
    carrierCoe38 ((0 : ℕ) : ℝ) (x : H0_38) ∈ seqSobolev38 (((1 + 1 : ℕ)) : ℝ) := by
  have hfix : (cp38 N).P (x : H0_38) = x := ((cp38 N).mem_V_iff _).1 x.2
  have hz : ∀ n, n ∉ symmetricModes N → carrierCoe38 ((0 : ℕ) : ℝ) (x : H0_38) n = 0 := by
    intro n hn
    rw [← hfix, cp38_P, carrierCoe38_projC38, ite_eq_right_iff.2 (fun h => absurd h hn)]
  have hsum : Summable (fun n : ℤ => sobolevModeWeight (((1 + 1 : ℕ)) : ℝ) n *
      ‖carrierCoe38 ((0 : ℕ) : ℝ) (x : H0_38) n‖ ^ 2) :=
    summable_of_ne_finset_zero (s := symmetricModes N) (fun n hn => by simp [hz n hn])
  exact (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _
    (fun n => (sobolevModeWeight_pos _ n).le) _).2 hsum

/-- the `h²` lift of a plane point (as a function). -/
def liftFun (N : ℕ) (x : (cp38 N).V) : H2_38 :=
  carrierMk38 _ (carrierCoe38 ((0 : ℕ) : ℝ) (x : H0_38)) (coe_mem_seqSobolev2 N x)

theorem i20_liftFun (N : ℕ) (x : (cp38 N).V) : i20_38 (liftFun N x) = (x : H0_38) := by
  apply carrierExt38
  rw [i20_38, carrierCoe38_incl38, liftFun, carrierCoe38_mk]

theorem liftFun_eq {N : ℕ} (x : (cp38 N).V) (y : H2_38) (h : i20_38 y = (x : H0_38)) : liftFun N x = y :=
  i20_38_injective ((i20_liftFun N x).trans h.symm)

/-- the `h²` lift of plane points, as a real-linear map. -/
def liftV (N : ℕ) : (cp38 N).V →ₗ[ℝ] H2_38 where
  toFun := liftFun N
  map_add' x y := by
    apply i20_38_injective
    rw [map_add, i20_liftFun, i20_liftFun, i20_liftFun, Submodule.coe_add]
  map_smul' c x := by
    apply i20_38_injective
    rw [map_smul, i20_liftFun, i20_liftFun, RingHom.id_apply, Submodule.coe_smul]

theorem ballV38_eq (N : ℕ) (R : ℝ) : ballV38 N R = {x | ‖liftV N x‖ ≤ R} := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    show ‖liftFun N x‖ ≤ R
    rw [liftFun_eq x y hyx]
    exact hy
  · intro hx
    exact ⟨liftFun N x, hx, i20_liftFun N x⟩

theorem isClosed_ballV38 (N : ℕ) (R : ℝ) : IsClosed (ballV38 N R) := by
  rw [ballV38_eq]
  exact isClosed_le (continuous_norm.comp (LinearMap.continuous_of_finiteDimensional (liftV N)))
    continuous_const

theorem measurableSet_ballV38 (N : ℕ) (R : ℝ) [MeasurableSpace (cp38 N).V] [BorelSpace (cp38 N).V] :
    MeasurableSet (ballV38 N R) :=
  (isClosed_ballV38 N R).measurableSet

/-! ### (4) fixed `R`: injectivity and nonzero determinant for every fixed `N ≥ N₀` -/

/-- For each fixed `R` there is `N₀` such that for every fixed `N ≥ N₀`, `T_N` is injective on `ballV38 N R` and
`det DT_N ≠ 0` with `|det DT_N|⁻¹ ≤ 2` there. Directly from the compiled IN-LOCAL-GALERKIN clause (I) / W08.
This is an existence-of-threshold statement, not a limit identity. -/
theorem fixedR_threshold (R : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      Set.InjOn (actualBirkhoffInput38.TN N) (ballV38 N R) ∧
      ∀ x ∈ ballV38 N R, actualBirkhoffInput38.detTN N x ≠ 0 ∧ |actualBirkhoffInput38.detTN N x|⁻¹ ≤ 2 := by
  obtain ⟨⟨N₁, hN₁⟩, -, -⟩ := NlsGge.Signed.Periodic.local_galerkin_finite_section R
  obtain ⟨-, -, h3⟩ := actualBirkhoffInput38.W08_localInject_determinant actualOneSmoothingInput38 R
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 h3
  exact ⟨max N₁ N₂, fun N hN =>
    ⟨hN₁ N (le_trans (le_max_left _ _) hN), hN₂ N (le_trans (le_max_right _ _) hN)⟩⟩

/-! ### (5) the fixed-`N`, fixed-`R` localized change of variables for the concrete `T_N` -/

/-- Forward localized change of variables with the real Jacobian, density `exp(-Q)`, for the concrete `T_N` at fixed
`R` and every fixed `N ≥ N₀(R)`, on every measurable `U ⊆ ballV38 N R` (for instance `U = ballV38 N R` itself, by
`measurableSet_ballV38`) and every additive Haar measure `μ` on the plane. -/
theorem concrete_image_integral_expNeg (R : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [MeasurableSpace (cp38 N).V] [BorelSpace (cp38 N).V]
      (μ : Measure (cp38 N).V) [μ.IsAddHaarMeasure] (U : Set (cp38 N).V), MeasurableSet U →
      U ⊆ ballV38 N R → ∀ (Q g : (cp38 N).V → ℝ),
      ∫ z in actualBirkhoffInput38.TN N '' U, g z * Real.exp (-Q z) ∂μ =
        ∫ v in U, g (actualBirkhoffInput38.TN N v) *
          (|actualBirkhoffInput38.detTN N v| * Real.exp (-(Q (actualBirkhoffInput38.TN N v)) + Q v)) *
            Real.exp (-Q v) ∂μ := by
  obtain ⟨N₀, hN₀⟩ := fixedR_threshold R
  refine ⟨N₀, fun N hN _ _ μ _ U hU hUR Q g => ?_⟩
  have hinj : Set.InjOn (actualBirkhoffInput38.TN N) U := (hN₀ N hN).1.mono hUR
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hU (TN_hasFDerivWithinAt N U) hinj]
  refine setIntegral_congr_fun hU (fun v _ => ?_)
  rw [DTN_det, smul_eq_mul,
    show Real.exp (-(Q (actualBirkhoffInput38.TN N v)) + Q v) =
      Real.exp (-Q (actualBirkhoffInput38.TN N v)) / Real.exp (-Q v) by
      rw [← Real.exp_sub]; ring_nf]
  have := (Real.exp_pos (-Q v)).ne'
  field_simp

/-- Reciprocal-Jacobian form for the concrete `T_N` at fixed `R` and every fixed `N ≥ N₀(R)`: integration over the
localized source set equals integration over its image with `x_N = (T_N)⁻¹ z_N` (`Function.invFunOn`) and the factor
`1/|det DT_N(x_N)|`, which is at most `2` there. -/
theorem concrete_integral_eq_image_reciprocal_det (R : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [MeasurableSpace (cp38 N).V] [BorelSpace (cp38 N).V]
      (μ : Measure (cp38 N).V) [μ.IsAddHaarMeasure] (U : Set (cp38 N).V), MeasurableSet U →
      U ⊆ ballV38 N R → ∀ (f : (cp38 N).V → ℝ),
      (∫ v in U, f v ∂μ =
        ∫ z in actualBirkhoffInput38.TN N '' U,
          f (Function.invFunOn (actualBirkhoffInput38.TN N) U z) /
            |actualBirkhoffInput38.detTN N (Function.invFunOn (actualBirkhoffInput38.TN N) U z)| ∂μ) ∧
      (∀ z ∈ actualBirkhoffInput38.TN N '' U,
        Function.invFunOn (actualBirkhoffInput38.TN N) U z ∈ U ∧
        actualBirkhoffInput38.TN N (Function.invFunOn (actualBirkhoffInput38.TN N) U z) = z ∧
        |actualBirkhoffInput38.detTN N (Function.invFunOn (actualBirkhoffInput38.TN N) U z)|⁻¹ ≤ 2) := by
  obtain ⟨N₀, hN₀⟩ := fixedR_threshold R
  refine ⟨N₀, fun N hN _ _ μ _ U hU hUR f => ⟨?_, ?_⟩⟩
  · have hinj : Set.InjOn (actualBirkhoffInput38.TN N) U := (hN₀ N hN).1.mono hUR
    rw [integral_image_eq_integral_abs_det_fderiv_smul μ hU (TN_hasFDerivWithinAt N U) hinj]
    refine setIntegral_congr_fun hU (fun v hv => ?_)
    have hinv : Function.invFunOn (actualBirkhoffInput38.TN N) U (actualBirkhoffInput38.TN N v) = v :=
      hinj.leftInvOn_invFunOn hv
    have hne : |actualBirkhoffInput38.detTN N v| ≠ 0 := abs_ne_zero.mpr ((hN₀ N hN).2 v (hUR hv)).1
    rw [hinv, DTN_det, smul_eq_mul]
    field_simp
  · intro z hz
    have hmem : Function.invFunOn (actualBirkhoffInput38.TN N) U z ∈ U := Function.invFunOn_mem hz
    exact ⟨hmem, Function.invFunOn_eq hz, ((hN₀ N hN).2 _ (hUR hmem)).2⟩


/-! ## Part B: frame, bridges and the packaged fixed-`N` identity -/
section PartB
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability NlsGge.GKDefinitionDesign
open NlsGge.Signed.Periodic.SonnetA2 NlsGge.Signed.Periodic.FP06HC
open NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe

/-- the `h⁰` coordinates, as one real-linear map (same construction as `finiteDimensional_cp38_V`). -/
def coordLin : H0_38 →ₗ[ℝ] (ℤ → ℂ) where
  toFun x n := carrierCoe38 ((0 : ℕ) : ℝ) x n
  map_add' x y := rfl
  map_smul' c x := by
    funext n
    simp [Complex.real_smul]
    rfl

/-- unit-frame (h⁰) sequence of period-`L` coefficients `c`, cut to `|m| ≤ N`: `y_m = -√L c_{-m}`
(it is `fourierSeq38` of the unit class of the plane field, `SonnetA2.fourierSeq38_unitL2_plane`). -/
def unitSeq (L : ℝ) (N : ℕ) (c : ℤ → ℂ) : ℤ → ℂ :=
  fun m => if m ∈ symmetricModes N then -((Real.sqrt L : ℂ) * c (-m)) else 0

theorem unitSeq_mem (L : ℝ) (N : ℕ) (c : ℤ → ℂ) : unitSeq L N c ∈ seqSobolev38 ((0 : ℕ) : ℝ) := by
  have hsum : Summable (fun n : ℤ => sobolevModeWeight ((0 : ℕ) : ℝ) n * ‖unitSeq L N c n‖ ^ 2) :=
    summable_of_ne_finset_zero (s := symmetricModes N) (fun n hn => by simp [unitSeq, hn])
  exact (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _ (fun n => (sobolevModeWeight_pos _ n).le) _).2 hsum

/-- the unit-frame plane point of the period-`L` coefficients `c` (only `|n| ≤ N` enters). -/
def toVc (L : ℝ) (N : ℕ) (c : ℤ → ℂ) : (cp38 N).V :=
  ⟨carrierMk38 _ (unitSeq L N c) (unitSeq_mem L N c), by
    rw [(cp38 N).mem_V_iff]
    apply carrierExt38
    funext m
    rw [cp38_P, carrierCoe38_projC38, carrierCoe38_mk]
    split_ifs with h
    · rfl
    · simp [unitSeq, h]⟩

theorem coe_toVc (L : ℝ) (N : ℕ) (c : ℤ → ℂ) (m : ℤ) :
    carrierCoe38 ((0 : ℕ) : ℝ) ((toVc L N c : (cp38 N).V) : H0_38) m = unitSeq L N c m := rfl

/-- reflection/rescaling/cut on sequences: `c_n = -(√L)⁻¹ y_{-n}` on `|n| ≤ N`, else `0`. -/
def rsc (L : ℝ) (N : ℕ) : (ℤ → ℂ) →ₗ[ℝ] (ℤ → ℂ) where
  toFun y n := if n ∈ symmetricModes N then -((Real.sqrt L : ℂ)⁻¹ * y (-n)) else 0
  map_add' y z := by
    funext n
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c y := by
    funext n
    simp only [Pi.smul_apply, RingHom.id_apply, Complex.real_smul]
    split_ifs <;> ring

/-- period-`L` coefficients of a unit-frame plane point. -/
def fromV (L : ℝ) (N : ℕ) : (cp38 N).V →ₗ[ℝ] (ℤ → ℂ) :=
  (rsc L N).comp (coordLin.comp (cp38 N).V.subtype)

theorem fromV_apply (L : ℝ) (N : ℕ) (v : (cp38 N).V) (n : ℤ) :
    fromV L N v n = if n ∈ symmetricModes N then
      -((Real.sqrt L : ℂ)⁻¹ * carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) (-n)) else 0 := rfl

theorem fromV_supp (L : ℝ) (N : ℕ) (v : (cp38 N).V) : ∀ n, n ∉ symmetricModes N → fromV L N v n = 0 :=
  fun n hn => by rw [fromV_apply, if_neg hn]

variable {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

/-- a point of the period-`L` Gaussian space with the coefficients `fromV v`. -/
def gPtFun (L s : ℝ) (N : ℕ) (v : (cp38 N).V) : GaussianHilbert (evenSeries σ) L s :=
  Classical.choose (exists_finsupp (cmPhysicalAmbientWeight (evenSeries σ) L s) N (fromV L N v) (fromV_supp L N v))

theorem coeff_gPtFun (L s : ℝ) (N : ℕ) (v : (cp38 N).V) :
    cmPhysicalCoefficients (evenSeries σ) L s (gPtFun (σ := σ) L s N v) = fromV L N v :=
  Classical.choose_spec (exists_finsupp _ N _ (fromV_supp L N v))

/-- the plane embedding `(cp38 N).V → GaussianHilbert`, real-linear. -/
def gPt (L s : ℝ) (N : ℕ) : (cp38 N).V →ₗ[ℝ] GaussianHilbert (evenSeries σ) L s where
  toFun := gPtFun L s N
  map_add' v w := by
    apply cmPhysicalCoefficients_injective (evenSeries σ) L s
    funext n
    rw [coeff_gPtFun, map_add]
    show _ = cmPhysicalCoefficients (evenSeries σ) L s (gPtFun L s N v) n +
      cmPhysicalCoefficients (evenSeries σ) L s (gPtFun L s N w) n
    rw [coeff_gPtFun, coeff_gPtFun]
    rfl
  map_smul' c v := by
    apply cmPhysicalCoefficients_injective (evenSeries σ) L s
    rw [coeff_gPtFun, map_smul]
    show _ = (show WeightedHilbert (cmPhysicalAmbientWeight (evenSeries σ) L s) from
      (c • gPtFun (σ := σ) L s N v : WeightedRealHilbert _) : ℤ → ℂ)
    rw [coeffw_smul]
    funext n
    have h := congrFun (coeff_gPtFun (σ := σ) L s N v) n
    unfold cmPhysicalCoefficients at h
    rw [h, Pi.smul_apply, Complex.real_smul]

theorem coeff_gPt (L s : ℝ) (N : ℕ) (v : (cp38 N).V) :
    cmPhysicalCoefficients (evenSeries σ) L s (gPt (σ := σ) L s N v) = fromV L N v :=
  coeff_gPtFun L s N v

/-- the unit-frame plane quadratic form `Q(v) = Σ_{|n|≤N} S(2πn/L) ‖(√L)⁻¹ v_n‖²`
(on `v = toVc c` it is `Σ_{|n|≤N} S(2πn/L)|c_n|²`, by evenness of `S`). -/
def QV (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (v : (cp38 N).V) : ℝ :=
  ∑ n ∈ symmetricModes N, evenSeries σ (2 * Real.pi * n / L) *
    ‖(Real.sqrt L : ℂ)⁻¹ * carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) n‖ ^ 2

/-- the Birkhoff tail `A_S((I − P_N) Φ_L(u_N)) = Σ_{|n|>N} S(2πn/L) ‖(√L)⁻¹ T(v)_n‖²` (real `tsum`; its
summability is proved before use, from the plane energy identity). -/
def tailA (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (v : (cp38 N).V) : ℝ :=
  ∑' n : ℤ, if n ∈ symmetricModes N then 0 else evenSeries σ (2 * Real.pi * n / L) *
    ‖(Real.sqrt L : ℂ)⁻¹ * carrierCoe38 ((0 : ℕ) : ℝ) (actualBirkhoffInput38.TC 0 (v : H0_38)) n‖ ^ 2

/-- the unit-frame `h²` radius containing the period-`L` `H²` ball of radius `2R`. -/
def radiusR (L R : ℝ) : ℝ := 2 * R * Real.sqrt (L * (1 + (L / (2 * Real.pi)) ^ 2) ^ 2)

/-- the transformed integrand at a plane point `v` (source 02c:402-410):
`G χ(𝓕⁻¹ x_N) e^{-R_S} e^{-A_S((I−P_N)K(x_N))} / |det DT_N(x_N)|`, with `G ≡ 1`. -/
def branchWeight (L s : ℝ) (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2) (χ : PeriodicSobolev L 2 → ℝ)
    (N : ℕ) (v : (cp38 N).V) : ℝ :=
  χ (ι2 (gPt (σ := σ) L s N v)) * Real.exp (-remTilde L s ℓ (gPt (σ := σ) L s N v)) *
    Real.exp (-tailA σ L N v) / |actualBirkhoffInput38.detTN N v|

/-- the fixed-`N` integrand on the Gaussian side: at `z_N = toVc (coeff z)`, the transformed integrand at the
local branch `x_N = (T_N|_U)⁻¹ z_N`, `U = ballV38 N (radiusR L R)`, and `0` off the change-of-variable image. -/
def fixedNIntegrand (L s : ℝ) (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2) (χ : PeriodicSobolev L 2 → ℝ)
    (R : ℝ) (N : ℕ) (c : ℤ → ℂ) : ℝ :=
  Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
    (fun w => branchWeight L s ℓ ι2 χ N
      (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w))
    (toVc L N c)

end PartB

open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability in
open NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe in
/-- **Packaged fixed-`N` localized identity** (FP-14, `G ≡ 1`, fixed cutoff), in the exact conventions of
`FP06HC.FP06LocalizedNormalizer`: for each fixed `R` there is `N₀` such that for every fixed `N ≥ N₀` the `N`-th
integral equals the `Γ`-integral of the transformed integrand at the coupled plane point `z_N = P_N z`; the latter
is measurable and takes values in `[0, 2]`. No limit. -/
def FP14FixedNIdentity : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p),
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
      ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
    ∀ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
      (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2),
      IsProbabilityMeasure Γ → Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L →
      (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) →
      ∀ ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2,
        (∀ x n, (show WeightedHilbert (physicalSobolevWeight L 2) from ι2 x) n = coeff x n) →
        ∀ R : ℝ, 0 < R → ∀ χ : PeriodicSobolev L 2 → ℝ, Continuous χ → (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) →
          (∀ y, 2 * R < ‖y‖ → χ y = 0) →
          ∃ N₀ : ℕ, ∀ N ≥ N₀,
            (∫ x, χ (ι2 (weightedRealProjectionContinuous
                (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x)) *
                fourierLikelihood σ L N (coeff x) ∂Γ =
              ∫ z, fixedNIntegrand L s ℓ ι2 χ R N (coeff z) ∂Γ) ∧
            Measurable (fixedNIntegrand L s ℓ ι2 χ R N) ∧
            (∀ c, 0 ≤ fixedNIntegrand L s ℓ ι2 χ R N c ∧ fixedNIntegrand L s ℓ ι2 χ R N c ≤ 2)

section PartBProofs
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.GKDefinitionDesign
open NlsGge.Probability NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe NlsGge.Signed.Periodic.SonnetA2
open NlsGge.Signed.Periodic.FP06HC NlsGge.Signed.Periodic.FP04HC NlsGge.SpectralFoundations

theorem coeV_off {N : ℕ} (v : (cp38 N).V) {m : ℤ} (hm : m ∉ symmetricModes N) :
    carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) m = 0 := by
  have hfix : (cp38 N).P (v : H0_38) = v := ((cp38 N).mem_V_iff _).1 v.2
  rw [← hfix, cp38_P, carrierCoe38_projC38, ite_eq_right_iff.2 (fun h => absurd h hm)]

theorem sqrtL_ne {L : ℝ} (hL : 0 < L) : (Real.sqrt L : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 hL).ne'

theorem fromV_toVc {L : ℝ} (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) (n : ℤ) :
    fromV L N (toVc L N c) n = if n ∈ symmetricModes N then c n else 0 := by
  rw [fromV_apply, coe_toVc]
  by_cases hn : n ∈ symmetricModes N
  · have hn' : -n ∈ symmetricModes N := (mem_symmetricModes_neg N n).2 hn
    simp only [unitSeq, if_pos hn, if_pos hn', neg_neg]
    rw [mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ (sqrtL_ne hL), one_mul]
  · simp only [if_neg hn]

theorem toVc_fromV {L : ℝ} (hL : 0 < L) (N : ℕ) (v : (cp38 N).V) : toVc L N (fromV L N v) = v := by
  apply Subtype.ext
  apply carrierExt38
  funext m
  show unitSeq L N (fromV L N v) m = _
  unfold unitSeq
  by_cases hm : m ∈ symmetricModes N
  · have hm' : -m ∈ symmetricModes N := (mem_symmetricModes_neg N m).2 hm
    rw [if_pos hm, fromV_apply, if_pos hm', neg_neg, mul_neg, neg_neg, ← mul_assoc,
      mul_inv_cancel₀ (sqrtL_ne hL), one_mul]
  · rw [if_neg hm, coeV_off v hm]

theorem toVc_congr (L : ℝ) (N : ℕ) {c c' : ℤ → ℂ} (h : ∀ n ∈ symmetricModes N, c n = c' n) :
    toVc L N c = toVc L N c' := by
  apply Subtype.ext
  apply carrierExt38
  funext m
  show unitSeq L N c m = unitSeq L N c' m
  unfold unitSeq
  split_ifs with hm
  · rw [h _ ((mem_symmetricModes_neg N m).2 hm)]
  · rfl

variable {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

theorem PN_eq_gPt {L : ℝ} (hL : 0 < L) (s : ℝ) (N : ℕ) (x : GaussianHilbert (evenSeries σ) L s) :
    weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x =
      gPt (σ := σ) L s N (toVc L N (cmPhysicalCoefficients (evenSeries σ) L s x)) := by
  apply cmPhysicalCoefficients_injective (evenSeries σ) L s
  funext n
  rw [coeff_gPt, fromV_toVc hL]
  exact weightedRealProjection_apply _ _ x n

theorem fourierPartial_congr (L : ℝ) (N : ℕ) {c c' : ℤ → ℂ} (h : ∀ n ∈ symmetricModes N, c n = c' n) :
    fourierPartial L N c = fourierPartial L N c' := by
  funext t
  unfold fourierPartial
  congr 1
  exact Finset.sum_congr rfl fun n hn => by rw [h n hn]

theorem fourierLikelihood_congr (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) {c c' : ℤ → ℂ}
    (h : ∀ n ∈ symmetricModes N, c n = c' n) :
    fourierLikelihood σ L N c = fourierLikelihood σ L N c' := by
  unfold fourierLikelihood
  rw [fourierPartial_congr L N h]
  congr 2
  exact Finset.sum_congr rfl fun n hn => by rw [h n hn]

omit [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] in
/-- the fixed-`N` likelihood depends only on `toVc (coeff x)`. -/
theorem fourierLikelihood_toVc {L : ℝ} (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) :
    fourierLikelihood σ L N c = fourierLikelihood σ L N (fromV L N (toVc L N c)) :=
  fourierLikelihood_congr σ L N fun n hn => by rw [fromV_toVc hL, if_pos hn]

/-! ### B3: fixed-`N` energy factorization on the plane -/

theorem fourierSeq38_plane {L : ℝ} (hL : 0 < L) (N : ℕ) (v : (cp38 N).V) :
    fourierSeq38 (unitL2 L (smoothPartial L hL N (fromV L N v))) = carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) := by
  funext m
  rw [fourierSeq38_unitL2_plane]
  by_cases hm : m ∈ symmetricModes N
  · have hm' := (mem_symmetricModes_neg N m).2 hm
    rw [if_pos hm', fromV_apply, if_pos hm', neg_neg, mul_neg, neg_neg, ← mul_assoc,
      mul_inv_cancel₀ (sqrtL_ne hL), one_mul]
  · have hm' : -m ∉ symmetricModes N := fun h => hm ((mem_symmetricModes_neg N m).1 h)
    rw [if_neg hm', coeV_off v hm, mul_zero, neg_zero]

theorem unitL2_plane_eq_fieldOf {L : ℝ} (hL : 0 < L) (s : ℝ)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (N : ℕ) (v : (cp38 N).V) :
    unitL2 L (smoothPartial L hL N (fromV L N v)) = fieldOf L s ℓ (gPt (σ := σ) L s N v) := by
  apply fourierSeq38_injective
  funext m
  rw [fourierSeq38_plane hL N v, fourierSeq38_fieldOf L s ℓ hℓ, coeff_gPt, fromV_apply]
  by_cases hm : m ∈ symmetricModes N
  · have hm' := (mem_symmetricModes_neg N m).2 hm
    rw [if_pos hm', neg_neg, mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ (sqrtL_ne hL), one_mul]
  · have hm' : -m ∉ symmetricModes N := fun h => hm ((mem_symmetricModes_neg N m).1 h)
    rw [if_neg hm', coeV_off v hm, mul_zero, neg_zero]

theorem physicalAction_plane {L : ℝ} (hL : 0 < L) (N : ℕ) (v : (cp38 N).V) (n : ℤ) :
    physicalAction L (smoothPartial L hL N (fromV L N v)) n =
      ‖(Real.sqrt L : ℂ)⁻¹ * carrierCoe38 ((0 : ℕ) : ℝ) (actualBirkhoffInput38.TC 0 (v : H0_38)) n‖ ^ 2 := by
  unfold physicalAction physicalPhi
  have h1 : (physicalBirkhoff (unitL2 L (smoothPartial L hL N (fromV L N v))) : ℤ → ℂ) =
      actualT38 (fourierSeq38 (unitL2 L (smoothPartial L hL N (fromV L N v)))) := by
    rw [actualT38_fourierSeq38]; rfl
  rw [h1, fourierSeq38_plane hL N v]
  rfl

theorem evenSeries_neg_freq (σ : ℕ → ℝ) (L : ℝ) (n : ℤ) :
    evenSeries σ (2 * Real.pi * ((-n : ℤ) : ℝ) / L) = evenSeries σ (2 * Real.pi * (n : ℝ) / L) := by
  rw [show 2 * Real.pi * ((-n : ℤ) : ℝ) / L = -(2 * Real.pi * (n : ℝ) / L) by push_cast; ring]
  exact evenSeries_even σ _

theorem QV_fromV (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (v : (cp38 N).V) :
    ∑ n ∈ symmetricModes N, evenSeries σ (2 * Real.pi * n / L) * ‖fromV L N v n‖ ^ 2 = QV σ L N v := by
  unfold QV
  refine Finset.sum_equiv (Equiv.neg ℤ) (fun n => (mem_symmetricModes_neg N n).symm) (fun n hn => ?_)
  show evenSeries σ (2 * Real.pi * (n : ℝ) / L) * ‖fromV L N v n‖ ^ 2 =
    evenSeries σ (2 * Real.pi * ((-n : ℤ) : ℝ) / L) *
      ‖(Real.sqrt L : ℂ)⁻¹ * carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) (-n)‖ ^ 2
  rw [fromV_apply, if_pos hn, norm_neg, evenSeries_neg_freq]

/-- **B3** the fixed-`N` energy factorization at every plane point:
`f_{S;S,L,N}(c) = exp(-R̃ - A_S((I−P_N)Φ_L) - Q(T_N v) + Q(v))`, `c = fromV v`. -/
theorem fourierLikelihood_plane {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) {L : ℝ} (hL : 0 < L)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (N : ℕ) (v : (cp38 N).V) :
    fourierLikelihood σ L N (fromV L N v) =
      Real.exp (-remTilde L s ℓ (gPt (σ := σ) L s N v) - tailA σ L N v -
        QV σ L N (actualBirkhoffInput38.TN N v) + QV σ L N v) := by
  obtain ⟨-, hsum, -⟩ := plane_energy_identity hp hb hσ hs1 hs2 L hL N (fromV L N v)
  rw [fourierLikelihood_eq hp hb hσ hs1 hs2 L hL N]
  have hR : remainderLFP (evenSeries σ) L (unitL2 L (smoothPartial L hL N (fromV L N v))) =
      remTilde L s ℓ (gPt (σ := σ) L s N v) := by
    unfold remTilde
    rw [unitL2_plane_eq_fieldOf hL s ℓ hℓ N v]
  have hsum' : Summable (fun n : ℤ => evenSeries σ (2 * Real.pi * n / L) *
      ‖(Real.sqrt L : ℂ)⁻¹ * carrierCoe38 ((0 : ℕ) : ℝ) (actualBirkhoffInput38.TC 0 (v : H0_38)) n‖ ^ 2) :=
    hsum.congr fun n => by rw [physicalAction_plane hL N v n]
  have e1 : ∑' n : ℤ, evenSeries σ (2 * Real.pi * n / L) * physicalAction L (smoothPartial L hL N (fromV L N v)) n =
      ∑' n : ℤ, evenSeries σ (2 * Real.pi * n / L) *
        ‖(Real.sqrt L : ℂ)⁻¹ * carrierCoe38 ((0 : ℕ) : ℝ) (actualBirkhoffInput38.TC 0 (v : H0_38)) n‖ ^ 2 :=
    tsum_congr fun n => by rw [physicalAction_plane hL N v n]
  have e2 : ∑ n ∈ symmetricModes N, evenSeries σ (2 * Real.pi * n / L) *
        ‖(Real.sqrt L : ℂ)⁻¹ * carrierCoe38 ((0 : ℕ) : ℝ) (actualBirkhoffInput38.TC 0 (v : H0_38)) n‖ ^ 2 =
      QV σ L N (actualBirkhoffInput38.TN N v) := by
    unfold QV
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [actualBirkhoffInput38.TN_coe N v, carrierCoe38_projC38, if_pos hn]
  rw [hR, e1, tsum_split_sym _ hsum' N, e2, QV_fromV]
  unfold tailA
  congr 1
  ring

/-! ### B2: containment of the cutoff support in a fixed unit-frame `h²` ball -/

theorem weight_cmp {L : ℝ} (hL : 0 < L) (m : ℤ) :
    (1 + (m : ℝ) ^ 2) ^ 2 ≤ (1 + (L / (2 * Real.pi)) ^ 2) ^ 2 * physicalSobolevWeight L 2 m := by
  unfold physicalSobolevWeight physicalFrequency
  have hpi := Real.pi_pos
  set c := L / (2 * Real.pi) with hc
  set ξ := 2 * Real.pi * (m : ℝ) / L with hξ
  have hm : (m : ℝ) = c * ξ := by
    rw [hc, hξ]; field_simp
  have h1 : 1 + (m : ℝ) ^ 2 ≤ (1 + c ^ 2) * (1 + ξ ^ 2) := by
    rw [hm]; nlinarith [sq_nonneg c, sq_nonneg ξ]
  have h0 : 0 ≤ 1 + (m : ℝ) ^ 2 := by positivity
  calc (1 + (m : ℝ) ^ 2) ^ 2 ≤ ((1 + c ^ 2) * (1 + ξ ^ 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (1 + c ^ 2) ^ 2 * (1 + ξ ^ 2) ^ 2 := by ring

theorem physicalSobolevWeight_neg (L : ℝ) (n : ℤ) :
    physicalSobolevWeight L 2 (-n) = physicalSobolevWeight L 2 n := by
  unfold physicalSobolevWeight physicalFrequency
  push_cast
  ring

/-- **B2 (containment)**: if the cutoff is nonzero at `ι2 (gPt v)` then `v` lies in the fixed unit-frame `h²` ball
`ballV38 N (radiusR L R)` (radius independent of `N`). -/
theorem mem_ball_of_chi {L : ℝ} (hL : 0 < L) (s : ℝ)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
    (hι2 : ∀ x n, (show WeightedHilbert (physicalSobolevWeight L 2) from ι2 x) n =
      cmPhysicalCoefficients (evenSeries σ) L s x n)
    {R : ℝ} (hR : 0 < R) (χ : PeriodicSobolev L 2 → ℝ) (hχ0 : ∀ y, 2 * R < ‖y‖ → χ y = 0)
    (N : ℕ) (v : (cp38 N).V) (hv : χ (ι2 (gPt (σ := σ) L s N v)) ≠ 0) :
    v ∈ ballV38 N (radiusR L R) := by
  have hnorm : ‖ι2 (gPt (σ := σ) L s N v)‖ ≤ 2 * R := by
    by_contra h
    exact hv (hχ0 _ (lt_of_not_ge h))
  set y := ι2 (gPt (σ := σ) L s N v) with hy
  set K := (1 + (L / (2 * Real.pi)) ^ 2) ^ 2 with hK
  have hc : ∀ n, (show WeightedHilbert (physicalSobolevWeight L 2) from y : ℤ → ℂ) n = fromV L N v n :=
    fun n => by rw [hy, hι2, coeff_gPt]
  have hy2 : ‖y‖ ^ 2 = ∑ n ∈ symmetricModes N, physicalSobolevWeight L 2 n * ‖fromV L N v n‖ ^ 2 := by
    have h := weightedHilbert_hasSum (physicalSobolevWeight L 2)
      (show WeightedHilbert (physicalSobolevWeight L 2) from y)
    have h2 : HasSum (fun n : ℤ => physicalSobolevWeight L 2 n *
          ‖(show WeightedHilbert (physicalSobolevWeight L 2) from y : ℤ → ℂ) n‖ ^ 2)
        (∑ n ∈ symmetricModes N, physicalSobolevWeight L 2 n *
          ‖(show WeightedHilbert (physicalSobolevWeight L 2) from y : ℤ → ℂ) n‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero fun n hn => by rw [hc, fromV_supp L N v n hn]; simp
    have e : ‖(show WeightedHilbert (physicalSobolevWeight L 2) from y)‖ ^ 2 = _ := h.unique h2
    exact e.trans (Finset.sum_congr rfl fun n _ => by rw [hc])
  have hl2 : ‖liftV N v‖ ^ 2 = ∑ m ∈ symmetricModes N,
      (1 + (m : ℝ) ^ 2) ^ 2 * ‖carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) m‖ ^ 2 := by
    have h := carrier_hasSum_norm_sq38 (((1 + 1 : ℕ)) : ℝ) (liftV N v)
    have hcoe : ∀ m, carrierCoe38 (((1 + 1 : ℕ)) : ℝ) (liftV N v) m =
        carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) m := fun m => by
      show carrierCoe38 _ (liftFun N v) m = _
      rw [liftFun, carrierCoe38_mk]
    have hw : ∀ m : ℤ, sobolevModeWeight (((1 + 1 : ℕ)) : ℝ) m = (1 + (m : ℝ) ^ 2) ^ 2 := fun m => by
      simpa using sobolevModeWeight_natCast38 (1 + 1) m
    have h2 : HasSum (fun m : ℤ => sobolevModeWeight (((1 + 1 : ℕ)) : ℝ) m *
          ‖carrierCoe38 (((1 + 1 : ℕ)) : ℝ) (liftV N v) m‖ ^ 2)
        (∑ m ∈ symmetricModes N, sobolevModeWeight (((1 + 1 : ℕ)) : ℝ) m *
          ‖carrierCoe38 (((1 + 1 : ℕ)) : ℝ) (liftV N v) m‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero fun m hm => by rw [hcoe, coeV_off v hm]; simp
    rw [h.unique h2]
    exact Finset.sum_congr rfl fun m _ => by rw [hw, hcoe]
  have hre : ∑ n ∈ symmetricModes N, physicalSobolevWeight L 2 n * ‖fromV L N v n‖ ^ 2 =
      ∑ m ∈ symmetricModes N, physicalSobolevWeight L 2 m *
        (L⁻¹ * ‖carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) m‖ ^ 2) := by
    refine Finset.sum_equiv (Equiv.neg ℤ) (fun n => (mem_symmetricModes_neg N n).symm) (fun n hn => ?_)
    show physicalSobolevWeight L 2 n * ‖fromV L N v n‖ ^ 2 =
      physicalSobolevWeight L 2 (-n) * (L⁻¹ * ‖carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) (-n)‖ ^ 2)
    rw [fromV_apply, if_pos hn, norm_neg, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg L), mul_pow, inv_pow, Real.sq_sqrt hL.le,
      physicalSobolevWeight_neg]
  have hLi : L * L⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
  have hcmp : ‖liftV N v‖ ^ 2 ≤ L * K * ‖y‖ ^ 2 := by
    rw [hl2, hy2, hre, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hw := weight_cmp hL m
    have hx : 0 ≤ ‖carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) m‖ ^ 2 := sq_nonneg _
    calc (1 + (m : ℝ) ^ 2) ^ 2 * ‖carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) m‖ ^ 2
        ≤ (K * physicalSobolevWeight L 2 m) * ‖carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) m‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw hx
      _ = L * K * (physicalSobolevWeight L 2 m *
            (L⁻¹ * ‖carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) m‖ ^ 2)) := by
          linear_combination (-(K * physicalSobolevWeight L 2 m *
            ‖carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) m‖ ^ 2)) * hLi
  have hLK : 0 ≤ L * K := by positivity
  have h1 : ‖y‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have h2 := mul_le_mul_of_nonneg_left h1 hLK
  have hsq : ‖liftV N v‖ ^ 2 ≤ (2 * R * Real.sqrt (L * K)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hLK]
    linarith
  rw [ballV38_eq]
  show ‖liftV N v‖ ≤ radiusR L R
  unfold radiusR
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    two_ne_zero).1 hsq

/-- `R̃ ≥ 0` (FP-03 clause (1), nonnegativity on weighted fields; compiled `spectral_remainder_bound`). -/
theorem remTilde_nonneg {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    {L : ℝ} (hL : 0 < L) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (y : GaussianHilbert (evenSeries σ) L s) : 0 ≤ remTilde L s ℓ y := by
  have hFP := (CP7FP03Probe.spectral_remainder_bound hp hb hσ hs1 hs2).2 L hL
  have hsum : Summable (fun n : ℤ => (convexSobolevWeight (by linarith : (0 : ℝ) < p) hσ s).toFun (freq L n) *
      ‖CP7FP03Probe.physicalCoeffs L (fieldOf L s ℓ y) n‖ ^ 2) := by
    have h := (cm_hasSum (σ := σ) L s y).summable
    refine h.congr fun n => ?_
    rw [physicalCoeffs_fieldOf L hL s ℓ hℓ]
    rfl
  have h := (hFP.1 _ hsum).2.2.2.2.2.2
  unfold remTilde remainderLFP remainderTermFP
  exact h

theorem tailA_nonneg (σ : ℕ → ℝ) [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] (L : ℝ) (N : ℕ) (v : (cp38 N).V) :
    0 ≤ tailA σ L N v := by
  unfold tailA
  refine tsum_nonneg fun n => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg ((Fact.out : ∀ ξ : ℝ, 0 < evenSeries σ ξ) _).le (sq_nonneg _)

end PartBProofs

section PartBMeasure
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.GKDefinitionDesign
open NlsGge.Probability NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe NlsGge.Signed.Periodic.SonnetA2
open NlsGge.Signed.Periodic.FP06HC NlsGge.Signed.Periodic.FP04HC NlsGge.SpectralFoundations
open NlsGge.Signed.Periodic.FiniteGap

/-- the Borel σ-algebra of the plane (local instance; the plane is finite-dimensional). -/
def mV (N : ℕ) : MeasurableSpace (cp38 N).V := borel _
attribute [local instance] mV
theorem bV (N : ℕ) : BorelSpace (cp38 N).V := ⟨rfl⟩
attribute [local instance] bV

/-- the plane coordinates `v ↦ (fromV v)|_{|n| ≤ N}`. -/
def gV (L : ℝ) (N : ℕ) : (cp38 N).V →ₗ[ℝ] (↥(symmetricModes N) → ℂ) where
  toFun v i := fromV L N v i
  map_add' v w := by funext i; simp [map_add]
  map_smul' c v := by funext i; simp [map_smul]

theorem gV_toVc_ext {L : ℝ} (hL : 0 < L) (N : ℕ) (w : ↥(symmetricModes N) → ℂ) :
    gV L N (toVc L N (extZeroFun (symmetricModes N) w)) = w := by
  funext i
  show fromV L N (toVc L N (extZeroFun (symmetricModes N) w)) i = w i
  rw [fromV_toVc hL, if_pos i.2]
  unfold extZeroFun
  rw [dif_pos i.2]

theorem gV_bijective {L : ℝ} (hL : 0 < L) (N : ℕ) : Function.Bijective (gV L N) := by
  constructor
  · intro v w h
    have hf : fromV L N v = fromV L N w := by
      funext n
      by_cases hn : n ∈ symmetricModes N
      · exact congrFun h ⟨n, hn⟩
      · rw [fromV_supp L N v n hn, fromV_supp L N w n hn]
    rw [← toVc_fromV hL N v, ← toVc_fromV hL N w, hf]
  · intro w
    exact ⟨_, gV_toVc_ext hL N w⟩

/-- the coordinate linear equivalence `(↥modes → ℂ) ≃ (cp38 N).V`. -/
def eV {L : ℝ} (hL : 0 < L) (N : ℕ) : (↥(symmetricModes N) → ℂ) ≃ₗ[ℝ] (cp38 N).V :=
  (LinearEquiv.ofBijective (gV L N) (gV_bijective hL N)).symm

theorem eV_apply {L : ℝ} (hL : 0 < L) (N : ℕ) (w : ↥(symmetricModes N) → ℂ) :
    eV hL N w = toVc L N (extZeroFun (symmetricModes N) w) := by
  apply (LinearEquiv.ofBijective (gV L N) (gV_bijective hL N)).injective
  rw [eV, LinearEquiv.apply_symm_apply]
  exact (gV_toVc_ext hL N w).symm

theorem fromV_eV {L : ℝ} (hL : 0 < L) (N : ℕ) (w : ↥(symmetricModes N) → ℂ) (i : ↥(symmetricModes N)) :
    fromV L N (eV hL N w) i = w i :=
  congrFun ((LinearEquiv.ofBijective (gV L N) (gV_bijective hL N)).apply_symm_apply w) i

theorem toVc_eq_eV {L : ℝ} (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) :
    toVc L N c = eV hL N (fun i => c i) := by
  rw [eV_apply]
  refine toVc_congr L N fun n hn => ?_
  unfold extZeroFun
  rw [dif_pos hn]

/-- the source plane measure `∏_{|n|≤N} d²ĉ_n`, transported to `(cp38 N).V` by the coordinate equivalence. -/
def μV {L : ℝ} (hL : 0 < L) (N : ℕ) : Measure (cp38 N).V :=
  Measure.map (eV hL N).toContinuousLinearEquiv volume

instance μV_isAddHaar {L : ℝ} (hL : 0 < L) (N : ℕ) : (μV hL N).IsAddHaarMeasure :=
  (eV hL N).toContinuousLinearEquiv.isAddHaarMeasure_map volume

theorem continuous_eV {L : ℝ} (hL : 0 < L) (N : ℕ) : Continuous (eV hL N) :=
  (eV hL N).toContinuousLinearEquiv.continuous

theorem continuous_coordV (N : ℕ) (n : ℤ) :
    Continuous (fun v : (cp38 N).V => carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38) n) :=
  (continuous_apply n).comp (LinearMap.continuous_of_finiteDimensional (coordLin.comp (cp38 N).V.subtype))

theorem continuous_QV (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) : Continuous (QV σ L N) := by
  unfold QV
  exact continuous_finset_sum _ fun n _ =>
    continuous_const.mul ((continuous_const.mul (continuous_coordV N n)).norm.pow 2)

theorem continuous_TN (N : ℕ) : Continuous (actualBirkhoffInput38.TN N) :=
  continuous_iff_continuousAt.2 fun x => (actualBirkhoffInput38.hasFDerivAt_TN N x).continuousAt

theorem measurable_detTN (N : ℕ) : Measurable (actualBirkhoffInput38.detTN N) := by
  letI : MeasurableSpace ((cp38 N).V →L[ℝ] (cp38 N).V) := borel _
  haveI : BorelSpace ((cp38 N).V →L[ℝ] (cp38 N).V) := ⟨rfl⟩
  have h : actualBirkhoffInput38.detTN N = fun x => (fderiv ℝ (actualBirkhoffInput38.TN N) x).det := by
    funext x; rfl
  rw [h]
  exact ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _)

variable {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

/-- `Cₙ = ∏_{|n|≤N} S(2πn/L)/π`. -/
def Cn (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) : ℝ :=
  ∏ i : ↥(symmetricModes N), evenSeries σ (2 * Real.pi * ((i : ℤ) : ℝ) / L) / Real.pi

theorem QV_eV {L : ℝ} (hL : 0 < L) (N : ℕ) (w : ↥(symmetricModes N) → ℂ) :
    QV σ L N (eV hL N w) = ∑ i : ↥(symmetricModes N), evenSeries σ (2 * Real.pi * ((i : ℤ) : ℝ) / L) * ‖w i‖ ^ 2 := by
  rw [← QV_fromV σ L N (eV hL N w)]
  rw [← Finset.sum_coe_sort (symmetricModes N)]
  exact Finset.sum_congr rfl fun i _ => by rw [fromV_eV hL N w i]

/-- **B1 (Gaussian plane marginal at fixed `N`)**: for `Γ` with `Γ.map coeff = fourierCoordinateLaw`, every
measurable `F` on the plane satisfies `∫ F(P_N x) dΓ = ∫ F · Cₙ e^{-Q} dμ_V` (`μ_V` the source planar Lebesgue measure). -/
theorem gamma_plane {L : ℝ} (hL : 0 < L) (s : ℝ) (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (N : ℕ) (F : (cp38 N).V → ℝ) (hF : Measurable F) :
    ∫ x, F (toVc L N (cmPhysicalCoefficients (evenSeries σ) L s x)) ∂Γ =
      ∫ v, F v * (Cn σ L N * Real.exp (-QV σ L N v)) ∂(μV hL N) := by
  set a : ↥(symmetricModes N) → ℝ := fun i => evenSeries σ (2 * Real.pi * ((i : ℤ) : ℝ) / L) with ha
  have hapos : ∀ i, 0 < a i := fun i => (Fact.out : ∀ ξ : ℝ, 0 < evenSeries σ ξ) _
  have h1 : (fun x => F (toVc L N (cmPhysicalCoefficients (evenSeries σ) L s x))) =
      (fun w => F (eV hL N w)) ∘ activeCoords (σ := σ) L s (symmetricModes N) := by
    funext x
    simp only [Function.comp]
    rw [toVc_eq_eV hL]
    rfl
  have hFe : Measurable (fun w => F (eV hL N w)) := hF.comp (continuous_eV hL N).measurable
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x => congrFun h1 x)]
  show ∫ x, F (eV hL N (activeCoords (σ := σ) L s (symmetricModes N) x)) ∂Γ = _
  rw [← integral_map (measurable_activeCoords (σ := σ) L s (symmetricModes N)).aemeasurable
    hFe.aestronglyMeasurable, activeCoords_map L s _ Γ hΓm]
  rw [show NlsGge.Measure.finiteComplexGaussian
      (fun i : ↥(symmetricModes N) => evenSeries σ (2 * Real.pi * ((i : ℤ) : ℝ) / L)) =
      NlsGge.Measure.finiteComplexGaussian a from rfl, NlsGge.Measure.finiteComplexGaussian_density a hapos]
  have hdm : Measurable (fun z : ↥(symmetricModes N) → ℂ =>
      ENNReal.ofReal (∏ i, (a i / Real.pi) * Real.exp (-a i * ‖z i‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp (NlsGge.Measure.measurable_finiteGaussianPDF a)
  rw [integral_withDensity_eq_integral_toReal_smul hdm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hRm : Measurable (fun v : (cp38 N).V => F v * (Cn σ L N * Real.exp (-QV σ L N v))) :=
    hF.mul (measurable_const.mul (Real.measurable_exp.comp (continuous_QV σ L N).measurable.neg))
  rw [μV, integral_map (eV hL N).toContinuousLinearEquiv.continuous.aemeasurable hRm.aestronglyMeasurable]
  rw [show NlsGge.Measure.finiteComplexVolume ↥(symmetricModes N) =
    (volume : Measure (↥(symmetricModes N) → ℂ)) from rfl]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  have hpdf : 0 ≤ ∏ i, (a i / Real.pi) * Real.exp (-a i * ‖w i‖ ^ 2) :=
    Finset.prod_nonneg fun i _ => mul_nonneg (div_nonneg (hapos i).le Real.pi_pos.le) (Real.exp_pos _).le
  have e1 : ∏ i, (a i / Real.pi) * Real.exp (-a i * ‖w i‖ ^ 2) =
      Cn σ L N * Real.exp (-QV σ L N (eV hL N w)) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, QV_eV hL N w, ← Finset.sum_neg_distrib]
    unfold Cn
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal hpdf, e1]
  have hc : (eV hL N).toContinuousLinearEquiv w = eV hL N w := rfl
  rw [hc]
  ring

/-- the left integrand as a plane function. -/
def Gfun (L s : ℝ) (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
    (χ : PeriodicSobolev L 2 → ℝ) (N : ℕ) (v : (cp38 N).V) : ℝ :=
  χ (ι2 (gPt (σ := σ) L s N v)) * fourierLikelihood σ L N (fromV L N v)

theorem measurable_fourierLikelihood_fromV {L : ℝ} (hL : 0 < L) (N : ℕ) :
    Measurable (fun v : (cp38 N).V => fourierLikelihood σ L N (fromV L N v)) := by
  have h : (fun v : (cp38 N).V => fourierLikelihood σ L N (fromV L N v)) =
      (fun w : ↥(symmetricModes N) → ℂ => fourierLikelihood σ L N (extZeroFun (symmetricModes N) w)) ∘ gV L N := by
    funext v
    simp only [Function.comp]
    refine fourierLikelihood_congr σ L N fun n hn => ?_
    unfold extZeroFun
    rw [dif_pos hn]
    rfl
  rw [h]
  refine Measurable.comp ?_ (LinearMap.continuous_of_finiteDimensional (gV L N)).measurable
  unfold fourierLikelihood chargeEnergy
  refine Real.measurable_exp.comp ((measurable_energy_coords σ L hL N).neg.add ?_)
  refine Finset.measurable_sum _ fun n _ => ?_
  by_cases hn : n ∈ symmetricModes N
  · simp only [extZeroFun, dif_pos hn]
    fun_prop
  · simp only [extZeroFun, dif_neg hn]
    fun_prop

theorem norm_gPt_sq (L s : ℝ) (N : ℕ) (u : (cp38 N).V) :
    ‖gPt (σ := σ) L s N u‖ ^ 2 = ∑ n ∈ symmetricModes N,
      cmPhysicalAmbientWeight (evenSeries σ) L s n * ‖fromV L N u n‖ ^ 2 := by
  have h := cm_hasSum (σ := σ) L s (gPt (σ := σ) L s N u)
  rw [coeff_gPt] at h
  exact h.unique (hasSum_sum_of_ne_finset_zero fun n hn => by rw [fromV_supp L N u n hn]; simp)

theorem continuous_gPt {L : ℝ} (hL : 0 < L) (s : ℝ) (N : ℕ) : Continuous (gPt (σ := σ) L s N) := by
  set C := Real.sqrt (∑ n ∈ symmetricModes N, cmPhysicalAmbientWeight (evenSeries σ) L s n) with hC
  have hwpos : ∀ n, 0 < cmPhysicalAmbientWeight (evenSeries σ) L s n :=
    (cmPhysicalAmbientWeight_pos (evenSeries σ) L s).out
  have hg : Continuous ((gPt (σ := σ) L s N).comp (eV hL N).toLinearMap) := by
    refine AddMonoidHomClass.continuous_of_bound _ C fun w => ?_
    show ‖gPt (σ := σ) L s N (eV hL N w)‖ ≤ C * ‖w‖
    have hw : ∀ n ∈ symmetricModes N, ‖fromV L N (eV hL N w) n‖ ≤ ‖w‖ := fun n hn => by
      rw [show fromV L N (eV hL N w) n = w ⟨n, hn⟩ from fromV_eV hL N w ⟨n, hn⟩]
      exact norm_le_pi_norm w ⟨n, hn⟩
    have hsq : ‖gPt (σ := σ) L s N (eV hL N w)‖ ^ 2 ≤ (C * ‖w‖) ^ 2 := by
      rw [norm_gPt_sq, mul_pow, hC, Real.sq_sqrt (Finset.sum_nonneg fun n _ => (hwpos n).le), Finset.sum_mul]
      exact Finset.sum_le_sum fun n hn =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw n hn) 2) (hwpos n).le
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      two_ne_zero).1 hsq
  have hs : Continuous (eV hL N).symm :=
    LinearMap.continuous_of_finiteDimensional (eV hL N).symm.toLinearMap
  exact (hg.comp hs).congr fun v => by simp

theorem measurable_Gfun {L : ℝ} (hL : 0 < L) (s : ℝ)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
    (χ : PeriodicSobolev L 2 → ℝ) (hχ : Continuous χ) (N : ℕ) :
    Measurable (Gfun (σ := σ) L s ι2 χ N) := by
  have hc : Continuous (fun v : (cp38 N).V => χ (ι2 (gPt (σ := σ) L s N v))) :=
    hχ.comp (ι2.continuous.comp (continuous_gPt hL s N))
  exact hc.measurable.mul (measurable_fourierLikelihood_fromV hL N)

end PartBMeasure

section PartBMain
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.GKDefinitionDesign
open NlsGge.Probability NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe NlsGge.Signed.Periodic.SonnetA2
open NlsGge.Signed.Periodic.FP06HC NlsGge.Signed.Periodic.FP04HC NlsGge.SpectralFoundations
open NlsGge.Signed.Periodic.FiniteGap

attribute [local instance] mV bV

/-- indicator times a weight, integrated, is the set integral (`S` measurable). -/
theorem integral_indicator_mul {N : ℕ} (μ : Measure (cp38 N).V) (S : Set (cp38 N).V) (hS : MeasurableSet S)
    (k Q : (cp38 N).V → ℝ) :
    ∫ v, S.indicator k v * Q v ∂μ = ∫ v in S, k v * Q v ∂μ := by
  rw [← integral_indicator hS]
  congr 1
  funext v
  by_cases hv : v ∈ S
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, zero_mul]

/-- measurability of the transformed integrand on the image: `indicator (T_N '' U) (k ∘ (T_N|_U)⁻¹)`. -/
theorem measurable_indicator_branch {N : ℕ} {U : Set (cp38 N).V} (hU : MeasurableSet U)
    (hinj : Set.InjOn (actualBirkhoffInput38.TN N) U) (k : (cp38 N).V → ℝ) (hk : Measurable k) :
    Measurable (Set.indicator (actualBirkhoffInput38.TN N '' U)
      (fun w => k (Function.invFunOn (actualBirkhoffInput38.TN N) U w))) := by
  have he := measurableEmbedding_of_fderivWithin hU (TN_hasFDerivWithinAt N U) hinj
  have hinj' : Function.Injective (fun x : U => actualBirkhoffInput38.TN N x) :=
    fun a c h => Subtype.ext (hinj a.2 c.2 h)
  have hext : Set.indicator (actualBirkhoffInput38.TN N '' U)
      (fun w => k (Function.invFunOn (actualBirkhoffInput38.TN N) U w)) =
      Function.extend (fun x : U => actualBirkhoffInput38.TN N x) (fun x : U => k x) 0 := by
    funext z
    by_cases hz : z ∈ actualBirkhoffInput38.TN N '' U
    · obtain ⟨x, hx, rfl⟩ := hz
      rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hx)]
      beta_reduce
      rw [hinj.leftInvOn_invFunOn hx]
      exact (hinj'.extend_apply (fun x : U => k x) 0 ⟨x, hx⟩).symm
    · rw [Set.indicator_of_notMem hz, Function.extend_apply']
      · rfl
      · rintro ⟨x, hx⟩
        exact hz ⟨x, x.2, hx⟩
  rw [hext]
  exact he.measurable_extend (hk.comp measurable_subtype_coe) measurable_const

variable {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

/-- `branchWeight` in a manifestly measurable form (from B3). -/
theorem branchWeight_eq {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) {L : ℝ} (hL : 0 < L)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2) (χ : PeriodicSobolev L 2 → ℝ)
    (N : ℕ) (v : (cp38 N).V) :
    branchWeight (σ := σ) L s ℓ ι2 χ N v =
      Gfun (σ := σ) L s ι2 χ N v * Real.exp (-QV σ L N v + QV σ L N (actualBirkhoffInput38.TN N v)) /
        |actualBirkhoffInput38.detTN N v| := by
  unfold branchWeight Gfun
  rw [fourierLikelihood_plane hp hb hσ hs1 hs2 hL ℓ hℓ N v]
  have e : Real.exp (-remTilde L s ℓ (gPt (σ := σ) L s N v)) * Real.exp (-tailA σ L N v) =
      Real.exp (-remTilde L s ℓ (gPt (σ := σ) L s N v) - tailA σ L N v -
        QV σ L N (actualBirkhoffInput38.TN N v) + QV σ L N v) *
        Real.exp (-QV σ L N v + QV σ L N (actualBirkhoffInput38.TN N v)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc (χ _), e]
  ring

theorem measurable_branchWeight {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) {L : ℝ} (hL : 0 < L)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2) (χ : PeriodicSobolev L 2 → ℝ)
    (hχ : Continuous χ) (N : ℕ) :
    Measurable (branchWeight (σ := σ) L s ℓ ι2 χ N) := by
  have h : branchWeight (σ := σ) L s ℓ ι2 χ N = fun v =>
      Gfun (σ := σ) L s ι2 χ N v * Real.exp (-QV σ L N v + QV σ L N (actualBirkhoffInput38.TN N v)) /
        |actualBirkhoffInput38.detTN N v| :=
    funext (branchWeight_eq hp hb hσ hs1 hs2 hL ℓ hℓ ι2 χ N)
  rw [h]
  have hQ : Measurable (fun v : (cp38 N).V =>
      -QV σ L N v + QV σ L N (actualBirkhoffInput38.TN N v)) :=
    (continuous_QV σ L N).measurable.neg.add ((continuous_QV σ L N).comp (continuous_TN N)).measurable
  exact ((measurable_Gfun hL s ι2 χ hχ N).mul (Real.measurable_exp.comp hQ)).div
    (continuous_abs.measurable.comp (measurable_detTN N))

end PartBMain

open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability NlsGge.Signed.Periodic.SonnetA2 in
open NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe NlsGge.Signed.Periodic.FP06HC in
attribute [local instance] mV bV in
/-- **The packaged fixed-`N` localized identity, proved.** -/
theorem fp14_fixedN_identity : FP14FixedNIdentity := by
  intro p b hp hb σ hσ L hL s hs1 hs2
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) := ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
  intro coeff Γ ℓ _hΓp hΓm hℓ ι2 hι2 R hR χ hχc hχb hχ0
  obtain ⟨N₀, hN₀⟩ := concrete_integral_eq_image_reciprocal_det (radiusR L R)
  obtain ⟨N₁, hN₁⟩ := fixedR_threshold (radiusR L R)
  refine ⟨max N₀ N₁, fun N hN => ?_⟩
  have hN0 : N ≥ N₀ := le_trans (le_max_left _ _) hN
  have hN1 : N ≥ N₁ := le_trans (le_max_right _ _) hN
  have hinj := (hN₁ N hN1).1
  have hUm : MeasurableSet (ballV38 N (radiusR L R)) := measurableSet_ballV38 N _
  have hSm : MeasurableSet (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R)) :=
    measurable_image_of_fderivWithin hUm (TN_hasFDerivWithinAt N _) hinj
  have hbm := measurable_branchWeight hp hb hσ hs1 hs2 hL ℓ hℓ ι2 χ hχc N
  have hHm := measurable_indicator_branch hUm hinj _ hbm
  have hfixeq : ∀ c, fixedNIntegrand L s ℓ ι2 χ R N c =
      Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
        (fun w => branchWeight L s ℓ ι2 χ N
          (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w)) (toVc L N c) :=
    fun c => rfl
  refine ⟨?_, ?_, ?_⟩
  · -- the identity
    have hL1 : ∫ x, χ (ι2 (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x)) *
          fourierLikelihood σ L N (coeff x) ∂Γ =
        ∫ x, Gfun (σ := σ) L s ι2 χ N (toVc L N (cmPhysicalCoefficients (evenSeries σ) L s x)) ∂Γ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      show _ = Gfun (σ := σ) L s ι2 χ N (toVc L N (cmPhysicalCoefficients (evenSeries σ) L s x))
      unfold Gfun
      rw [← PN_eq_gPt hL s N x, ← fourierLikelihood_toVc hL N]
    rw [hL1, gamma_plane hL s Γ hΓm N _ (measurable_Gfun hL s ι2 χ hχc N)]
    rw [show (∫ z, fixedNIntegrand L s ℓ ι2 χ R N (coeff z) ∂Γ) =
      ∫ z, Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
        (fun w => branchWeight L s ℓ ι2 χ N
          (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w))
          (toVc L N (cmPhysicalCoefficients (evenSeries σ) L s z)) ∂Γ from rfl]
    rw [gamma_plane hL s Γ hΓm N _ hHm]
    have e1 : (fun v => Gfun (σ := σ) L s ι2 χ N v * (Cn σ L N * Real.exp (-QV σ L N v))) =
        fun v => Cn σ L N * (Gfun (σ := σ) L s ι2 χ N v * Real.exp (-QV σ L N v)) :=
      funext fun v => by ring
    have e2 : (fun v => Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
          (fun w => branchWeight L s ℓ ι2 χ N
            (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w)) v *
          (Cn σ L N * Real.exp (-QV σ L N v))) =
        fun v => Cn σ L N * (Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
          (fun w => branchWeight L s ℓ ι2 χ N
            (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w)) v *
          Real.exp (-QV σ L N v)) :=
      funext fun v => by ring
    rw [e1, e2, integral_const_mul, integral_const_mul]
    congr 1
    -- restrict to the localized set
    have hz : ∀ v, v ∉ ballV38 N (radiusR L R) →
        Gfun (σ := σ) L s ι2 χ N v * Real.exp (-QV σ L N v) = 0 := by
      intro v hv
      by_contra hne
      have hχne : χ (ι2 (gPt (σ := σ) L s N v)) ≠ 0 := fun h => hne (by unfold Gfun; rw [h]; ring)
      exact hv (mem_ball_of_chi hL s ι2 hι2 hR χ hχ0 N v hχne)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μV hL N) hz]
    -- the change of variables (reciprocal-Jacobian form)
    have hcov := (hN₀ N hN0 (μV hL N) (ballV38 N (radiusR L R)) hUm subset_rfl
      (fun v => Gfun (σ := σ) L s ι2 χ N v * Real.exp (-QV σ L N v))).1
    beta_reduce at hcov
    rw [hcov, integral_indicator_mul (μV hL N) _ hSm]
    refine setIntegral_congr_fun hSm (fun w hw => ?_)
    have hTx : actualBirkhoffInput38.TN N
        (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w) = w :=
      Function.invFunOn_eq hw
    show _ = branchWeight L s ℓ ι2 χ N
        (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w) * Real.exp (-QV σ L N w)
    rw [branchWeight_eq hp hb hσ hs1 hs2 hL ℓ hℓ ι2 χ N, hTx]
    set x := Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w
    have ee : Real.exp (-QV σ L N x) = Real.exp (-QV σ L N x + QV σ L N w) * Real.exp (-QV σ L N w) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [ee]
    ring
  · -- measurability
    have h : fixedNIntegrand L s ℓ ι2 χ R N = (Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
        (fun w => branchWeight L s ℓ ι2 χ N
          (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w))) ∘
        (fun c : ℤ → ℂ => eV hL N (fun i => c i)) := by
      funext c
      rw [hfixeq c, Function.comp_apply, toVc_eq_eV hL]
    rw [h]
    exact hHm.comp ((continuous_eV hL N).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply _))
  · -- bounds `0 ≤ · ≤ 2`
    intro c
    rw [hfixeq c]
    by_cases hw : toVc L N c ∈ actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R)
    · rw [Set.indicator_of_mem hw]
      beta_reduce
      set x := Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) (toVc L N c)
      have hxU : x ∈ ballV38 N (radiusR L R) := Function.invFunOn_mem hw
      have hdet := (hN₁ N hN1).2 x hxU
      have hχx := hχb (ι2 (gPt (σ := σ) L s N x))
      have hR0 := remTilde_nonneg hp hb hσ hL hs1 hs2 ℓ hℓ (gPt (σ := σ) L s N x)
      have hT0 := tailA_nonneg σ L N x
      have e1 : Real.exp (-remTilde L s ℓ (gPt (σ := σ) L s N x)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 hR0)
      have e2 : Real.exp (-tailA σ L N x) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hT0)
      have hX0 : 0 ≤ χ (ι2 (gPt (σ := σ) L s N x)) * Real.exp (-remTilde L s ℓ (gPt (σ := σ) L s N x)) *
          Real.exp (-tailA σ L N x) :=
        mul_nonneg (mul_nonneg hχx.1 (Real.exp_pos _).le) (Real.exp_pos _).le
      have hX1 : χ (ι2 (gPt (σ := σ) L s N x)) * Real.exp (-remTilde L s ℓ (gPt (σ := σ) L s N x)) *
          Real.exp (-tailA σ L N x) ≤ 1 :=
        mul_le_one₀ (mul_le_one₀ hχx.2 (Real.exp_pos _).le e1) (Real.exp_pos _).le e2
      unfold branchWeight
      refine ⟨div_nonneg hX0 (abs_nonneg _), ?_⟩
      rw [div_eq_mul_inv]
      calc _ ≤ 1 * 2 := mul_le_mul hX1 hdet.2 (inv_nonneg.2 (abs_nonneg _)) zero_le_one
        _ = 2 := one_mul 2
    · rw [Set.indicator_of_notMem hw]
      exact ⟨le_rfl, by norm_num⟩


end NlsGge.Signed.Periodic.FP14FiniteNR2

#print axioms NlsGge.Signed.Periodic.FP14FiniteNR2.fp14_fixedN_identity
#print axioms NlsGge.Signed.Periodic.FP14FiniteNR2.gamma_plane
#print axioms NlsGge.Signed.Periodic.FP14FiniteNR2.fourierLikelihood_plane
#print axioms NlsGge.Signed.Periodic.FP14FiniteNR2.mem_ball_of_chi
#print axioms NlsGge.Signed.Periodic.FP14FiniteNR2.remTilde_nonneg
#print axioms NlsGge.Signed.Periodic.FP14FiniteNR2.concrete_integral_eq_image_reciprocal_det

/-! ===================================================================================================
## OWNER-CP7-D1 (W2) suffix, author `fork` (Claude), 2026-11-21.
Everything above this banner is W1's `fp14N_r2_packaged.lean` (d2ef9e17) byte-for-byte (its statement-only version d2ef9e17, saved as W1_prefix_d2ef9e17.lean) after its import block
(imports are merged at the top of this file).  Below: the `N → ∞` limit, domination and same-`Ψ` assembly:
`FP14FixedNIdentity → FP06LocalizedNormalizer` (source 02c:414-432; IN-LOCAL-GALERKIN (II)/(III) via the
compiled `W09_localGalerkinInverse_ballG`, `K : E_s → E_{s-1}` continuity (W04), determinant → 1
(`local_galerkin_finite_section`), `continuous_remTilde`/`remTilde_psi`, reflection invariance `map_rho`).
=================================================================================================== -/

namespace NlsGge.Signed.Periodic.FP14D1
open MeasureTheory Filter Topology Set
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.Probability NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FiniteGap NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe
open NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Birkhoff NlsGge.Sobolev38
open NlsGge.ThirdConsultation.PDE NlsGge.InfiniteVolume NlsGge.Signed.Periodic.FP14FiniteNR2

/-- Coordinates of a plane point `v ∈ P_N h⁰`. -/
def vcoe {N : ℕ} (v : (cp38 N).V) : ℤ → ℂ := carrierCoe38 ((0 : ℕ) : ℝ) (v : H0_38)

section Defs
variable {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

/-- The unit-frame plane point `P_N z'`, `z' = √L · ℓ z` (unreflected: `T(Φ_L⁻¹-coordinates) = √L ℓ z`). -/
def zPlane (L s : ℝ) (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2) (N : ℕ)
    (z : GaussianHilbert (evenSeries σ) L s) : (cp38 N).V :=
  ⟨(cp38 N).P (carrierZero38 (⇑((Real.sqrt L : ℂ) • ℓ z))
    ((mem_seqSobolev38_zero_iff _).2 (lp.memℓp _))), (cp38 N).P_mem_V _⟩

open Classical in
/-- The element of `H` with physical coefficients `-(√L)⁻¹ c(-n)`, `0` if that sequence is not in `H`. -/
def physOf (L s : ℝ) (c : ℤ → ℂ) : GaussianHilbert (evenSeries σ) L s :=
  if h : (fun n : ℤ => -((Real.sqrt L : ℂ)⁻¹ * c (-n))) ∈
      Set.range (cmPhysicalCoefficients (evenSeries σ) L s) then h.choose else 0

end Defs

/-- `Σ_{|n|>N} L⁻¹ S(2πn/L) |T(c)_n|²` (equal to W1's `tailA` on plane points, `tailA_eq`). -/
def tailE (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (c : ℤ → ℂ) : ℝ :=
  ∑' n : ℤ, if n ∈ symmetricModes N then 0
    else L⁻¹ * evenSeries σ (2 * Real.pi * n / L) * ‖actualBirkhoffInput38.T c n‖ ^ 2

/-! ### Plane lemmas -/

theorem vcoe_off {N : ℕ} (v : (cp38 N).V) (n : ℤ) (hn : n ∉ symmetricModes N) : vcoe v n = 0 := by
  have hfix : (cp38 N).P (v : H0_38) = v := ((cp38 N).mem_V_iff _).1 v.2
  unfold vcoe
  rw [← hfix, cp38_P, carrierCoe38_projC38, if_neg hn]

theorem vcoe_ext {N : ℕ} {v w : (cp38 N).V} (h : vcoe v = vcoe w) : v = w :=
  Subtype.ext (carrierExt38 h)

theorem vcoe_TN (N : ℕ) (v : (cp38 N).V) (n : ℤ) :
    vcoe (actualBirkhoffInput38.TN N v) n =
      if n ∈ symmetricModes N then actualBirkhoffInput38.T (vcoe v) n else 0 := by
  unfold vcoe
  rw [BirkhoffInput38.TN_coe, carrierCoe38_projC38, BirkhoffTop38.TC_coe]

section Main
variable {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

theorem vcoe_zPlane (L s : ℝ) (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (N : ℕ) (z : GaussianHilbert (evenSeries σ) L s) (n : ℤ) :
    vcoe (zPlane L s ℓ N z) n = if n ∈ symmetricModes N then ((Real.sqrt L : ℂ) • ℓ z : lp _ 2) n else 0 := by
  unfold vcoe zPlane
  simp only [cp38_P, carrierCoe38_projC38, carrierCoe38_carrierZero38]

/-- The unit-period rate data of the scaled reference `S_L`. -/
abbrev RL (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) : RateData :=
  convexRateData hp (div_pos hb hL) (scaled_convexReference hp hb hσ L hL).1

theorem RL_a (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (n : ℤ) :
    (RL hp hb hσ L hL).a n = L⁻¹ * evenSeries σ (2 * Real.pi * n / L) := by
  show evenSeries (CP7PhysicalPeriodProbe.scaledCoefficients L σ) (2 * Real.pi * (n : ℝ)) = _
  rw [(scaled_convexReference hp hb hσ L hL).2]

theorem rate_cmp (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ,
      rateWeight (RL hp hb hσ L hL) s n ≤ C * cmPhysicalAmbientWeight (evenSeries σ) L s n ∧
      cmPhysicalAmbientWeight (evenSeries σ) L s n ≤ C * rateWeight (RL hp hb hσ L hL) s n := by
  obtain ⟨C, hC, hCw⟩ := psi_weights hp hb hσ L hL s hs
  refine ⟨C, hC, fun n => ?_⟩
  have e := congrFun (convexEWeight_eq (by linarith : (0 : ℝ) < p) (scaled_convexReference hp hb hσ L hL).1
    (RL hp hb hσ L hL) (fun n => rfl) s) n
  rw [← e]
  exact hCw n

theorem cm_summable (L s : ℝ) (x : GaussianHilbert (evenSeries σ) L s) :
    Summable (fun n : ℤ => cmPhysicalAmbientWeight (evenSeries σ) L s n *
      ‖cmPhysicalCoefficients (evenSeries σ) L s x n‖ ^ 2) :=
  (FP04HC.cm_hasSum (σ := σ) L s x).summable

/-- `z' = √L · ℓ z ∈ E_s`. -/
theorem zprime_mem (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs : 0 ≤ s) (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (z : GaussianHilbert (evenSeries σ) L s) :
    (⇑((Real.sqrt L : ℂ) • ℓ z) : ℤ → ℂ) ∈ seqEG38 (RL hp hb hσ L hL) s := by
  obtain ⟨C, hC, hCw⟩ := rate_cmp hp hb hσ L hL s hs
  rw [mem_seqEG38_iff]
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (rateWeight_pos _ s n).le (sq_nonneg _))
    (fun n => ?_) ((cm_summable L s z).mul_left (C * L))
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hℓ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg L), mul_pow, Real.sq_sqrt hL.le]
  have h1 := (hCw n).1
  have h2 := sq_nonneg ‖cmPhysicalCoefficients (evenSeries σ) L s z n‖
  calc rateWeight (RL hp hb hσ L hL) s n * (L * ‖cmPhysicalCoefficients (evenSeries σ) L s z n‖ ^ 2)
      ≤ (C * cmPhysicalAmbientWeight (evenSeries σ) L s n) *
          (L * ‖cmPhysicalCoefficients (evenSeries σ) L s z n‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hL.le h2)
    _ = _ := by ring

/-- Every sequence of `E_s` has its reflected physical sequence in `H`. -/
theorem refl_summable (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs : 0 ≤ s) (c : ℤ → ℂ) (hc : c ∈ seqEG38 (RL hp hb hσ L hL) s) :
    Summable (fun n : ℤ => cmPhysicalAmbientWeight (evenSeries σ) L s n *
      ‖-((Real.sqrt L : ℂ)⁻¹ * c (-n))‖ ^ 2) := by
  obtain ⟨C, hC, hCw⟩ := rate_cmp hp hb hσ L hL s hs
  have h1 := (mem_seqEG38_iff _ s c).1 hc
  have h2 : Summable (fun m : ℤ => cmPhysicalAmbientWeight (evenSeries σ) L s m * ‖c m‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg ((cmPhysicalAmbientWeight_pos _ L s).out m).le
      (sq_nonneg _)) (fun m => by
        calc _ ≤ (C * rateWeight (RL hp hb hσ L hL) s m) * ‖c m‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (hCw m).2 (sq_nonneg _)
          _ = C * (rateWeight (RL hp hb hσ L hL) s m * ‖c m‖ ^ 2) := by ring) (h1.mul_left C)
  have h3 := ((Equiv.neg ℤ).summable_iff.mpr h2).mul_left L⁻¹
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, norm_neg, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L), mul_pow, inv_pow, Real.sq_sqrt hL.le]
  rw [cmWeight_even (evenSeries σ) (fun r => evenSeries_even σ r) L s n]
  ring

theorem physOf_coeff (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs : 0 ≤ s) (c : ℤ → ℂ) (hc : c ∈ seqEG38 (RL hp hb hσ L hL) s) (n : ℤ) :
    cmPhysicalCoefficients (evenSeries σ) L s (physOf L s c) n = -((Real.sqrt L : ℂ)⁻¹ * c (-n)) := by
  have hr : (fun n : ℤ => -((Real.sqrt L : ℂ)⁻¹ * c (-n))) ∈
      Set.range (cmPhysicalCoefficients (evenSeries σ) L s) := by
    rw [cmPhysicalCoefficients_range]
    exact refl_summable hp hb hσ L hL s hs c hc
  unfold physOf
  rw [dif_pos hr]
  exact congrFun hr.choose_spec n

/-- Lipschitz bound of `physOf` on `E_s`. -/
theorem physOf_dist (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs : 0 ≤ s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a a' : ECarrierG38 (RL hp hb hσ L hL) s,
      ‖physOf (σ := σ) L s (eCoeG38 _ s a) - physOf L s (eCoeG38 _ s a')‖ ^ 2 ≤ K * ‖a - a'‖ ^ 2 := by
  obtain ⟨C, hC, hCw⟩ := rate_cmp hp hb hσ L hL s hs
  refine ⟨L⁻¹ * C, mul_nonneg (inv_nonneg.2 hL.le) hC.le, fun a a' => ?_⟩
  have h1 := FP04HC.cm_hasSum (σ := σ) L s (physOf L s (eCoeG38 _ s a) - physOf L s (eCoeG38 _ s a'))
  have hsum := (mem_seqEG38_iff _ s _).1 (eCoeG38_mem _ s (a - a'))
  have h2 : HasSum (fun n : ℤ => rateWeight (RL hp hb hσ L hL) s n * ‖eCoeG38 _ s (a - a') n‖ ^ 2)
      (‖a - a'‖ ^ 2) := by
    rw [norm_sq_eCarrierG38]; exact hsum.hasSum
  have h3 := ((Equiv.neg ℤ).hasSum_iff.mpr h2).mul_left (L⁻¹ * C)
  refine hasSum_le (fun n => ?_) h1 h3
  have hc : cmPhysicalCoefficients (evenSeries σ) L s
      (physOf L s (eCoeG38 _ s a) - physOf L s (eCoeG38 _ s a')) n =
      -((Real.sqrt L : ℂ)⁻¹ * eCoeG38 _ s (a - a') (-n)) := by
    rw [FP04HC.cm_coeff_sub, physOf_coeff hp hb hσ L hL s hs _ (eCoeG38_mem _ s a),
      physOf_coeff hp hb hσ L hL s hs _ (eCoeG38_mem _ s a')]
    show _ = -((Real.sqrt L : ℂ)⁻¹ * (eCoeG38 _ s a (-n) - eCoeG38 _ s a' (-n)))
    ring
  rw [hc]
  simp only [Function.comp_apply, Equiv.neg_apply, norm_neg, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L), mul_pow, inv_pow, Real.sq_sqrt hL.le]
  have hw := (hCw (-n)).2
  rw [cmWeight_even (evenSeries σ) (fun r => evenSeries_even σ r) L s n] at hw
  have hL' : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
  have hn := sq_nonneg ‖eCoeG38 _ s (a - a') (-n)‖
  calc cmPhysicalAmbientWeight (evenSeries σ) L s n * (L⁻¹ * ‖eCoeG38 _ s (a - a') (-n)‖ ^ 2)
      ≤ (C * rateWeight (RL hp hb hσ L hL) s (-n)) * (L⁻¹ * ‖eCoeG38 _ s (a - a') (-n)‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hw (mul_nonneg hL' hn)
    _ = _ := by ring

theorem physOf_tendsto (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs : 0 ≤ s) {a : ℕ → ECarrierG38 (RL hp hb hσ L hL) s} {a0 : ECarrierG38 (RL hp hb hσ L hL) s}
    (ha : Tendsto a atTop (𝓝 a0)) :
    Tendsto (fun N => physOf (σ := σ) L s (eCoeG38 _ s (a N))) atTop (𝓝 (physOf L s (eCoeG38 _ s a0))) := by
  obtain ⟨K, hK, hKd⟩ := physOf_dist (σ := σ) hp hb hσ L hL s hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hT : Tendsto (fun N => ‖a N - a0‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp ha
  have hT2 : Tendsto (fun N => Real.sqrt K * ‖a N - a0‖) atTop (𝓝 0) := by
    simpa using hT.const_mul (Real.sqrt K)
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hT2
  rw [← Real.sqrt_sq (norm_nonneg (physOf L s (eCoeG38 _ s (a N)) - physOf L s (eCoeG38 _ s a0))),
    ← Real.sqrt_sq (norm_nonneg (a N - a0)), ← Real.sqrt_mul hK]
  exact Real.sqrt_le_sqrt (hKd _ _)

/-! ### The projected tail -/

theorem tailE_nonneg (L : ℝ) (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) : 0 ≤ tailE σ L N c := by
  unfold tailE
  refine tsum_nonneg fun n => ?_
  split_ifs
  · exact le_rfl
  · have := (Fact.out : ∀ ξ : ℝ, 0 < evenSeries σ ξ) (2 * Real.pi * n / L)
    positivity

theorem one_le_jb (n : ℤ) : 1 ≤ japaneseBracket n := by
  unfold japaneseBracket
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (n : ℝ)])

/-- `K = T - Id : E_s → E_{s-1}` (compiled W04). -/
abbrev Kmap (R : RateData) (s : ℝ) : ECarrierG38 R s → ECarrierG38 R (s - 1) :=
  eMapG38 R s (s - 1) (fun y => actualBirkhoffInput38.T y - y)
    (actualBirkhoffInput38.K_mem_EG38 actualOneSmoothingInput38 R s)

theorem Kmap_continuous (R : RateData) (s : ℝ) : Continuous (Kmap R s) :=
  continuousOn_univ.mp (actualBirkhoffInput38.analytic_K_EG38 actualOneSmoothingInput38 R s).continuousOn

/-- For `a` supported in `|n| ≤ N`, the tail action is at most `‖(I - P_N) K a‖²_{E_{s-1}}`. -/
theorem tailE_le (R : RateData) (L : ℝ) (hRa : ∀ n : ℤ, R.a n = L⁻¹ * evenSeries σ (2 * Real.pi * n / L))
    (s : ℝ) (hs2 : s < 1) (N : ℕ) (a : ECarrierG38 R s)
    (hsupp : ∀ n, n ∉ symmetricModes N → eCoeG38 R s a n = 0) :
    tailE σ L N (eCoeG38 R s a) ≤
      ‖Kmap R s a - projEG38 R (s - 1) N (Kmap R s a)‖ ^ 2 := by
  set u := Kmap R s a - projEG38 R (s - 1) N (Kmap R s a) with hu
  rw [norm_sq_eCarrierG38]
  have hsum := (mem_seqEG38_iff R (s - 1) _).1 (eCoeG38_mem R (s - 1) u)
  have hcoe : ∀ n, eCoeG38 R (s - 1) u n =
      if n ∈ symmetricModes N then 0 else actualBirkhoffInput38.T (eCoeG38 R s a) n - eCoeG38 R s a n := by
    intro n
    show eCoeG38 R (s - 1) (Kmap R s a) n - eCoeG38 R (s - 1) (projEG38 R (s - 1) N (Kmap R s a)) n = _
    rw [eCoe38_projEG38]
    split_ifs <;> simp [Kmap]
  have hle : ∀ n : ℤ, (if n ∈ symmetricModes N then 0
      else L⁻¹ * evenSeries σ (2 * Real.pi * n / L) * ‖actualBirkhoffInput38.T (eCoeG38 R s a) n‖ ^ 2) ≤
      rateWeight R (s - 1) n * ‖eCoeG38 R (s - 1) u n‖ ^ 2 := by
    intro n
    rw [hcoe n]
    split_ifs with hn
    · simp
    · rw [hsupp n hn, sub_zero]
      have hw : L⁻¹ * evenSeries σ (2 * Real.pi * n / L) ≤ rateWeight R (s - 1) n := by
        unfold rateWeight
        rw [← hRa n]
        have hpos := R.pos n
        have h1 : 1 ≤ Real.rpow (japaneseBracket n) (-2 * (s - 1)) :=
          Real.one_le_rpow (one_le_jb n) (by linarith)
        nlinarith
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  have h0 : ∀ n : ℤ, 0 ≤ (if n ∈ symmetricModes N then 0
      else L⁻¹ * evenSeries σ (2 * Real.pi * n / L) * ‖actualBirkhoffInput38.T (eCoeG38 R s a) n‖ ^ 2) := by
    intro n
    split_ifs
    · exact le_rfl
    · rw [← hRa n]
      exact mul_nonneg (R.pos n).le (sq_nonneg _)
  unfold tailE
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le h0 hle hsum) hsum

theorem tail_tendsto (R : RateData) (s : ℝ) {a : ℕ → ECarrierG38 R s} {a0 : ECarrierG38 R s}
    (ha : Tendsto a atTop (𝓝 a0)) :
    Tendsto (fun N : ℕ => ‖Kmap R s (a N) - projEG38 R (s - 1) N (Kmap R s (a N))‖ ^ 2) atTop (𝓝 0) := by
  have hK : Tendsto (fun N => Kmap R s (a N)) atTop (𝓝 (Kmap R s a0)) :=
    ((Kmap_continuous R s).tendsto a0).comp ha
  have hd : Tendsto (fun N => ‖Kmap R s (a N) - Kmap R s a0‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hK
  have hp : Tendsto (fun N : ℕ => ‖Kmap R s a0 - projEG38 R (s - 1) N (Kmap R s a0)‖) atTop (𝓝 0) := by
    have := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_projEG38 R (s - 1) (Kmap R s a0))
    refine this.congr fun N => ?_
    rw [norm_sub_rev]
  have hb : Tendsto (fun N : ℕ => 2 * ‖Kmap R s (a N) - Kmap R s a0‖ +
      ‖Kmap R s a0 - projEG38 R (s - 1) N (Kmap R s a0)‖) atTop (𝓝 0) := by
    simpa using (hd.const_mul 2).add hp
  have hn : Tendsto (fun N : ℕ => ‖Kmap R s (a N) - projEG38 R (s - 1) N (Kmap R s (a N))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hb
    set k := Kmap R s (a N)
    set k0 := Kmap R s a0
    set P := projEG38 R (s - 1) N
    have e : k - P k = (k - k0) + (k0 - P k0) + P (k0 - k) := by
      rw [map_sub]; abel
    have hP : ‖P (k0 - k)‖ ≤ ‖k - k0‖ := by
      calc ‖P (k0 - k)‖ ≤ ‖P‖ * ‖k0 - k‖ := P.le_opNorm _
        _ ≤ 1 * ‖k0 - k‖ := mul_le_mul_of_nonneg_right (norm_projEG38_le R (s - 1) N) (norm_nonneg _)
        _ = ‖k - k0‖ := by rw [one_mul, norm_sub_rev]
    rw [e]
    calc ‖(k - k0) + (k0 - P k0) + P (k0 - k)‖ ≤ ‖(k - k0) + (k0 - P k0)‖ + ‖P (k0 - k)‖ := norm_add_le _ _
      _ ≤ ‖k - k0‖ + ‖k0 - P k0‖ + ‖P (k0 - k)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith
  simpa using hn.pow 2

/-! ### Identification of W1's objects -/

theorem vcoe_memE (R : RateData) (s : ℝ) {N : ℕ} (v : (cp38 N).V) : vcoe v ∈ seqEG38 R s := by
  rw [mem_seqEG38_iff]
  exact summable_of_ne_finset_zero (s := symmetricModes N) (fun n hn => by simp [vcoe_off v n hn])

theorem gPt_eq_physOf (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs : 0 ≤ s) {N : ℕ} (v : (cp38 N).V) :
    gPt (σ := σ) L s N v = physOf L s (vcoe v) := by
  apply cmPhysicalCoefficients_injective (evenSeries σ) L s
  funext n
  rw [coeff_gPt, fromV_apply, physOf_coeff hp hb hσ L hL s hs _ (vcoe_memE _ s v)]
  split_ifs with h
  · rfl
  · have h' : -n ∉ symmetricModes N := fun h'' => h ((SonnetA2.mem_symmetricModes_neg N n).1 h'')
    rw [vcoe_off v (-n) h']
    simp

theorem tailA_eq (L : ℝ) (hL : 0 < L) {N : ℕ} (v : (cp38 N).V) :
    tailA σ L N v = tailE σ L N (vcoe v) := by
  unfold tailA tailE
  refine tsum_congr fun n => ?_
  split_ifs
  · rfl
  · rw [BirkhoffTop38.TC_coe]
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L),
      mul_pow, inv_pow, Real.sq_sqrt hL.le]
    unfold vcoe
    ring

theorem toVc_eq_zPlane (L s : ℝ) (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (N : ℕ) (y z : GaussianHilbert (evenSeries σ) L s)
    (hyz : cmPhysicalCoefficients (evenSeries σ) L s y =
      FP06HC.reflectSeq (cmPhysicalCoefficients (evenSeries σ) L s z)) :
    toVc L N (cmPhysicalCoefficients (evenSeries σ) L s z) = zPlane L s ℓ N y := by
  apply vcoe_ext
  funext m
  rw [vcoe_zPlane]
  show unitSeq L N (cmPhysicalCoefficients (evenSeries σ) L s z) m = _
  unfold unitSeq
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hℓ, hyz]
  split_ifs
  · simp only [FP06HC.reflectSeq]; ring
  · rfl

/-! ### Two elementary estimates -/

/-- a continuous cutoff vanishing off the closed `2R`-ball is nonzero only on the open ball -/
theorem norm_lt_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (χ : E → ℝ) (hχc : Continuous χ)
    (R : ℝ) (hR : 0 < R) (h0 : ∀ y, 2 * R < ‖y‖ → χ y = 0) (u : E) (hu : χ u ≠ 0) : ‖u‖ < 2 * R := by
  by_contra h
  push_neg at h
  have hu0 : 0 < ‖u‖ := by linarith
  have ht : Tendsto (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) • u) atTop (𝓝 u) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1
    simpa using h1.smul_const u
  have hz : ∀ k : ℕ, χ ((1 + 1 / ((k : ℝ) + 1)) • u) = 0 := by
    intro k
    apply h0
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith
  have hl := (hχc.tendsto u).comp ht
  have : χ u = 0 := tendsto_nhds_unique hl (by simp only [Function.comp_def, hz]; exact tendsto_const_nhds)
  exact hu this

theorem smw2_eq (n : ℤ) : sobolevModeWeight (((1 + 1 : ℕ)) : ℝ) n = (1 + (n : ℝ) ^ 2) ^ 2 := by
  unfold sobolevModeWeight japaneseBracket
  rw [show (2 : ℝ) * (((1 + 1 : ℕ)) : ℝ) = ((4 : ℕ) : ℝ) by norm_num]
  show Real.sqrt (1 + (n : ℝ) ^ 2) ^ ((4 : ℕ) : ℝ) = _
  rw [Real.rpow_natCast, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]

/-- the unit-frame `h²` norm of the transport `-√L û(-m)` of a period-`L` `H²` field `u` -/
theorem h2_le (L : ℝ) (hL : 0 < L) (u : PeriodicSobolev L 2) (w : H2_38)
    (hw : ∀ m, carrierCoe38 (((1 + 1 : ℕ)) : ℝ) w m =
      -((Real.sqrt L : ℂ) * (show WeightedHilbert (physicalSobolevWeight L 2) from u) (-m))) :
    ‖w‖ ≤ Real.sqrt (L * (1 + (L / (2 * Real.pi)) ^ 2) ^ 2) * ‖u‖ := by
  set K2 := L * (1 + (L / (2 * Real.pi)) ^ 2) ^ 2 with hK2
  have hK0 : 0 ≤ K2 := by positivity
  have h1 := carrier_hasSum_norm_sq38 _ w
  have h2 := weightedHilbert_hasSum (physicalSobolevWeight L 2)
    (show WeightedHilbert (physicalSobolevWeight L 2) from u)
  have h3 := ((Equiv.neg ℤ).hasSum_iff.mpr h2).mul_left K2
  have hle : ‖w‖ ^ 2 ≤ K2 * ‖u‖ ^ 2 := by
    refine hasSum_le (fun m => ?_) h1 h3
    simp only [Function.comp_apply, Equiv.neg_apply]
    rw [hw m, smw2_eq]
    set X := ‖(show WeightedHilbert (physicalSobolevWeight L 2) from u) (-m)‖ ^ 2 with hX
    have hX0 : 0 ≤ X := sq_nonneg _
    have e1 : ‖-((Real.sqrt L : ℂ) * (show WeightedHilbert (physicalSobolevWeight L 2) from u) (-m))‖ ^ 2 =
        L * X := by
      rw [hX, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L),
        mul_pow, Real.sq_sqrt hL.le]
    rw [e1]
    have e2 : physicalSobolevWeight L 2 (-m) = (1 + (2 * Real.pi * m / L) ^ 2) ^ 2 := by
      unfold physicalSobolevWeight physicalFrequency
      push_cast
      ring
    rw [e2]
    set a := L / (2 * Real.pi) with ha
    set t := 2 * Real.pi * m / L with ht
    have hat : (m : ℝ) = a * t := by
      rw [ha, ht]; field_simp
    have hkey : 1 + (m : ℝ) ^ 2 ≤ (1 + a ^ 2) * (1 + t ^ 2) := by
      rw [hat]; nlinarith [sq_nonneg a, sq_nonneg t]
    have hsq : (1 + (m : ℝ) ^ 2) ^ 2 ≤ ((1 + a ^ 2) * (1 + t ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hkey 2
    have : (1 + (m : ℝ) ^ 2) ^ 2 * (L * X) ≤ ((1 + a ^ 2) * (1 + t ^ 2)) ^ 2 * (L * X) :=
      mul_le_mul_of_nonneg_right hsq (mul_nonneg hL.le hX0)
    calc (1 + (m : ℝ) ^ 2) ^ 2 * (L * X) ≤ ((1 + a ^ 2) * (1 + t ^ 2)) ^ 2 * (L * X) := this
      _ = K2 * ((1 + t ^ 2) ^ 2 * X) := by rw [hK2]; ring
  rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul hK0]
  exact Real.sqrt_le_sqrt hle

/-! ### Pointwise convergence of the transformed integrand (source 02c:414-428) -/

open Classical in
/-- **Pointwise limit.**  At every `y`, the transformed integrand at the plane point `P_N(√L ℓ y)` tends to
`χ(ι₂(Ψ y)) e^{-Rz y}` with the SAME `Ψ` and remainder of `FP06LocalizedNormalizer`. -/
theorem pointwise (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)))
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
    (hι2 : ∀ x n, (show WeightedHilbert (physicalSobolevWeight L 2) from ι2 x) n =
      cmPhysicalCoefficients (evenSeries σ) L s x n)
    (R : ℝ) (hR : 0 < R) (χ : PeriodicSobolev L 2 → ℝ) (hχc : Continuous χ)
    (hχ0 : ∀ y, 2 * R < ‖y‖ → χ y = 0) (y : GaussianHilbert (evenSeries σ) L s) :
    Tendsto (fun N => Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
        (fun w => branchWeight L s ℓ ι2 χ N
          (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w))
        (zPlane L s ℓ N y)) atTop
      (𝓝 (χ (ι2 (Ψ y)) *
        Real.exp (-(remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ y)))))) := by
  have hs : (0 : ℝ) ≤ s := by linarith
  have hs1' : s < 1 := by
    have := one_div_pos.2 (by linarith : (0 : ℝ) < p); linarith
  have hsL : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hL).ne'
  set RR := RL hp hb hσ L hL with hRR
  set z' : ECarrierG38 RR s := eMkG38 RR s _ (zprime_mem hp hb hσ L hL s hs ℓ hℓ y) with hz'
  obtain ⟨xN, hlim, hsol, hball⟩ :=
    actualBirkhoffInput38.W09_localGalerkinInverse_ballG actualOneSmoothingInput38 RR s z'
  set x := (actualBirkhoffInput38.weightedHomeoEG38 actualOneSmoothingInput38 RR s).symm z' with hx
  have hxc : eCoeG38 RR s x = fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ y)) := by
    rw [hx, BirkhoffInput38.weightedHomeoEG38_symm_apply, ← actualTinv38_lp]
    rfl
  have hxΨ : physOf (σ := σ) L s (eCoeG38 RR s x) = Ψ y := by
    apply cmPhysicalCoefficients_injective (evenSeries σ) L s
    funext n
    rw [physOf_coeff hp hb hσ L hL s hs _ (eCoeG38_mem RR s x), hΨ, hxc]
  have hRz := FP06HC.remTilde_psi L hL s ℓ hℓ Ψ hΨ y
  -- radii
  set Rad := max (radiusR L R) (‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) x‖ + 1) with hRadd
  have hRad : ‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) x‖ < Rad :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  obtain ⟨N₁, huniq⟩ := hball Rad hRad
  have hconv : Tendsto (fun N => eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) (xN N)) atTop
      (𝓝 (eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) x)) :=
    ((continuous_eToSobG38 RR s _).tendsto x).comp hlim
  have hnormT : Tendsto (fun N => ‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) (xN N)‖) atTop
      (𝓝 ‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) x‖) := (continuous_norm.tendsto _).comp hconv
  have hnormRad : ∀ᶠ N in atTop, ‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) (xN N)‖ < Rad :=
    hnormT.eventually (gt_mem_nhds hRad)
  -- the plane points of the Galerkin branch
  have hmem0 : ∀ N, eCoeG38 RR s (xN N) ∈ seqSobolev38 0 :=
    fun N => seqE38_subset_seqSobolevG38 RR s 0 (eCoeG38_mem RR s (xN N))
  let xV : ∀ N : ℕ, (cp38 N).V := fun N =>
    ⟨(cp38 N).P (carrierZero38 (eCoeG38 RR s (xN N)) (hmem0 N)), (cp38 N).P_mem_V _⟩
  have hvx : ∀ N, actualBirkhoffInput38.GalerkinSol38 N (eCoeG38 RR s z') (eCoeG38 RR s (xN N)) →
      vcoe (xV N) = eCoeG38 RR s (xN N) := by
    intro N hS
    funext n
    show carrierCoe38 _ ((cp38 N).P _) n = _
    rw [cp38_P, carrierCoe38_projC38, carrierCoe38_carrierZero38]
    split_ifs with h
    · rfl
    · exact (hS.1 n h).symm
  have hTx : ∀ N, actualBirkhoffInput38.GalerkinSol38 N (eCoeG38 RR s z') (eCoeG38 RR s (xN N)) →
      actualBirkhoffInput38.TN N (xV N) = zPlane L s ℓ N y := by
    intro N hS
    apply vcoe_ext
    funext n
    rw [vcoe_TN, vcoe_zPlane, hvx N hS]
    split_ifs with h
    · exact hS.2 n h
    · rfl
  have hxball : ∀ N (r : ℝ), actualBirkhoffInput38.GalerkinSol38 N (eCoeG38 RR s z') (eCoeG38 RR s (xN N)) →
      ‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) (xN N)‖ ≤ r → xV N ∈ ballV38 N r := by
    intro N r hS hr
    refine ⟨eToSobG38 RR s _ (xN N), hr, ?_⟩
    apply carrierExt38
    rw [i20_38, carrierCoe38_incl38, carrierCoe_eToSobG38]
    exact (hvx N hS).symm
  -- identification of the change-of-variable preimage with the Galerkin branch (IN-LOCAL-GALERKIN (III))
  have hbranch : ∀ N ≥ N₁, actualBirkhoffInput38.GalerkinSol38 N (eCoeG38 RR s z') (eCoeG38 RR s (xN N)) →
      zPlane L s ℓ N y ∈ actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R) →
      Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) (zPlane L s ℓ N y) = xV N := by
    intro N hN hS hz
    have hv := Function.invFunOn_mem hz
    have hTv := Function.invFunOn_eq hz
    set v := Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) (zPlane L s ℓ N y)
    obtain ⟨w, hw, hwv⟩ := hv
    have hcw : carrierCoe38 (((1 + 1 : ℕ)) : ℝ) w = vcoe v := by
      have := congrArg (carrierCoe38 ((0 : ℕ) : ℝ)) hwv
      rw [i20_38, carrierCoe38_incl38] at this
      exact this
    have hGal : actualBirkhoffInput38.GalerkinSol38 N (eCoeG38 RR s z') (carrierCoe38 (((1 + 1 : ℕ)) : ℝ) w) := by
      rw [hcw]
      refine ⟨fun n hn => vcoe_off v n hn, fun n hn => ?_⟩
      have := congrFun (congrArg vcoe hTv) n
      rw [vcoe_TN, vcoe_zPlane, if_pos hn, if_pos hn] at this
      exact this
    have := huniq N hN w (le_trans hw (le_max_left _ _)) hGal
    apply vcoe_ext
    rw [hvx N hS, ← hcw, this]
  -- the four factors
  have hA : Tendsto (fun N => χ (ι2 (physOf (σ := σ) L s (eCoeG38 RR s (xN N))))) atTop
      (𝓝 (χ (ι2 (Ψ y)))) := by
    rw [← hxΨ]
    exact ((hχc.comp ι2.continuous).tendsto _).comp (physOf_tendsto hp hb hσ L hL s hs hlim)
  have hB : Tendsto (fun N => Real.exp (-FP06HC.remTilde L s ℓ (physOf (σ := σ) L s (eCoeG38 RR s (xN N)))))
      atTop (𝓝 (Real.exp (-FP06HC.remTilde L s ℓ (Ψ y)))) := by
    rw [← hxΨ]
    exact ((Real.continuous_exp.comp (FP06HC.continuous_remTilde hp hb hσ L hL s hs1 hs2 ℓ hℓ).neg).tendsto _).comp
      (physOf_tendsto hp hb hσ L hL s hs hlim)
  have hC : Tendsto (fun N => Real.exp (-tailE σ L N (eCoeG38 RR s (xN N)))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N => tailE σ L N (eCoeG38 RR s (xN N))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun N => tailE_nonneg L hL N _) ?_ (tail_tendsto RR s hlim)
      filter_upwards [hsol] with N hS
      exact tailE_le RR L (RL_a hp hb hσ L hL) s hs1' N (xN N) hS.1
    have h1 := h0.neg
    rw [neg_zero] at h1
    have h2 := (Real.continuous_exp.tendsto 0).comp h1
    rw [Real.exp_zero] at h2
    exact h2
  have hD : Tendsto (fun N => |actualBirkhoffInput38.detTN N (xV N)|) atTop (𝓝 1) := by
    obtain ⟨-, -, h3⟩ := local_galerkin_finite_section Rad
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h3 ε hε, hsol, hnormRad] with N hN hS hn
    rw [Real.dist_eq]
    exact hN _ (hxball N Rad hS hn.le)
  set H : ℕ → ℝ := fun N => χ (ι2 (physOf (σ := σ) L s (eCoeG38 RR s (xN N)))) *
      Real.exp (-FP06HC.remTilde L s ℓ (physOf (σ := σ) L s (eCoeG38 RR s (xN N)))) *
      Real.exp (-tailE σ L N (eCoeG38 RR s (xN N))) / |actualBirkhoffInput38.detTN N (xV N)| with hH
  have hHt : Tendsto H atTop (𝓝 (χ (ι2 (Ψ y)) * Real.exp (-FP06HC.remTilde L s ℓ (Ψ y)) * 1 / 1)) :=
    ((hA.mul hB).mul hC).div hD one_ne_zero
  -- eventual form of the integrand
  have hev : ∀ᶠ N in atTop, Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
        (fun w => branchWeight L s ℓ ι2 χ N
          (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w))
        (zPlane L s ℓ N y) =
      if zPlane L s ℓ N y ∈ actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R) then H N else 0 := by
    filter_upwards [eventually_ge_atTop N₁, hsol] with N hN hS
    rw [Set.indicator_apply]
    split_ifs with hz
    · rw [hbranch N hN hS hz]
      unfold branchWeight
      rw [gPt_eq_physOf hp hb hσ L hL s hs, tailA_eq L hL, hvx N hS]
    · rfl
  rw [hRz]
  by_cases hχ : χ (ι2 (Ψ y)) = 0
  · rw [hχ, zero_mul]
    rw [hχ] at hHt
    simp only [zero_mul, zero_div] at hHt
    refine squeeze_zero_norm' ?_ (by simpa using hHt.norm)
    · filter_upwards [hev] with N hN
      rw [hN]
      split_ifs
      · exact le_rfl
      · simp
    all_goals simp
  · -- the branch eventually lies in the change-of-variable domain
    have hlt := norm_lt_of_ne χ hχc R hR hχ0 _ hχ
    have hxr : ‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) x‖ < radiusR L R := by
      have hw : ∀ m, carrierCoe38 (((1 + 1 : ℕ)) : ℝ) (eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) x) m =
          -((Real.sqrt L : ℂ) * (show WeightedHilbert (physicalSobolevWeight L 2) from ι2 (Ψ y)) (-m)) := by
        intro m
        rw [carrierCoe_eToSobG38, hι2, ← hxΨ, physOf_coeff hp hb hσ L hL s hs _ (eCoeG38_mem RR s x), neg_neg]
        field_simp
      have h1 := h2_le L hL (ι2 (Ψ y)) _ hw
      have hK : 0 < Real.sqrt (L * (1 + (L / (2 * Real.pi)) ^ 2) ^ 2) := Real.sqrt_pos.2 (by positivity)
      unfold radiusR
      calc _ ≤ Real.sqrt (L * (1 + (L / (2 * Real.pi)) ^ 2) ^ 2) * ‖ι2 (Ψ y)‖ := h1
        _ < Real.sqrt (L * (1 + (L / (2 * Real.pi)) ^ 2) ^ 2) * (2 * R) := mul_lt_mul_of_pos_left hlt hK
        _ = _ := by ring
    have hin : ∀ᶠ N in atTop, zPlane L s ℓ N y ∈ actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R) := by
      filter_upwards [hnormT.eventually (gt_mem_nhds hxr), hsol] with N hn hS
      exact ⟨xV N, hxball N _ hS hn.le, hTx N hS⟩
    have hHt' : Tendsto H atTop (𝓝 (χ (ι2 (Ψ y)) * Real.exp (-FP06HC.remTilde L s ℓ (Ψ y)))) := by
      simpa using hHt
    refine hHt'.congr' ?_
    filter_upwards [hev, hin] with N h1 h2
    rw [h1, if_pos h2]

end Main

/-! ### Main theorem -/

/-- **D1 (W2).**  The fixed-`N` identity of the W1 lane (the ONE named hypothesis) implies the UNCHANGED
`FP06LocalizedNormalizer`. -/
theorem localizedNormalizer_of_fixedN (hfix : FP14FiniteNR2.FP14FixedNIdentity) :
    FP06HC.FP06LocalizedNormalizer := by
  intro p b hp hb σ hσ L hL s hs1 hs2
  dsimp only
  intro Γ ℓ Ψ hΓp hΓm hℓ hΨm hΨ
  intro ι2 hι2 R hR χ hχc hχb hχ1 hχ0
  have hF : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) := ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
  obtain ⟨N₀, hN₀⟩ := hfix p b hp hb σ hσ L hL s hs1 hs2 Γ ℓ hΓp hΓm hℓ ι2 hι2 R hR χ hχc hχb hχ0
  obtain ⟨ρm, hρ⟩ := FP06HC.rho_exists (σ := σ) L s
  have hρm := FP06HC.measurable_rho ρm hρ
  have hmap := FP06HC.map_rho ρm hρ Γ hΓm
  set f : GaussianHilbert (evenSeries σ) L s → ℝ := fun z => χ (ι2 (Ψ z)) *
    Real.exp (-(remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)))) with hf
  have hfc : Continuous f :=
    ((hχc.comp ι2.continuous).comp (FP04HC.psi_continuous hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ)).mul
      (Real.continuous_exp.comp (FP04HC.remainder_continuous hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ).neg)
  have hint : ∫ z, f (ρm z) ∂Γ = ∫ z, f z ∂Γ := by
    rw [← integral_map hρm.aemeasurable hfc.aestronglyMeasurable, hmap]
  have hpt : ∀ z, Tendsto (fun N => fixedNIntegrand L s ℓ ι2 χ R N (cmPhysicalCoefficients (evenSeries σ) L s z))
      atTop (𝓝 (f (ρm z))) := by
    intro z
    have e : ∀ N, fixedNIntegrand L s ℓ ι2 χ R N (cmPhysicalCoefficients (evenSeries σ) L s z) =
        Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
          (fun w => branchWeight L s ℓ ι2 χ N
            (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w))
          (zPlane L s ℓ N (ρm z)) := fun N => by
      unfold fixedNIntegrand
      rw [toVc_eq_zPlane L s ℓ hℓ N (ρm z) z (hρ z)]
    simp only [e]
    exact pointwise hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ ι2 hι2 R hR χ hχc hχ0 (ρm z)
  have hDCT : Tendsto (fun N => ∫ z, fixedNIntegrand L s ℓ ι2 χ R N
      (cmPhysicalCoefficients (evenSeries σ) L s z) ∂Γ) atTop (𝓝 (∫ z, f (ρm z) ∂Γ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ))
      (eventually_atTop.2 ⟨N₀, fun N hN => ((hN₀ N hN).2.1.comp
        (continuous_cmPhysicalCoefficients (evenSeries σ) L s).measurable).aestronglyMeasurable⟩)
      (eventually_atTop.2 ⟨N₀, fun N hN => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hN₀ N hN).2.2 _).1]
        exact ((hN₀ N hN).2.2 _).2⟩)
      (integrable_const 2) (Eventually.of_forall hpt)
  rw [hint] at hDCT
  exact hDCT.congr' (eventually_atTop.2 ⟨N₀, fun N hN => ((hN₀ N hN).1).symm⟩)

end NlsGge.Signed.Periodic.FP14D1

namespace NlsGge.Signed.Periodic.FP14D1

/-- **D1 closed**: `FP06LocalizedNormalizer`, unconditionally (W1 fixed-`N` identity + W2 limit). -/
theorem fp06LocalizedNormalizer_holds : NlsGge.Signed.Periodic.FP06HC.FP06LocalizedNormalizer :=
  FP14D1.localizedNormalizer_of_fixedN FP14FiniteNR2.fp14_fixedN_identity

end NlsGge.Signed.Periodic.FP14D1

#print axioms NlsGge.Signed.Periodic.FP14D1.fp06LocalizedNormalizer_holds
