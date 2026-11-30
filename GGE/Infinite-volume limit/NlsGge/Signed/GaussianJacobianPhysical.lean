import NlsGge.Signed.GaussianJacobian
import NlsGge.Probability.GaussianFullSupport
import NlsGge.Probability.GaussianSupportHelpers
import NlsGge.Probability.FourierCameronMartin
import NlsGge.Sobolev.PhysicalProjection
import NlsGge.Sobolev.SourceEmbeddings
import NlsGge.Signed.WeightedBirkhoff
import NlsGge.Birkhoff.BirkhoffAPI38
import NlsGge.ThirdConsultation.PDE.BirkhoffRaw
import NlsGge.Atomic.KST.KST065
import NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalForm
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalPeriodic
import NlsGge.Signed.PhysicalPeriodIdentities
import NlsGge.ThirdConsultation.G6.Round5
import NlsGge.ThirdConsultation.G6.SobolevBirkhoff
import NlsGge.ThirdConsultation.G6.SobolevBirkhoffCompat
import NlsGge.ThirdConsultation.G6.SobolevBirkhoffCompatCore
import NlsGge.ThirdConsultation.KO.Basic
import NlsGge.Signed.PhysicalJacobianBridgeL

/-! hard-chain3 self-contained concatenation: hc3_phys_1.lean, hc3_phys_2.lean (verbatim, #print lines dropped) + part 3. -/

/-! hard-chain3, physical consumer of IN-GAUSSIAN-JACOBIAN, part 1: the period-one physical carrier
`E = CMPhysicalAmbient S 1 s` satisfies the structural hypotheses of the abstract bridge
(coordinate projections, open positivity, CM projections, Hilbert--Schmidt inclusion, coefficient map). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Signed.Periodic.HC3Phys
open NlsGge.Probability NlsGge.Analysis.RegularizedDeterminant NlsGge.Pilot

section Proj
variable (w : ℤ → ℝ) [Fact (∀ n, 0 < w n)]

theorem proj_coord (m : Finset ℤ) (x : WeightedRealHilbert w) (n : ℤ) :
    (show WeightedHilbert w from weightedRealProjectionContinuous w m x) n =
      if n ∈ m then (show WeightedHilbert w from x) n else 0 :=
  weightedRealProjection_apply w m x n

theorem proj_idem (m : Finset ℤ) :
    (weightedRealProjectionContinuous w m).comp (weightedRealProjectionContinuous w m) =
      weightedRealProjectionContinuous w m := by
  ext x : 1
  apply Subtype.ext
  funext n
  change (show WeightedHilbert w from weightedRealProjectionContinuous w m
      (weightedRealProjectionContinuous w m x)) n =
    (show WeightedHilbert w from weightedRealProjectionContinuous w m x) n
  rw [proj_coord, proj_coord]
  split_ifs <;> rfl

theorem proj_sym (m : Finset ℤ) : (weightedRealProjectionContinuous w m).IsSymmetric := by
  intro x y
  have h1 : inner ℝ (weightedRealProjectionContinuous w m x)
      (y - weightedRealProjectionContinuous w m y) = 0 :=
    weightedRealProjection_range_residual w m y x
  have h2 : inner ℝ (weightedRealProjectionContinuous w m y)
      (x - weightedRealProjectionContinuous w m x) = 0 :=
    weightedRealProjection_range_residual w m x y
  rw [inner_sub_right] at h1 h2
  change inner ℝ (weightedRealProjectionContinuous w m x) y =
    inner ℝ x (weightedRealProjectionContinuous w m y)
  have h3 := real_inner_comm (weightedRealProjectionContinuous w m x) (weightedRealProjectionContinuous w m y)
  have h4 := real_inner_comm x (weightedRealProjectionContinuous w m y)
  linarith

end Proj

section Carrier
variable (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)] (s : ℝ)

/-- the coordinate projections of the physical carrier -/
abbrev PP (N : ℕ) : CMPhysicalAmbient S 1 s →L[ℝ] CMPhysicalAmbient S 1 s :=
  weightedRealProjectionContinuous (cmPhysicalAmbientWeight S 1 s) (symmetricModes N)

theorem PP_coord (N : ℕ) (x : CMPhysicalAmbient S 1 s) (n : ℤ) :
    cmPhysicalCoefficients S 1 s (PP S s N x) n =
      if n ∈ symmetricModes N then cmPhysicalCoefficients S 1 s x n else 0 :=
  proj_coord _ _ x n

theorem PP_strong (x : CMPhysicalAmbient S 1 s) : Tendsto (fun N => PP S s N x) atTop (𝓝 x) :=
  weightedRealProjection_strong x

theorem coefficients_add (x y : CMPhysicalAmbient S 1 s) :
    cmPhysicalCoefficients S 1 s (x + y) = cmPhysicalCoefficients S 1 s x + cmPhysicalCoefficients S 1 s y :=
  rfl

theorem isOpenPosMeasure (hs : (1 : ℝ) / 2 < s) (Γ : Measure (CMPhysicalAmbient S 1 s))
    (hΓ : Γ.map (cmPhysicalCoefficients S 1 s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency 1 n))) :
    Γ.IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  intro h0
  exact (physicalFourierGaussian_ball_pos S 1 one_pos s hs Γ hΓ x ε hε).ne'
    (measure_mono_null hball h0)

/-- the coefficient map into `h¹`, from a weight comparison -/
def eMap (C : ℝ) (hC : 0 ≤ C)
    (hcmp : ∀ n, GaussianJacobianProbe.h1Weight n ≤ C * cmPhysicalAmbientWeight S 1 s n) :
    CMPhysicalAmbient S 1 s →L[ℝ] GaussianJacobianProbe.H1 :=
  weightedRealComparisonContinuous (cmPhysicalAmbientWeight S 1 s) GaussianJacobianProbe.h1Weight C hC hcmp

theorem eMap_coefficients (C : ℝ) (hC : 0 ≤ C)
    (hcmp : ∀ n, GaussianJacobianProbe.h1Weight n ≤ C * cmPhysicalAmbientWeight S 1 s n) :
    GaussianJacobianProbe.coefficients (eMap S s C hC hcmp) = cmPhysicalCoefficients S 1 s := by
  funext x n
  exact weightedRealComparison_apply _ _ C hC hcmp x n

theorem eMap_injective (C : ℝ) (hC : 0 ≤ C)
    (hcmp : ∀ n, GaussianJacobianProbe.h1Weight n ≤ C * cmPhysicalAmbientWeight S 1 s n) :
    Function.Injective (eMap S s C hC hcmp) :=
  weightedRealComparison_injective _ _ C hC hcmp

end Carrier

section CM
variable (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)] (s : ℝ)
  (Γ : Measure (CMPhysicalAmbient S 1 s)) [IsGaussian Γ]
  (hΓ : Γ.map (cmPhysicalCoefficients S 1 s) =
    NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency 1 n)))
  (hc : ∀ Λ : CMPhysicalAmbient S 1 s →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)

local instance cmCompleteHC3P : CompleteSpace (CameronMartinSpace Γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (gaussianDualToL2 Γ))).topologicalClosure
  infer_instance

/-- CM coordinate projections `Q N = E⁻¹ Pr_N E`. -/
def QQ (N : ℕ) : CameronMartinSpace Γ →L[ℝ] CameronMartinSpace Γ :=
  ((cmPhysicalChaosEquiv S 1 s Γ hΓ hc).symm.toContinuousLinearEquiv :
      WeightedRealHilbert (fun n => 2 * S (cmPhysicalFrequency 1 n)) →L[ℝ] CameronMartinSpace Γ).comp
    ((weightedRealProjectionContinuous (fun n => 2 * S (cmPhysicalFrequency 1 n)) (symmetricModes N)).comp
      ((cmPhysicalChaosEquiv S 1 s Γ hΓ hc).toContinuousLinearEquiv :
        CameronMartinSpace Γ →L[ℝ] WeightedRealHilbert (fun n => 2 * S (cmPhysicalFrequency 1 n))))

theorem QQ_apply (N : ℕ) (h : CameronMartinSpace Γ) :
    QQ S s Γ hΓ hc N h = (cmPhysicalChaosEquiv S 1 s Γ hΓ hc).symm
      (weightedRealProjectionContinuous (fun n => 2 * S (cmPhysicalFrequency 1 n)) (symmetricModes N)
        (cmPhysicalChaosEquiv S 1 s Γ hΓ hc h)) := rfl

theorem QQ_idem (N : ℕ) : (QQ S s Γ hΓ hc N).comp (QQ S s Γ hΓ hc N) = QQ S s Γ hΓ hc N := by
  ext h : 1
  rw [ContinuousLinearMap.comp_apply, QQ_apply, QQ_apply, LinearIsometryEquiv.apply_symm_apply]
  congr 1
  exact congrArg (fun f => f (cmPhysicalChaosEquiv S 1 s Γ hΓ hc h)) (proj_idem _ (symmetricModes N))

theorem QQ_sym (N : ℕ) : (QQ S s Γ hΓ hc N).IsSymmetric := by
  intro h k
  change inner ℝ (QQ S s Γ hΓ hc N h) k = inner ℝ h (QQ S s Γ hΓ hc N k)
  set E := cmPhysicalChaosEquiv S 1 s Γ hΓ hc
  set Pr := weightedRealProjectionContinuous (fun n => 2 * S (cmPhysicalFrequency 1 n)) (symmetricModes N)
  rw [QQ_apply, QQ_apply]
  rw [← E.inner_map_map (E.symm (Pr (E h))) k, ← E.inner_map_map h (E.symm (Pr (E k))),
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  exact proj_sym _ (symmetricModes N) (E h) (E k)

theorem QQ_incl (N : ℕ) (h : CameronMartinSpace Γ) :
    cameronMartinInclusion Γ (QQ S s Γ hΓ hc N h) = PP S s N (cameronMartinInclusion Γ h) := by
  apply cmPhysicalCoefficients_injective S 1 s
  funext n
  rw [PP_coord, ← cmPhysicalChaosEquiv_coefficient S 1 s Γ hΓ hc, ← cmPhysicalChaosEquiv_coefficient S 1 s Γ hΓ hc,
    QQ_apply, LinearIsometryEquiv.apply_symm_apply]
  exact proj_coord _ _ _ n

theorem QQ_strong (h : CameronMartinSpace Γ) : Tendsto (fun N => QQ S s Γ hΓ hc N h) atTop (𝓝 h) := by
  have ht := ((cmPhysicalChaosEquiv S 1 s Γ hΓ hc).symm.continuous.tendsto _).comp
    (weightedRealProjection_strong (cmPhysicalChaosEquiv S 1 s Γ hΓ hc h))
  rw [LinearIsometryEquiv.symm_apply_apply] at ht
  exact ht

theorem norm_sq_inclusion_basis (p : ℤ × Fin 2) :
    ‖cameronMartinInclusion Γ (cmPhysicalChaosBasis S 1 s Γ hΓ hc p)‖ ^ 2 =
      cmPhysicalAmbientWeight S 1 s p.1 / (2 * S (cmPhysicalFrequency 1 p.1)) := by
  classical
  have hE : cmPhysicalChaosEquiv S 1 s Γ hΓ hc (cmPhysicalChaosBasis S 1 s Γ hΓ hc p) =
      weightedRealHilbertBasis (fun n => 2 * S (cmPhysicalFrequency 1 n)) p := by
    change (weightedRealHilbertBasis (fun n => 2 * S (cmPhysicalFrequency 1 n))).repr.symm
      ((cmPhysicalChaosBasis S 1 s Γ hΓ hc).repr (cmPhysicalChaosBasis S 1 s Γ hΓ hc p)) = _
    rw [HilbertBasis.repr_self, HilbertBasis.repr_symm_single]
  have hcoef : ∀ n, cmPhysicalCoefficients S 1 s (cameronMartinInclusion Γ (cmPhysicalChaosBasis S 1 s Γ hΓ hc p)) n =
      (if n = p.1 then Complex.orthonormalBasisOneI p.2 else 0) /
        (Real.sqrt (2 * S (cmPhysicalFrequency 1 n)) : ℂ) := by
    intro n
    rw [← cmPhysicalChaosEquiv_coefficient S 1 s Γ hΓ hc, hE, weightedRealHilbertBasis_apply]
    exact weightedRealBasisVector_apply _ p n
  have hnorm := weightedHilbert_norm_sq (cmPhysicalAmbientWeight S 1 s)
    (show WeightedHilbert (cmPhysicalAmbientWeight S 1 s) from
      cameronMartinInclusion Γ (cmPhysicalChaosBasis S 1 s Γ hΓ hc p))
  change ‖(show WeightedHilbert (cmPhysicalAmbientWeight S 1 s) from
      cameronMartinInclusion Γ (cmPhysicalChaosBasis S 1 s Γ hΓ hc p))‖ ^ 2 = _
  rw [hnorm]
  have hterm : ∀ n, cmPhysicalAmbientWeight S 1 s n *
      ‖(show WeightedHilbert (cmPhysicalAmbientWeight S 1 s) from
        cameronMartinInclusion Γ (cmPhysicalChaosBasis S 1 s Γ hΓ hc p)) n‖ ^ 2 =
      if n = p.1 then cmPhysicalAmbientWeight S 1 s p.1 / (2 * S (cmPhysicalFrequency 1 p.1)) else 0 := by
    intro n
    have h := hcoef n
    change cmPhysicalCoefficients S 1 s (cameronMartinInclusion Γ (cmPhysicalChaosBasis S 1 s Γ hΓ hc p)) n = _ at h
    change cmPhysicalAmbientWeight S 1 s n *
      ‖cmPhysicalCoefficients S 1 s (cameronMartinInclusion Γ (cmPhysicalChaosBasis S 1 s Γ hΓ hc p)) n‖ ^ 2 = _
    rw [h]
    by_cases hn : n = p.1
    · subst hn
      have hpos : 0 < 2 * S (cmPhysicalFrequency 1 p.1) := mul_pos two_pos (hS.out _)
      rw [if_pos rfl, if_pos rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hpos.le,
        (Complex.orthonormalBasisOneI).orthonormal.1 p.2, one_pow]
      field_simp
    · rw [if_neg hn, if_neg hn, zero_div, norm_zero]
      ring
  rw [tsum_congr hterm, tsum_ite_eq]

include hΓ hc in
theorem isHilbertSchmidt_inclusion (hs : (1 : ℝ) / 2 < s) :
    IsHilbertSchmidt (cameronMartinInclusion Γ) := by
  apply isHilbertSchmidt_of_summable (cmPhysicalChaosBasis S 1 s Γ hΓ hc)
  simp_rw [norm_sq_inclusion_basis S s Γ hΓ hc]
  have hg : Summable (fun n : ℤ => cmPhysicalAmbientWeight S 1 s n / (2 * S (cmPhysicalFrequency 1 n))) := by
    apply ((summable_cmPhysicalDecay 1 one_pos s hs).div_const 2).congr
    intro n
    have hpos := hS.out (cmPhysicalFrequency 1 n)
    unfold cmPhysicalAmbientWeight
    field_simp
  have hnn : 0 ≤ fun p : ℤ × Fin 2 =>
      cmPhysicalAmbientWeight S 1 s p.1 / (2 * S (cmPhysicalFrequency 1 p.1)) := fun p =>
    div_nonneg ((cmPhysicalAmbientWeight_pos S 1 s).out p.1).le (mul_pos two_pos (hS.out _)).le
  refine (summable_prod_of_nonneg hnn).mpr ⟨fun n => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hg.mul_left 2

end CM

end NlsGge.Signed.Periodic.HC3Phys



/-! hard-chain3, physical consumer of IN-GAUSSIAN-JACOBIAN, part 2: weight comparisons for the convex reference,
and the transport of the IN-WEIGHTED-BIRKHOFF maps `T`, `T⁻¹`, `K = T − I`, `Kinv = T⁻¹ − I` to the physical carrier
`E = CMPhysicalAmbient S 1 s` and its Cameron--Martin space, with the exact `Φ`/`Φ⁻¹` identification clause. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Signed.Periodic.HC3Phys
open NlsGge.Probability NlsGge.Analysis.RegularizedDeterminant NlsGge.Pilot NlsGge.InfiniteVolume
  NlsGge.ThirdConsultation.PDE NlsGge.Birkhoff NlsGge.GKDefinitionDesign

/-- (copied from static2's `PeriodTransport.rpow_neg_le_of_le`) -/
theorem rpow_neg_le_of_le' (x y c s : ℝ) (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hs : 0 ≤ s) (h : x ≤ c * y) :
    y ^ (-s) ≤ c ^ s * x ^ (-s) := by
  have h1 : y⁻¹ ≤ c * x⁻¹ := by
    have h0 := inv_anti₀ hx h
    rw [mul_inv] at h0
    calc y⁻¹ = c * (c⁻¹ * y⁻¹) := by field_simp
      _ ≤ c * x⁻¹ := by gcongr
  have h2 := Real.rpow_le_rpow (by positivity) h1 hs
  rw [Real.mul_rpow hc.le (by positivity), Real.inv_rpow hx.le, Real.inv_rpow hy.le] at h2
  rw [Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact h2

theorem cmFreq_one (n : ℤ) : cmPhysicalFrequency 1 n = 2 * Real.pi * n := by
  simp [cmPhysicalFrequency]

theorem freq_one (n : ℤ) : freq 1 n = 2 * Real.pi * n := by
  simp [freq]

theorem one_le_four_pi_sq : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by
  nlinarith [Real.pi_gt_three]

section Weights
variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : NlsGge.Signed.IsConvexReference p b σ)
  {s : ℝ} (hs : (1 : ℝ) / 2 < s)
include hp hb hσ hs

/-- `h¹ ↪ E`: `1 + n² ≤ C · S(2πn)(1+(2πn)²)^{-s}`. -/
theorem h1_le_ambient [Fact (∀ ξ, 0 < NlsGge.Signed.evenSeries σ ξ)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, GaussianJacobianProbe.h1Weight n ≤
      C * cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) 1 s n := by
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨C, hC, hCb⟩ := NlsGge.Signed.WeightedAux.poly_le_S (zero_lt_two.trans hp) hb hσ (2 + 2 * s)
  refine ⟨(4 * Real.pi ^ 2) ^ s * C, by positivity, fun n => ?_⟩
  set X : ℝ := 1 + (n : ℝ) ^ 2 with hX
  set Y : ℝ := 1 + cmPhysicalFrequency 1 n ^ 2 with hY
  have hXp : 0 < X := by positivity
  have hYp : 0 < Y := by positivity
  have hYX : Y ≤ 4 * Real.pi ^ 2 * X := by
    rw [hY, hX, cmFreq_one]
    nlinarith [one_le_four_pi_sq, sq_nonneg (n : ℝ)]
  have h1 : Y ^ s ≤ (4 * Real.pi ^ 2) ^ s * X ^ s := by
    rw [← Real.mul_rpow (by positivity) hXp.le]
    exact Real.rpow_le_rpow hYp.le hYX hs0
  have h2 : NlsGge.Composition.jbr (n : ℝ) ^ (2 + 2 * s) = X * X ^ s := by
    rw [NlsGge.Composition.jbr, Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le,
      show (1 / 2 : ℝ) * (2 + 2 * s) = 1 + s by ring, Real.rpow_add hXp, Real.rpow_one]
  have h3 : X * X ^ s ≤ C * NlsGge.Signed.evenSeries σ (cmPhysicalFrequency 1 n) := by
    rw [← h2, cmFreq_one]; exact hCb n
  have hYs : 0 < Y ^ s := Real.rpow_pos_of_pos hYp s
  show X ≤ (4 * Real.pi ^ 2) ^ s * C *
    (NlsGge.Signed.evenSeries σ (cmPhysicalFrequency 1 n) * Y ^ (-s))
  rw [Real.rpow_neg hYp.le, ← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ hYs]
  calc X * Y ^ s ≤ X * ((4 * Real.pi ^ 2) ^ s * X ^ s) := mul_le_mul_of_nonneg_left h1 hXp.le
    _ = (4 * Real.pi ^ 2) ^ s * (X * X ^ s) := by ring
    _ ≤ (4 * Real.pi ^ 2) ^ s * (C * NlsGge.Signed.evenSeries σ (cmPhysicalFrequency 1 n)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- `E ↪ 𝓔_s` -/
theorem eweight_le_ambient [Fact (∀ ξ, 0 < NlsGge.Signed.evenSeries σ ξ)] (n : ℤ) :
    (convexEWeight (zero_lt_two.trans hp) hσ s).toFun (freq 1 n) ≤
      (4 * Real.pi ^ 2) ^ s * cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) 1 s n := by
  have hs0 : 0 ≤ s := by linarith
  have hS := (NlsGge.Signed.IsConvexReference.evenSeries_pos (zero_lt_two.trans hp) hσ)
  show NlsGge.Signed.evenSeries σ (freq 1 n) * (1 + (freq 1 n / (2 * Real.pi)) ^ 2) ^ (-s) ≤
    (4 * Real.pi ^ 2) ^ s * (NlsGge.Signed.evenSeries σ (cmPhysicalFrequency 1 n) *
      (1 + cmPhysicalFrequency 1 n ^ 2) ^ (-s))
  rw [freq_one, cmFreq_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hZ : (1 + (2 * Real.pi * n / (2 * Real.pi)) ^ 2) = 1 + (n : ℝ) ^ 2 := by field_simp
  rw [hZ]
  have hle := rpow_neg_le_of_le' (1 + (2 * Real.pi * n) ^ 2) (1 + (n : ℝ) ^ 2) (4 * Real.pi ^ 2) s
    (by positivity) (by positivity) (by positivity) hs0 (by nlinarith [one_le_four_pi_sq, sq_nonneg (n : ℝ)])
  have hSp := hS (2 * Real.pi * n)
  calc NlsGge.Signed.evenSeries σ (2 * Real.pi * n) * (1 + (n : ℝ) ^ 2) ^ (-s)
      ≤ NlsGge.Signed.evenSeries σ (2 * Real.pi * n) *
          ((4 * Real.pi ^ 2) ^ s * (1 + (2 * Real.pi * n) ^ 2) ^ (-s)) :=
        mul_le_mul_of_nonneg_left hle hSp.le
    _ = _ := by ring

/-- `𝓔_s ↪ E` -/
theorem ambient_le_eweight [Fact (∀ ξ, 0 < NlsGge.Signed.evenSeries σ ξ)] (n : ℤ) :
    cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) 1 s n ≤
      1 * (convexEWeight (zero_lt_two.trans hp) hσ s).toFun (freq 1 n) := by
  have hs0 : 0 ≤ s := by linarith
  have hS := (NlsGge.Signed.IsConvexReference.evenSeries_pos (zero_lt_two.trans hp) hσ)
  show NlsGge.Signed.evenSeries σ (cmPhysicalFrequency 1 n) * (1 + cmPhysicalFrequency 1 n ^ 2) ^ (-s) ≤
    1 * (NlsGge.Signed.evenSeries σ (freq 1 n) * (1 + (freq 1 n / (2 * Real.pi)) ^ 2) ^ (-s))
  rw [freq_one, cmFreq_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hZ : (1 + (2 * Real.pi * n / (2 * Real.pi)) ^ 2) = 1 + (n : ℝ) ^ 2 := by field_simp
  rw [hZ]
  have hle := rpow_neg_le_of_le' (1 + (n : ℝ) ^ 2) (1 + (2 * Real.pi * n) ^ 2) 1 s
    (by positivity) (by positivity) one_pos hs0 (by nlinarith [one_le_four_pi_sq, sq_nonneg (n : ℝ)])
  rw [Real.one_rpow, one_mul] at hle
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left hle (hS _).le

end Weights

section Casts
variable (w : ℤ → ℝ) [Fact (∀ n, 0 < w n)]

/-- identity `WeightedRealHilbert w → WeightedHilbert w` as a real CLM -/
def toC : WeightedRealHilbert w →L[ℝ] WeightedHilbert w :=
  LinearMap.mkContinuous
    { toFun := fun x => (show WeightedHilbert w from x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun x => le_of_eq (by rw [one_mul]; rfl))

/-- identity `WeightedHilbert w → WeightedRealHilbert w` as a real CLM -/
def ofC : WeightedHilbert w →L[ℝ] WeightedRealHilbert w :=
  LinearMap.mkContinuous
    { toFun := fun x => (show WeightedRealHilbert w from x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun x => le_of_eq (by rw [one_mul]; rfl))

theorem toC_coord (x : WeightedRealHilbert w) (n : ℤ) :
    (toC w x : ℤ → ℂ) n = (show WeightedHilbert w from x) n := rfl

theorem ofC_coord (x : WeightedHilbert w) (n : ℤ) :
    (show WeightedHilbert w from ofC w x) n = (x : ℤ → ℂ) n := rfl

end Casts

section Transport
variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : NlsGge.Signed.IsConvexReference p b σ)
  {s : ℝ} (hs : (1 : ℝ) / 2 < s) (hsU : s < 1 - 1 / p)
  [Fact (∀ ξ, 0 < NlsGge.Signed.evenSeries σ ξ)]
include hp hb hσ hs

/-- `Θ : E → 𝓔_s` (coordinates preserved) -/
def Θ : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s →L[ℝ]
    WeightedCircle (convexEWeight (zero_lt_two.trans hp) hσ s) 1 :=
  (toC _).comp (weightedRealComparisonContinuous (cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) 1 s)
    (fun n => (convexEWeight (zero_lt_two.trans hp) hσ s).toFun (freq 1 n)) ((4 * Real.pi ^ 2) ^ s)
    (by positivity) (eweight_le_ambient hp hb hσ hs))

/-- `Θ' : 𝓔_s → E` (coordinates preserved) -/
def Θ' : WeightedCircle (convexEWeight (zero_lt_two.trans hp) hσ s) 1 →L[ℝ]
    CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s :=
  letI : Fact (∀ n : ℤ, 0 < (convexEWeight (zero_lt_two.trans hp) hσ s).toFun (freq 1 n)) :=
    ⟨fun n => (convexEWeight (zero_lt_two.trans hp) hσ s).pos _⟩
  (weightedRealComparisonContinuous (fun n => (convexEWeight (zero_lt_two.trans hp) hσ s).toFun (freq 1 n))
    (cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) 1 s) 1 zero_le_one
    (ambient_le_eweight hp hb hσ hs)).comp (ofC _)

theorem Θ_coord (x : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) (n : ℤ) :
    (Θ hp hb hσ hs x : ℤ → ℂ) n = cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s x n := rfl

theorem Θ'_coord (y : WeightedCircle (convexEWeight (zero_lt_two.trans hp) hσ s) 1) (n : ℤ) :
    cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s (Θ' hp hb hσ hs y) n = (y : ℤ → ℂ) n := rfl

theorem Θ_Θ' (y : WeightedCircle (convexEWeight (zero_lt_two.trans hp) hσ s) 1) :
    Θ hp hb hσ hs (Θ' hp hb hσ hs y) = y := by
  apply Subtype.ext; funext n; rfl

theorem Θ'_Θ (x : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) :
    Θ' hp hb hσ hs (Θ hp hb hσ hs x) = x := by
  apply cmPhysicalCoefficients_injective; funext n
  rw [Θ'_coord hp hb hσ hs, Θ_coord hp hb hσ hs]

/-- coefficient sequences of the carrier are in `h⁰` -/
theorem coeff_mem_zero (x : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s) :
    cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s x ∈ seqSobolev38 0 := by
  obtain ⟨C, hC, hCb⟩ := h1_le_ambient hp hb hσ hs
  let y := weightedRealComparisonContinuous (cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) 1 s)
    GaussianJacobianProbe.h1Weight C hC hCb x
  have hsum := (weightedHilbert_hasSum GaussianJacobianProbe.h1Weight (show WeightedHilbert _ from y)).summable
  have hsum' : Summable (fun n => ‖cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s x n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hsum
    change ‖cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s x n‖ ^ 2 ≤
      GaussianJacobianProbe.h1Weight n * ‖cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s x n‖ ^ 2
    have h1 : (1 : ℝ) ≤ GaussianJacobianProbe.h1Weight n := by
      unfold GaussianJacobianProbe.h1Weight; nlinarith [sq_nonneg (n : ℝ)]
    nlinarith [sq_nonneg ‖cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s x n‖]
  rw [mem_seqSobolev38_zero_iff]
  refine memℓp_gen ?_
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum'

end Transport

section TK
variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : NlsGge.Signed.IsConvexReference p b σ)
  {s : ℝ} (hs : (1 : ℝ) / 2 < s) (hsU : s < 1 - 1 / p)
  [Fact (∀ ξ, 0 < NlsGge.Signed.evenSeries σ ξ)]
  (Γ : Measure (CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s)) [IsGaussian Γ]
  (hΓ : Γ.map (cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s) =
    NlsGge.Measure.countableComplexGaussian (fun n => NlsGge.Signed.evenSeries σ (cmPhysicalFrequency 1 n)))
  (hc : ∀ Λ : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)
include hp hb hσ hs hsU hΓ hc

/-- Part 2 main result: the SAME `Φ` as a homeomorphism of the physical carrier, with analytic
Cameron--Martin-valued corrections. -/
theorem exists_T_K :
    ∃ T : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s ≃ₜ
        CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s,
      (∀ x, ∃ u : NlsGge.Pilot.PhysicalL2,
        NlsGge.Birkhoff.fourierSeq38 u = cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s x ∧
        cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s (T x) =
          (physicalBirkhoff u : ℤ → ℂ) ∧
        cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) 1 s (T.symm x) =
          NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff
            (NlsGge.Pilot.reflectedFourierL2 u))) ∧
      ∃ K Kinv : CMPhysicalAmbient (NlsGge.Signed.evenSeries σ) 1 s → CameronMartinSpace Γ,
        (∀ x, T x = x + cameronMartinInclusion Γ (K x)) ∧
        (∀ x, T.symm x = x + cameronMartinInclusion Γ (Kinv x)) ∧
        AnalyticOnNhd ℝ K Set.univ ∧ AnalyticOnNhd ℝ Kinv Set.univ := by
  obtain ⟨⟨T, Tinv, hTc, hTinvc, hTa, hTinva, hl, hr⟩, ⟨K, Kinv, hKc, hKinvc, hKa, hKinva⟩,
    ⟨J0, hJ0⟩, -, -⟩ := weighted_birkhoff_smoothing hp hb hσ hs hsU
  set S := NlsGge.Signed.evenSeries σ with hSdef
  -- the CM coordinate chain `𝓔_{s-1} → CM(Γ)`
  letI : Fact (∀ n : ℤ, 0 < (convexCMWeight (zero_lt_two.trans hp) hσ).toFun (freq 1 n)) :=
    ⟨fun n => (convexCMWeight (zero_lt_two.trans hp) hσ).pos _⟩
  let ρ : WeightedCircle (convexCMWeight (zero_lt_two.trans hp) hσ) 1 →L[ℝ]
      WeightedRealHilbert (fun n => 2 * S (cmPhysicalFrequency 1 n)) :=
    (weightedRealComparisonContinuous (fun n => (convexCMWeight (zero_lt_two.trans hp) hσ).toFun (freq 1 n))
      (fun n => 2 * S (cmPhysicalFrequency 1 n)) 1 zero_le_one
      (fun n => le_of_eq (by rw [one_mul]; rfl))).comp (ofC _)
  let Λ : WeightedCircle (convexEWeight (zero_lt_two.trans hp) hσ (s - 1)) 1 →L[ℝ] CameronMartinSpace Γ :=
    (((cmPhysicalChaosEquiv S 1 s Γ hΓ hc).symm.toContinuousLinearEquiv :
      WeightedRealHilbert (fun n => 2 * S (cmPhysicalFrequency 1 n)) →L[ℝ] CameronMartinSpace Γ).comp ρ).comp J0
  have hΛ : ∀ y n, cmPhysicalCoefficients S 1 s (cameronMartinInclusion Γ (Λ y)) n = (y : ℤ → ℂ) n := by
    intro y n
    rw [← cmPhysicalChaosEquiv_coefficient S 1 s Γ hΓ hc]
    change (show WeightedHilbert (fun n => 2 * S (cmPhysicalFrequency 1 n)) from
      (cmPhysicalChaosEquiv S 1 s Γ hΓ hc) ((cmPhysicalChaosEquiv S 1 s Γ hΓ hc).symm (ρ (J0 y)))) n = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hJ0 y n
  have hTcont : Continuous T := continuousOn_univ.mp hTa.continuousOn
  have hTinvcont : Continuous Tinv := continuousOn_univ.mp hTinva.continuousOn
  let Θ0 := Θ hp hb hσ hs
  let Θ1 := Θ' hp hb hσ hs
  let Tm : CMPhysicalAmbient S 1 s ≃ₜ CMPhysicalAmbient S 1 s :=
    { toFun := fun x => Θ1 (T (Θ0 x))
      invFun := fun x => Θ1 (Tinv (Θ0 x))
      left_inv := fun x => by
        simp only [Θ0, Θ1, Θ_Θ', hl (Θ hp hb hσ hs x), Θ'_Θ]
      right_inv := fun x => by
        simp only [Θ0, Θ1, Θ_Θ', hr (Θ hp hb hσ hs x), Θ'_Θ]
      continuous_toFun := Θ1.continuous.comp (hTcont.comp Θ0.continuous)
      continuous_invFun := Θ1.continuous.comp (hTinvcont.comp Θ0.continuous) }
  refine ⟨Tm, fun x => ?_, fun x => Λ (K (Θ0 x)), fun x => Λ (Kinv (Θ0 x)), fun x => ?_, fun x => ?_,
    fun x _ => (Λ.analyticAt _).comp ((hKa (Θ0 x) trivial).comp (Θ0.analyticAt x)),
    fun x _ => (Λ.analyticAt _).comp ((hKinva (Θ0 x) trivial).comp (Θ0.analyticAt x))⟩
  · have hx := coeff_mem_zero hp hb hσ hs x
    refine ⟨physInv38 _ hx, fourierSeq38_physInv38 _ hx, ?_, ?_⟩
    · funext n
      change cmPhysicalCoefficients S 1 s (Θ1 (T (Θ0 x))) n = _
      rw [Θ'_coord, hTc]
      have h0 : ((Θ0 x : WeightedCircle (convexEWeight (zero_lt_two.trans hp) hσ s) 1) : ℤ → ℂ) =
          fourierSeq38 (physInv38 _ hx) := by
        rw [fourierSeq38_physInv38]; funext m; rfl
      rw [h0, actualT38_fourierSeq38]
      rfl
    · funext n
      change cmPhysicalCoefficients S 1 s (Θ1 (Tinv (Θ0 x))) n = _
      rw [Θ'_coord, hTinvc]
      have h0 : ((Θ0 x : WeightedCircle (convexEWeight (zero_lt_two.trans hp) hσ s) 1) : ℤ → ℂ) =
          cmPhysicalCoefficients S 1 s x := by funext m; rfl
      rw [h0, actualTinv38_of_mem _ hx]
      have h1 : seqToLp38 (cmPhysicalCoefficients S 1 s x) hx =
          reflectedFourierL2 (physInv38 (cmPhysicalCoefficients S 1 s x) hx) := by
        unfold physInv38
        rw [LinearIsometryEquiv.apply_symm_apply]
      rw [h1]
      rfl
  · apply cmPhysicalCoefficients_injective
    funext n
    change cmPhysicalCoefficients S 1 s (Θ1 (T (Θ0 x))) n =
      cmPhysicalCoefficients S 1 s x n + cmPhysicalCoefficients S 1 s (cameronMartinInclusion Γ (Λ (K (Θ0 x)))) n
    rw [hΛ, Θ'_coord, hTc, hKc]
    change _ = (Θ0 x : ℤ → ℂ) n + _
    ring
  · apply cmPhysicalCoefficients_injective
    funext n
    change cmPhysicalCoefficients S 1 s (Θ1 (Tinv (Θ0 x))) n =
      cmPhysicalCoefficients S 1 s x n + cmPhysicalCoefficients S 1 s (cameronMartinInclusion Γ (Λ (Kinv (Θ0 x)))) n
    rw [hΛ, Θ'_coord, hTinvc, hKinvc]
    change _ = (Θ0 x : ℤ → ℂ) n + _
    ring

end TK

end NlsGge.Signed.Periodic.HC3Phys



/-! hard-chain3, physical consumer, part 3: the IN-BIRKHOFF statement (verbatim from
-/
section INB
open MeasureTheory NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.Sobolev38 NlsGge.Birkhoff
open NlsGge.Signed.Periodic NlsGge.ThirdConsultation
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.SpectralFoundations
open NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic

/-- the exact approved IN-BIRKHOFF statement, as a Prop -/
def INBirkhoffStatement : Prop :=
    -- one map Φ : L² → ℓ², a bijection with inverse Φ⁻¹ (order m = 0)
    (Function.LeftInverse physicalInverseBirkhoff physicalBirkhoff ∧
      Function.RightInverse physicalInverseBirkhoff physicalBirkhoff) ∧
    -- for every m ≥ 0: the restriction H^m → h^m is a real-analytic bijection with real-analytic
    -- inverse, and both restrictions are restrictions of the same Φ, Φ⁻¹ (orders agree)
    (∀ m : ℕ,
      AnalyticOnNhd ℝ (birkhoffSobolev m) Set.univ ∧
      AnalyticOnNhd ℝ (inverseBirkhoffSobolev m) Set.univ ∧
      Function.LeftInverse (inverseBirkhoffSobolev m) (birkhoffSobolev m) ∧
      Function.RightInverse (inverseBirkhoffSobolev m) (birkhoffSobolev m) ∧
      (∀ u : PhysicalSobolev38 (m : ℝ),
        sequenceSobolevEmbed m (birkhoffSobolev m u) =
          physicalBirkhoff (physicalSobolevEmbed m u)) ∧
      (∀ z : SobolevCarrier38 (m : ℝ),
        physicalSobolevEmbed m (inverseBirkhoffSobolev m z) =
          physicalInverseBirkhoff (sequenceSobolevEmbed m z))) ∧
    -- canonical: the real derivative preserves the symplectic form ω(ξ, η) = Im ⟪ξ, η⟫
    -- (the same convention on L² and ℓ²; Fourier/Parseval maps one to the other)
    (∀ u ξ η : PhysicalL2,
      (inner ℂ (fderiv ℝ physicalBirkhoff u ξ) (fderiv ℝ physicalBirkhoff u η)).im =
        (inner ℂ ξ η).im) ∧
    -- d₀Φ is the reflected signed Fourier map: (d₀Φ ξ)_n = -ξ̂(-n)
    (∀ (ξ : PhysicalL2) (n : ℤ),
      fderiv ℝ physicalBirkhoff 0 ξ n = -physicalFourier (ξ : PhysicalCircle → ℂ) (-n)) ∧
    -- Q₂ ∘ Φ⁻¹ depends only on (|z_n|²)_n (on h¹, where Q₂ is defined)
    (∀ z z' : SobolevCarrier38 ((1 : ℕ) : ℝ),
      (∀ n : ℤ, ‖sequenceSobolevEmbed 1 z n‖ = ‖sequenceSobolevEmbed 1 z' n‖) →
        nlsHamiltonian (inverseBirkhoffSobolev 1 z) = nlsHamiltonian (inverseBirkhoffSobolev 1 z')) ∧
    -- the mass is ∑ |z_n|²
    (∀ u : PhysicalL2,
      HasSum (fun n : ℤ => ‖physicalBirkhoff u n‖ ^ 2) (‖u‖ ^ 2)) ∧
    -- action normalization I_n = |Φ(u)_n|² (DEF-SPECTRAL-CONVENTION; consumed by IN-SPECTRAL-TRACE)
    (∀ (u : PhysicalL2) (n : ℤ),
      ‖physicalBirkhoff u n‖ ^ 2 = actualGapActionAllE02_38 u n) ∧
    -- a finitely supported sequence has a smooth finite-gap inverse image
    (∀ z : lp (fun _ : ℤ => ℂ) 2, (Function.support (z : ℤ → ℂ)).Finite →
      KO.SmoothPhysical (physicalInverseBirkhoff z) ∧ finiteGap (physicalInverseBirkhoff z)) 

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe
end INB

section PhysMain
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Signed.Periodic
open NlsGge.Probability NlsGge.Analysis.RegularizedDeterminant
open GaussianJacobianProbe NlsGge.GKDefinitionDesign

/-- The period-one physical Gaussian-Jacobian bridge (`gaussian_jacobian_bridge_physical`), with NO hypothesis. -/
theorem physicalJacobianBridgeOne_holds : PhysicalJacobianBridgeOne := by
  intro p b hp hb σ hσ s hs hsUpper Γ _ hΓ hG
  haveI hF : Fact (∀ ξ, 0 < NlsGge.Signed.evenSeries σ ξ) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos (by linarith) hσ⟩
  letI : IsGaussian Γ := hG
  have hc := (physicalFourierGaussian_isGaussian_centered (NlsGge.Signed.evenSeries σ) 1 s Γ hΓ one_pos hs).2
  haveI := HC3Phys.isOpenPosMeasure (NlsGge.Signed.evenSeries σ) s hs Γ hΓ
  obtain ⟨C, hC, hCb⟩ := HC3Phys.h1_le_ambient hp hb hσ hs
  obtain ⟨T, hident, K, Kinv, hT, hTinv, hK, hKinv⟩ := HC3Phys.exists_T_K hp hb hσ hs hsUpper Γ hΓ hc
  have hcoef := HC3Phys.eMap_coefficients (NlsGge.Signed.evenSeries σ) s C hC hCb
  obtain ⟨-, D, hDt, hD, hDc, hinv, d, hLD, hmap, hpos, hint, hone, hconv⟩ :=
    gaussian_jacobian_bridge (HC3Phys.eMap (NlsGge.Signed.evenSeries σ) s C hC hCb)
      (HC3Phys.eMap_injective (NlsGge.Signed.evenSeries σ) s C hC hCb)
      (fun n => NlsGge.Signed.evenSeries σ (cmPhysicalFrequency 1 n)) (fun n => hF.out _) Γ
      (by rw [hcoef]; exact hΓ)
      (fun h => by
        rw [hcoef]
        exact ⟨(physicalFourierGaussian_cm_norm (NlsGge.Signed.evenSeries σ) 1 s Γ hΓ hc h).1,
          (physicalFourierGaussian_cm_norm (NlsGge.Signed.evenSeries σ) 1 s Γ hΓ hc h).2.1⟩)
      (HC3Phys.isHilbertSchmidt_inclusion (NlsGge.Signed.evenSeries σ) s Γ hΓ hc hs)
      (HC3Phys.PP (NlsGge.Signed.evenSeries σ) s) (fun N => HC3Phys.proj_idem _ _)
      (fun N => HC3Phys.proj_sym _ _)
      (fun N x n => by rw [hcoef]; exact HC3Phys.PP_coord _ _ N x n)
      (HC3Phys.PP_strong _ _)
      (HC3Phys.QQ (NlsGge.Signed.evenSeries σ) s Γ hΓ hc)
      (HC3Phys.QQ_idem (NlsGge.Signed.evenSeries σ) s Γ hΓ hc)
      (HC3Phys.QQ_sym (NlsGge.Signed.evenSeries σ) s Γ hΓ hc)
      (HC3Phys.QQ_incl (NlsGge.Signed.evenSeries σ) s Γ hΓ hc)
      (HC3Phys.QQ_strong (NlsGge.Signed.evenSeries σ) s Γ hΓ hc)
      T K Kinv hT hTinv hK hKinv
  rw [hcoef] at hconv
  exact ⟨T, hident, K, Kinv, hT, hTinv, hK, hKinv, D, hDt, hD, hDc, hinv, d, hLD, hmap, hpos, hint, hone, hconv⟩

/-- The coordinator-requested conditional form.  The antecedent is NOT used by the proof. -/
theorem gaussian_jacobian_bridge_physical_of_INBirkhoff
    (_hIN : NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe.INBirkhoffStatement) :
    PhysicalJacobianBridgeOne :=
  physicalJacobianBridgeOne_holds

end NlsGge.Signed.Periodic
end PhysMain

