import NlsGge.Probability.CameronMartin
import NlsGge.Measure.CountableGaussian
import NlsGge.Sobolev.RawCoordinateEvaluation
import NlsGge.Measure.CountableSupport
import NlsGge.Sobolev.PhysicalProjection
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Restrict

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open scoped ENNReal NNReal

noncomputable section
namespace NlsGge.Probability

/-- Physical frequencies, retaining every integer index including zero. -/
def cmPhysicalFrequency (L : ℝ) (n : ℤ) : ℝ := 2 * Real.pi * n / L

/-- The physical weighted Hilbert topology of DEF-GAUSSIAN. -/
def cmPhysicalAmbientWeight (S : ℝ → ℝ) (L s : ℝ) (n : ℤ) : ℝ :=
  S (cmPhysicalFrequency L n) * (1 + cmPhysicalFrequency L n ^ 2) ^ (-s)

instance cmPhysicalAmbientWeight_pos (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)]
    (L s : ℝ) : Fact (∀ n, 0 < cmPhysicalAmbientWeight S L s n) :=
  ⟨fun n => mul_pos (hS.out _) (Real.rpow_pos_of_pos (by positivity) _)⟩

/-- The real Hilbert space in physical orthonormal Fourier coefficients. -/
abbrev CMPhysicalAmbient (S : ℝ → ℝ) (L s : ℝ) :=
  NlsGge.Pilot.WeightedRealHilbert (cmPhysicalAmbientWeight S L s)

instance (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) :
    NormedSpace ℝ (CMPhysicalAmbient S L s) :=
  by
    letI : NormedSpace ℂ (CMPhysicalAmbient S L s) :=
      NlsGge.Pilot.weightedHilbertNormedSpace (cmPhysicalAmbientWeight S L s)
    exact NormedSpace.restrictScalars ℝ ℂ _

instance (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) :
    MeasurableSpace (CMPhysicalAmbient S L s) := borel _

instance (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) :
    BorelSpace (CMPhysicalAmbient S L s) := ⟨rfl⟩

/-- Orthonormal physical Fourier coefficients; this is an injective genuine sequence carrier. -/
def cmPhysicalCoefficients (S : ℝ → ℝ) (L s : ℝ)
    (x : CMPhysicalAmbient S L s) : ℤ → ℂ :=
  (show NlsGge.Pilot.WeightedHilbert (cmPhysicalAmbientWeight S L s) from x)

/-- Extended squared real CM norm, defined before any finiteness or real conversion. -/
def cmPhysicalEnergy (S : ℝ → ℝ) (L : ℝ) (z : ℤ → ℂ) : ℝ≥0∞ :=
  2 * NlsGge.Measure.sequenceEnergy (fun n => S (cmPhysicalFrequency L n)) z

theorem continuous_cmPhysicalCoefficients (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)]
    (L s : ℝ) : Continuous (cmPhysicalCoefficients S L s) := by
  apply continuous_pi
  intro n
  have heq : (fun x : CMPhysicalAmbient S L s => cmPhysicalCoefficients S L s x n) =
      NlsGge.Pilot.rawCoordinateCLM (cmPhysicalAmbientWeight S L s) n :=
    funext fun x => (NlsGge.Pilot.rawCoordinateCLM_apply _ n x).symm
  rw [heq]
  exact ContinuousLinearMap.continuous _

theorem cmPhysicalCoefficients_injective (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)]
    (L s : ℝ) : Function.Injective (cmPhysicalCoefficients S L s) := by
  intro x y h
  exact Subtype.ext h

theorem measurableEmbedding_cmPhysicalCoefficients (S : ℝ → ℝ)
    [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) :
    MeasurableEmbedding (cmPhysicalCoefficients S L s) :=
  (continuous_cmPhysicalCoefficients S L s).measurableEmbedding
    (cmPhysicalCoefficients_injective S L s)

theorem summable_cmPhysicalDecay (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) :
    Summable (fun n : ℤ => (1 + cmPhysicalFrequency L n ^ 2) ^ (-s)) := by
  let a : ℝ := 2 * Real.pi / L
  have ha : 0 < a := by dsimp only [a]; positivity
  have hbase := (Real.summable_abs_int_rpow (by linarith : 1 < 2 * s)).mul_left
    (a ^ (-2 * s))
  apply hbase.of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with n hn
  have hn0 : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hfreq : cmPhysicalFrequency L n = a * (n : ℝ) := by
    dsimp only [cmPhysicalFrequency, a]; ring
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  calc
    (1 + cmPhysicalFrequency L n ^ 2) ^ (-s) ≤
        ((a * |(n : ℝ)|) ^ 2) ^ (-s) := by
      apply Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (mul_pos ha hn0))
      · rw [hfreq, mul_pow, mul_pow, sq_abs]; linarith
      · linarith
    _ = a ^ (-2 * s) * |(n : ℝ)| ^ (-(2 * s)) := by
      rw [← Real.rpow_natCast_mul (mul_pos ha hn0).le,
        Real.mul_rpow ha.le hn0.le]
      simp only [Nat.cast_ofNat, mul_neg, neg_mul]

theorem cmPhysicalCoefficients_range (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)]
    (L s : ℝ) :
    Set.range (cmPhysicalCoefficients S L s) =
      {z : ℤ → ℂ | Summable (fun n => cmPhysicalAmbientWeight S L s n * ‖z n‖ ^ 2)} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact (NlsGge.Pilot.weightedHilbert_hasSum (cmPhysicalAmbientWeight S L s) x).summable
  · intro hz
    exact ⟨⟨z, (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _
      (fun n => (cmPhysicalAmbientWeight_pos S L s).out n |>.le) z).mpr hz⟩, rfl⟩

theorem ae_cmPhysicalCoefficients_range (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)]
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : (1 : ℝ) / 2 < s) :
    ∀ᵐ z ∂NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)),
      z ∈ Set.range (cmPhysicalCoefficients S L s) := by
  rw [cmPhysicalCoefficients_range]
  apply NlsGge.Measure.ae_sequenceSummable
    (fun n => S (cmPhysicalFrequency L n)) (cmPhysicalAmbientWeight S L s)
    (fun n => hS.out _) (fun n => (cmPhysicalAmbientWeight_pos S L s).out n |>.le)
  apply (summable_cmPhysicalDecay L hL s hs).congr
  intro n
  dsimp only [cmPhysicalAmbientWeight]
  exact (mul_div_cancel_left₀ _ (hS.out _).ne').symm

/-- Unique norm-Borel probability lift of the full independent physical coefficient law. -/
theorem physicalFourierGaussian_existsUnique_lift
    (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)]
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : (1 : ℝ) / 2 < s) :
    ∃! Γ : Measure (CMPhysicalAmbient S L s), IsProbabilityMeasure Γ ∧
      Γ.map (cmPhysicalCoefficients S L s) =
        NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)) := by
  let μ := NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n))
  let f := cmPhysicalCoefficients S L s
  have hf := measurableEmbedding_cmPhysicalCoefficients S L s
  have hmap : (μ.comap f).map f = μ := by
    rw [hf.map_comap, Measure.restrict_eq_self_of_ae_mem]
    exact ae_cmPhysicalCoefficients_range S L hL s hs
  refine ⟨μ.comap f, ⟨?_, hmap⟩, ?_⟩
  · constructor
    have hu := congrArg (fun ν => ν Set.univ) hmap
    rw [Measure.map_apply (show Measurable f from hf.measurable) MeasurableSet.univ] at hu
    simpa only [Set.preimage_univ, measure_univ] using hu
  · intro ν hν
    exact hf.map_injective (hν.2.trans hmap.symm)


section LawProperties
variable (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    (Γ : Measure (CMPhysicalAmbient S L s)) [IsProbabilityMeasure Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)))

include hΓ

omit [IsProbabilityMeasure Γ] in
theorem physicalFourierGaussian_map_coordinate (n : ℤ) :
    Γ.map (fun x => cmPhysicalCoefficients S L s x n) =
      NlsGge.Measure.complexGaussian (S (cmPhysicalFrequency L n)) := by
  rw [← NlsGge.Measure.countableComplexGaussian_map_eval
    (fun n => S (cmPhysicalFrequency L n)) n, ← hΓ,
    Measure.map_map (measurable_pi_apply n) (continuous_cmPhysicalCoefficients S L s).measurable]
  rfl

theorem physicalFourierGaussian_iIndepFun :
    iIndepFun (fun n x => cmPhysicalCoefficients S L s x n) Γ := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun n x => cmPhysicalCoefficients S L s x n)
    (fun n => (measurable_pi_apply n).comp (continuous_cmPhysicalCoefficients S L s).measurable)).mpr
  simp_rw [physicalFourierGaussian_map_coordinate S L s Γ hΓ]
  exact hΓ

omit [IsProbabilityMeasure Γ] in
theorem physicalFourierGaussian_integrable_norm_sq (hL : 0 < L)
    (hs : (1 : ℝ) / 2 < s) : Integrable (fun x => ‖x‖ ^ 2) Γ := by
  have hw : ∀ n, 0 ≤ cmPhysicalAmbientWeight S L s n :=
    fun n => (cmPhysicalAmbientWeight_pos S L s).out n |>.le
  have hsum : Summable (fun n => cmPhysicalAmbientWeight S L s n /
      S (cmPhysicalFrequency L n)) := by
    apply (summable_cmPhysicalDecay L hL s hs).congr
    intro n
    exact (mul_div_cancel_left₀ _ (hS.out _).ne').symm
  have hi := NlsGge.Measure.integrable_sequenceEnergy_toReal
    (fun n => S (cmPhysicalFrequency L n)) (cmPhysicalAmbientWeight S L s)
    (fun n => hS.out _) hw hsum
  rw [← hΓ] at hi
  have hic := hi.comp_measurable (continuous_cmPhysicalCoefficients S L s).measurable
  convert hic using 1
  funext x
  dsimp only [Function.comp_def, NlsGge.Measure.sequenceEnergy, cmPhysicalCoefficients]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hw n) (sq_nonneg _))
    (NlsGge.Pilot.weightedHilbert_hasSum (cmPhysicalAmbientWeight S L s) x).summable,
    ENNReal.toReal_ofReal (tsum_nonneg (fun n => mul_nonneg (hw n) (sq_nonneg _)))]
  exact NlsGge.Pilot.weightedHilbert_norm_sq (cmPhysicalAmbientWeight S L s) x

end LawProperties

/-- Inject one complex Fourier mode into the genuine physical weighted Hilbert space. -/
def cmPhysicalMode (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ) (n : ℤ) :
    ℂ →L[ℝ] CMPhysicalAmbient S L s := by
  let w := cmPhysicalAmbientWeight S L s
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact (((NlsGge.Pilot.weightedIsometry w).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 n).comp
      ((Real.sqrt (w n) : ℂ) • ContinuousLinearMap.id ℂ ℂ))).restrictScalars ℝ

theorem cmPhysicalMode_coefficient (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)]
    (L s : ℝ) (n m : ℤ) (z : ℂ) :
    cmPhysicalCoefficients S L s (cmPhysicalMode S L s n z) m =
      if m = n then z else 0 := by
  change (lp.single (E := fun _ : ℤ => ℂ) 2 n
      ((Real.sqrt (cmPhysicalAmbientWeight S L s n) : ℂ) * z)) m /
    (Real.sqrt (cmPhysicalAmbientWeight S L s m) : ℂ) = _
  by_cases h : m = n
  · subst m
    simp only [lp.coeFn_single, Pi.single_eq_same, ite_true]
    exact mul_div_cancel_left₀ z (NlsGge.Pilot.weightSqrt_ne_zero _ n)
  · simp [h]

theorem cmPhysicalProjection_eq_sum (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)]
    (L s : ℝ) (A : Finset ℤ) (x : CMPhysicalAmbient S L s) :
    NlsGge.Pilot.weightedRealProjectionContinuous (cmPhysicalAmbientWeight S L s) A x =
      ∑ n ∈ A, cmPhysicalMode S L s n (cmPhysicalCoefficients S L s x n) := by
  classical
  apply (cmPhysicalCoefficients_injective S L s)
  funext m
  rw [show cmPhysicalCoefficients S L s
      (∑ n ∈ A, cmPhysicalMode S L s n (cmPhysicalCoefficients S L s x n)) m =
      ∑ n ∈ A, cmPhysicalCoefficients S L s
        (cmPhysicalMode S L s n (cmPhysicalCoefficients S L s x n)) m from
    by simpa only [NlsGge.Pilot.rawCoordinateCLM_apply, cmPhysicalCoefficients] using
      map_sum (NlsGge.Pilot.rawCoordinateCLM (cmPhysicalAmbientWeight S L s) m)
        (fun n => cmPhysicalMode S L s n (cmPhysicalCoefficients S L s x n)) A]
  rw [show cmPhysicalCoefficients S L s
    (NlsGge.Pilot.weightedRealProjectionContinuous (cmPhysicalAmbientWeight S L s) A x) m =
    (if m ∈ A then cmPhysicalCoefficients S L s x m else 0) from
      NlsGge.Pilot.weightedRealProjection_apply _ A x m]
  simp only [cmPhysicalMode_coefficient]
  exact (Finset.sum_ite_eq A m _).symm


section FiniteGaussian
variable (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    (Γ : Measure (CMPhysicalAmbient S L s)) [IsProbabilityMeasure Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)))

include hΓ

omit [IsProbabilityMeasure Γ] in
theorem physicalFourierGaussian_hasGaussianLaw_coordinate (n : ℤ) :
    HasGaussianLaw (fun x => cmPhysicalCoefficients S L s x n) Γ := by
  refine ⟨((measurable_pi_apply n).comp
    (continuous_cmPhysicalCoefficients S L s).measurable).aemeasurable, ?_⟩
  rw [physicalFourierGaussian_map_coordinate S L s Γ hΓ n]
  exact NlsGge.Measure.isGaussian_complexGaussian _

theorem physicalFourierGaussian_hasGaussianLaw_projection (A : Finset ℤ)
    (Λ : CMPhysicalAmbient S L s →L[ℝ] ℝ) :
    HasGaussianLaw (fun x => Λ (NlsGge.Pilot.weightedRealProjectionContinuous
      (cmPhysicalAmbientWeight S L s) A x)) Γ := by
  classical
  let I := {n : ℤ // n ∈ A}
  let X : I → CMPhysicalAmbient S L s → ℝ :=
    fun n x => Λ (cmPhysicalMode S L s n.1 (cmPhysicalCoefficients S L s x n.1))
  have hi := (physicalFourierGaussian_iIndepFun S L s Γ hΓ).precomp
    (show Function.Injective (fun i : I => i.1) from Subtype.val_injective)
  have hiX : iIndepFun X Γ :=
    hi.comp (fun n z => Λ (cmPhysicalMode S L s n.1 z)) (by intro n; fun_prop)
  have hg : ∀ n : I, HasGaussianLaw (X n) Γ := fun n =>
    (physicalFourierGaussian_hasGaussianLaw_coordinate S L s Γ hΓ n.1).map_of_measurable
      (Λ.comp (cmPhysicalMode S L s n.1)) (by fun_prop)
  have hsum := iIndepFun.hasGaussianLaw_fun_sum hg hiX
  convert hsum using 1
  funext x
  rw [cmPhysicalProjection_eq_sum, map_sum]
  exact (Finset.sum_attach A
    (fun n => Λ (cmPhysicalMode S L s n (cmPhysicalCoefficients S L s x n)))).symm

omit [IsProbabilityMeasure Γ] in
theorem physicalFourierGaussian_integral_projection (A : Finset ℤ)
    (Λ : CMPhysicalAmbient S L s →L[ℝ] ℝ) :
    (∫ x, Λ (NlsGge.Pilot.weightedRealProjectionContinuous
      (cmPhysicalAmbientWeight S L s) A x) ∂Γ) = 0 := by
  have hint (n : ℤ) : Integrable
      (fun x => Λ (cmPhysicalMode S L s n (cmPhysicalCoefficients S L s x n))) Γ := by
    have hi := NlsGge.Measure.integrable_complexGaussian_realLinear
      (S (cmPhysicalFrequency L n)) (Λ.comp (cmPhysicalMode S L s n))
    rw [← physicalFourierGaussian_map_coordinate S L s Γ hΓ n] at hi
    exact hi.comp_measurable ((measurable_pi_apply n).comp
      (continuous_cmPhysicalCoefficients S L s).measurable)
  have hzero (n : ℤ) :
      (∫ x, Λ (cmPhysicalMode S L s n (cmPhysicalCoefficients S L s x n)) ∂Γ) = 0 := by
    have hi := NlsGge.Measure.integral_complexGaussian_realLinear
      (S (cmPhysicalFrequency L n)) (Λ.comp (cmPhysicalMode S L s n))
    rw [← physicalFourierGaussian_map_coordinate S L s Γ hΓ n,
      integral_map (show AEMeasurable (fun x => cmPhysicalCoefficients S L s x n) Γ from
        ((measurable_pi_apply n).comp (continuous_cmPhysicalCoefficients S L s).measurable).aemeasurable)
        (show AEStronglyMeasurable (Λ.comp (cmPhysicalMode S L s n)) _ from
          (Λ.comp (cmPhysicalMode S L s n)).continuous.measurable.aestronglyMeasurable)] at hi
    exact hi
  simp_rw [cmPhysicalProjection_eq_sum, map_sum]
  rw [integral_finsetSum A (fun n _ => hint n)]
  exact Finset.sum_eq_zero (fun n _ => hzero n)

end FiniteGaussian

/-- Gaussianity and centeredness of the actual norm-Borel coefficient lift. -/
theorem physicalFourierGaussian_isGaussian_centered
    (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    (Γ : Measure (CMPhysicalAmbient S L s)) [IsProbabilityMeasure Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)))
    (hL : 0 < L) (hs : (1 : ℝ) / 2 < s) :
    IsGaussian Γ ∧ (∀ Λ : CMPhysicalAmbient S L s →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0) := by
  let : Norm (CMPhysicalAmbient S L s →L[ℝ] ℝ) := ContinuousLinearMap.hasOpNorm
  let P : ℕ → CMPhysicalAmbient S L s →L[ℝ] CMPhysicalAmbient S L s :=
    fun N => NlsGge.Pilot.weightedRealProjectionContinuous
      (cmPhysicalAmbientWeight S L s) (NlsGge.Pilot.symmetricModes N)
  have hP (x : CMPhysicalAmbient S L s) : Tendsto (fun N => P N x) atTop (𝓝 x) := by
    exact NlsGge.Pilot.weightedProjection_tendsto (cmPhysicalAmbientWeight S L s) x
  have hPn (N : ℕ) (x : CMPhysicalAmbient S L s) : ‖P N x‖ ≤ ‖x‖ :=
    NlsGge.Pilot.weightedRealProjection_norm_le _ _ x
  have hint := physicalFourierGaussian_integrable_norm_sq S L s Γ hΓ hL hs
  have hm : MemLp (fun x : CMPhysicalAmbient S L s => x) 2 Γ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hint
  have hc (Λ : CMPhysicalAmbient S L s →L[ℝ] ℝ) : (∫ x, Λ x ∂Γ) = 0 := by
    have hlim := tendsto_integral_of_dominated_convergence
      (fun x : CMPhysicalAmbient S L s => ‖Λ‖ * ‖x‖)
      (fun N => (Λ.comp (P N)).continuous.measurable.aestronglyMeasurable)
      ((hm.integrable (by norm_num)).norm.const_mul ‖Λ‖)
      (fun N => Eventually.of_forall fun x => (Λ.le_opNorm (P N x)).trans
        (mul_le_mul_of_nonneg_left (hPn N x) Λ.opNorm_nonneg))
      (Eventually.of_forall fun x => Λ.continuous.continuousAt.tendsto.comp (hP x))
    have hzero : (fun N => ∫ x, Λ (P N x) ∂Γ) = (fun _ : ℕ => (0 : ℝ)) :=
      funext fun N => physicalFourierGaussian_integral_projection S L s Γ hΓ _ Λ
    simp only [ContinuousLinearMap.comp_apply] at hlim
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  refine ⟨isGaussian_of_map_eq_gaussianReal (fun Λ => ?_), hc⟩
  let X : ℕ → CMPhysicalAmbient S L s → ℝ := fun N x => Λ (P N x)
  have hXG (N : ℕ) : HasGaussianLaw (X N) Γ :=
    physicalFourierGaussian_hasGaussianLaw_projection S L s Γ hΓ _ Λ
  have hmean (N : ℕ) : (∫ x, X N x ∂Γ) = 0 :=
    physicalFourierGaussian_integral_projection S L s Γ hΓ _ Λ
  have hsquare : Tendsto (fun N => ∫ x, X N x ^ 2 ∂Γ) atTop
      (𝓝 (∫ x, Λ x ^ 2 ∂Γ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x : CMPhysicalAmbient S L s => ‖Λ‖ ^ 2 * ‖x‖ ^ 2)
      (fun N => (by fun_prop : Measurable (fun x => X N x ^ 2)).aestronglyMeasurable)
      (hint.const_mul (‖Λ‖ ^ 2))
    · intro N
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
        convert! pow_le_pow_left₀ (norm_nonneg _) ((Λ.le_opNorm (P N x)).trans
          (mul_le_mul_of_nonneg_left (hPn N x) Λ.opNorm_nonneg)) 2 using 1
        simp only [X, Real.norm_eq_abs, sq_abs]
        rfl
    · exact Eventually.of_forall fun x =>
        (Λ.continuous.continuousAt.tendsto.comp (hP x)).pow 2
  have hv : Tendsto (fun N => (Var[X N; Γ]).toNNReal) atTop
      (𝓝 (Real.toNNReal (∫ x, Λ x ^ 2 ∂Γ))) := by
    have heq (N : ℕ) : Var[X N; Γ] = ∫ x, X N x ^ 2 ∂Γ := by
      rw [variance_eq_integral (hXG N).aemeasurable, hmean N]
      simp only [sub_zero]
    simpa only [heq, Function.comp_def] using continuous_real_toNNReal.continuousAt.tendsto.comp hsquare
  refine ⟨0, Real.toNNReal (∫ x, Λ x ^ 2 ∂Γ), ?_⟩
  apply Measure.ext_of_charFun
  funext t
  have hchar : Tendsto (fun N => charFun (Γ.map (X N)) t) atTop
      (𝓝 (charFun (Γ.map Λ) t)) := by
    have hcN (N : ℕ) : charFun (Γ.map (X N)) t =
        ∫ x, Complex.exp (t * X N x * Complex.I) ∂Γ := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    have hcL : charFun (Γ.map Λ) t = ∫ x, Complex.exp (t * Λ x * Complex.I) ∂Γ := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [hcN, hcL]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => (by fun_prop : Measurable (fun x => Complex.exp
        (t * X N x * Complex.I))).aestronglyMeasurable) (integrable_const 1)
    · intro N
      exact Eventually.of_forall (fun x => by simp [Complex.norm_exp])
    · exact Eventually.of_forall fun x =>
        (show Continuous (fun r : ℝ => Complex.exp (t * r * Complex.I)) by fun_prop).continuousAt.tendsto.comp
          (Λ.continuous.continuousAt.tendsto.comp (hP x))
  have hcharG : Tendsto (fun N => charFun (Γ.map (X N)) t) atTop
      (𝓝 (charFun (gaussianReal 0 (Real.toNNReal (∫ x, Λ x ^ 2 ∂Γ))) t)) := by
    simp_rw [(hXG _).map_eq_gaussianReal, hmean, charFun_gaussianReal]
    have hcont : Continuous (fun v : ℝ≥0 => Complex.exp
      (t * (0 : ℝ) * Complex.I - (v : ℝ) * t ^ 2 / 2)) := by fun_prop
    exact hcont.continuousAt.tendsto.comp hv
  exact tendsto_nhds_unique hchar hcharG


/-- Real coordinate functionals in the orthonormal one/I convention. -/
def cmPhysicalComponent (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    (p : ℤ × Fin 2) : CMPhysicalAmbient S L s →L[ℝ] ℝ :=
  (innerSL ℝ (Complex.orthonormalBasisOneI p.2)).comp
    (NlsGge.Pilot.rawCoordinateCLM (cmPhysicalAmbientWeight S L s) p.1)

theorem cmPhysicalComponent_apply (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)]
    (L s : ℝ) (p : ℤ × Fin 2) (x : CMPhysicalAmbient S L s) :
    cmPhysicalComponent S L s p x =
      inner ℝ (Complex.orthonormalBasisOneI p.2) (cmPhysicalCoefficients S L s x p.1) := by
  rw [cmPhysicalComponent, ContinuousLinearMap.comp_apply, NlsGge.Pilot.rawCoordinateCLM_apply]
  rfl

instance cmPhysicalDirectionWeight_pos (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)]
    (L : ℝ) : Fact (∀ n : ℤ, 0 < 2 * S (cmPhysicalFrequency L n)) :=
  ⟨fun n => mul_pos (by norm_num) (hS.out _)⟩

set_option backward.isDefEq.respectTransparency false

section ChaosBasis
variable (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    (Γ : Measure (CMPhysicalAmbient S L s))
    [hG : @IsGaussian (CMPhysicalAmbient S L s) _ _
      (inferInstance : NormedSpace ℝ (CMPhysicalAmbient S L s)).toModule _ Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)))
    (hc : ∀ Λ : CMPhysicalAmbient S L s →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0)

include hΓ hc

local instance cmPhysicalGaussianProbability : IsProbabilityMeasure Γ :=
  @IsGaussian.toIsProbabilityMeasure (CMPhysicalAmbient S L s) _ _ _ _ Γ hG

local instance cmPhysicalChaosComplete : CompleteSpace (CameronMartinSpace Γ) :=
  (Submodule.isClosed_topologicalClosure
    (Submodule.span ℝ (Set.range (gaussianDualToL2 Γ)))).completeSpace_coe

theorem physicalFourierGaussian_integral_component_mul (p q : ℤ × Fin 2) :
    (∫ x, cmPhysicalComponent S L s p x * cmPhysicalComponent S L s q x ∂Γ) =
      if p = q then 1 / (2 * S (cmPhysicalFrequency L p.1)) else 0 := by
  classical
  rcases p with ⟨n,j⟩
  rcases q with ⟨m,k⟩
  by_cases hnm : n = m
  · subst m
    let A : ℂ →L[ℝ] ℝ := innerSL ℝ (Complex.orthonormalBasisOneI j)
    let B : ℂ →L[ℝ] ℝ := innerSL ℝ (Complex.orthonormalBasisOneI k)
    have hi := complexGaussian_integral_dual_mul (S (cmPhysicalFrequency L n)) A B
    rw [← physicalFourierGaussian_map_coordinate S L s Γ hΓ n,
      integral_map (show AEMeasurable (fun x => cmPhysicalCoefficients S L s x n) Γ from
        ((measurable_pi_apply n).comp (continuous_cmPhysicalCoefficients S L s).measurable).aemeasurable)
        (show AEStronglyMeasurable (fun z => A z * B z) _ from by fun_prop),
      NlsGge.Measure.componentVariance_coe _ (hS.out _)] at hi
    simp_rw [cmPhysicalComponent_apply]
    change (∫ x, A (cmPhysicalCoefficients S L s x n) * B (cmPhysicalCoefficients S L s x n) ∂Γ) = _
    rw [hi]
    fin_cases j <;> fin_cases k <;>
      simp [A, B, Complex.coe_orthonormalBasisOneI, innerSL_apply_apply, Complex.inner]
  · have hind := ((physicalFourierGaussian_iIndepFun S L s Γ hΓ).indepFun hnm).comp
      (φ := innerSL ℝ (Complex.orthonormalBasisOneI j))
      (ψ := innerSL ℝ (Complex.orthonormalBasisOneI k)) (by fun_prop) (by fun_prop)
    have hi := hind.integral_mul_eq_mul_integral
      ((innerSL ℝ (Complex.orthonormalBasisOneI j)).continuous.measurable.comp
        ((measurable_pi_apply n).comp (continuous_cmPhysicalCoefficients S L s).measurable)).aestronglyMeasurable
      ((innerSL ℝ (Complex.orthonormalBasisOneI k)).continuous.measurable.comp
        ((measurable_pi_apply m).comp (continuous_cmPhysicalCoefficients S L s).measurable)).aestronglyMeasurable
    have heq : (n,j) ≠ (m,k) := fun h => hnm (congrArg Prod.fst h)
    rw [ite_eq_right heq]
    change (∫ x, (cmPhysicalComponent S L s (n,j)) x *
      (cmPhysicalComponent S L s (m,k)) x ∂Γ) = 0
    simp only [Function.comp_apply, Pi.mul_apply, innerSL_apply_apply] at hi
    have hm1 : (∫ x, inner ℝ (Complex.orthonormalBasisOneI j)
        (cmPhysicalCoefficients S L s x n) ∂Γ) = 0 := by
      simpa only [cmPhysicalComponent_apply] using hc (cmPhysicalComponent S L s (n,j))
    have hm2 : (∫ x, inner ℝ (Complex.orthonormalBasisOneI k)
        (cmPhysicalCoefficients S L s x m) ∂Γ) = 0 := by
      simpa only [cmPhysicalComponent_apply] using hc (cmPhysicalComponent S L s (m,k))
    rw [hm1, zero_mul] at hi
    simpa only [cmPhysicalComponent_apply] using hi

omit hΓ hc in
/-- Standardized coordinate scores, elements of the same intrinsic first chaos. -/
def cmPhysicalChaosVector (p : ℤ × Fin 2) : CameronMartinSpace Γ :=
  Real.sqrt (2 * S (cmPhysicalFrequency L p.1)) •
    gaussianDualInFirstChaos Γ (cmPhysicalComponent S L s p)

omit hΓ in
theorem cmPhysicalChaosVector_inner (p : ℤ × Fin 2) (h : CameronMartinSpace Γ) :
    inner ℝ (cmPhysicalChaosVector S L s Γ p) h =
      Real.sqrt (2 * S (cmPhysicalFrequency L p.1)) *
        cmPhysicalComponent S L s p (cameronMartinInclusion Γ h) := by
  let v : CameronMartinSpace Γ := gaussianDualInFirstChaos Γ (cmPhysicalComponent S L s p)
  change inner ℝ (Real.sqrt (2 * S (cmPhysicalFrequency L p.1)) • v) h = _
  calc
    _ = Real.sqrt (2 * S (cmPhysicalFrequency L p.1)) * inner ℝ v h :=
      real_inner_smul_left v h _
    _ = _ := congrArg (Real.sqrt (2 * S (cmPhysicalFrequency L p.1)) * ·)
      (cameronMartinInclusion_dual Γ hc h (cmPhysicalComponent S L s p)).symm

theorem cmPhysicalChaosVector_orthonormal : Orthonormal ℝ (cmPhysicalChaosVector S L s Γ) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  let u : CameronMartinSpace Γ := gaussianDualInFirstChaos Γ (cmPhysicalComponent S L s p)
  let v : CameronMartinSpace Γ := gaussianDualInFirstChaos Γ (cmPhysicalComponent S L s q)
  let a := Real.sqrt (2 * S (cmPhysicalFrequency L p.1))
  let b := Real.sqrt (2 * S (cmPhysicalFrequency L q.1))
  change inner ℝ (a • u) (b • v) = _
  have hs : inner ℝ (a • u) (b • v) = a * (b * inner ℝ u v) :=
    (real_inner_smul_left u (b • v) a).trans
      (congrArg (a * ·) (real_inner_smul_right u v b))
  apply hs.trans
  have hi : inner ℝ (gaussianDualInFirstChaos Γ (cmPhysicalComponent S L s p))
      (gaussianDualInFirstChaos Γ (cmPhysicalComponent S L s q)) =
      ∫ x, cmPhysicalComponent S L s p x * cmPhysicalComponent S L s q x ∂Γ := by
    change inner ℝ (gaussianDualToL2 Γ (cmPhysicalComponent S L s p))
      (gaussianDualToL2 Γ (cmPhysicalComponent S L s q)) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [gaussianDualToL2_ae Γ (cmPhysicalComponent S L s p),
      gaussianDualToL2_ae Γ (cmPhysicalComponent S L s q)] with x hp hq
    simp only [Real.inner_apply, hp, hq, hc, sub_zero]
  have huv : inner ℝ u v =
      if p = q then 1 / (2 * S (cmPhysicalFrequency L p.1)) else 0 :=
    hi.trans (physicalFourierGaussian_integral_component_mul S L s Γ hΓ hc p q)
  rw [huv]
  dsimp only [a, b]
  by_cases hpq : p = q
  · subst q
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hpos : 0 < 2 * S (cmPhysicalFrequency L p.1) := mul_pos (by norm_num) (hS.out _)
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt hpos.le]
    exact mul_one_div_cancel hpos.ne'
  · simp only [ite_eq_right hpq, mul_zero]

omit hΓ in
theorem cmPhysicalChaosVector_orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range (cmPhysicalChaosVector S L s Γ)))ᗮ = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro h hh
  rw [Submodule.mem_bot]
  change ∀ v ∈ Submodule.span ℝ (Set.range (cmPhysicalChaosVector S L s Γ)), inner ℝ v h = 0 at hh
  have hcomp (n : ℤ) (j : Fin 2) :
      cmPhysicalComponent S L s (n,j) (cameronMartinInclusion Γ h) = 0 := by
    have hz := hh (cmPhysicalChaosVector S L s Γ (n,j)) (Submodule.subset_span ⟨(n,j),rfl⟩)
    rw [cmPhysicalChaosVector_inner S L s Γ hc] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Real.sqrt_pos.mpr (mul_pos (by norm_num) (hS.out _))).ne'
  have hzero : cameronMartinInclusion Γ h = 0 := by
    apply (cmPhysicalCoefficients_injective S L s)
    funext n
    have heq : Complex.orthonormalBasisOneI.repr
        (cmPhysicalCoefficients S L s (cameronMartinInclusion Γ h) n) = 0 := by
      ext j
      rw [OrthonormalBasis.repr_apply_apply]
      simpa only [cmPhysicalComponent_apply, PiLp.zero_apply] using hcomp n j
    have hz := Complex.orthonormalBasisOneI.repr.injective
      (heq.trans (map_zero _).symm)
    exact hz
  apply cameronMartinInclusion_injective Γ hc
  exact hzero.trans (cameronMartinInclusion Γ).map_zero.symm

/-- Complete countable standardized-coordinate basis of the intrinsic first chaos. -/
def cmPhysicalChaosBasis : HilbertBasis (ℤ × Fin 2) ℝ (CameronMartinSpace Γ) :=
  HilbertBasis.mkOfOrthogonalEqBot (cmPhysicalChaosVector_orthonormal S L s Γ hΓ hc)
    (cmPhysicalChaosVector_orthogonal_eq_bot S L s Γ hc)

theorem cmPhysicalChaosBasis_apply (p : ℤ × Fin 2) :
    cmPhysicalChaosBasis S L s Γ hΓ hc p = cmPhysicalChaosVector S L s Γ p :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
    (cmPhysicalChaosVector_orthonormal S L s Γ hΓ hc)
    (cmPhysicalChaosVector_orthogonal_eq_bot S L s Γ hc)) p

/-- Onto isometry to the literal covariance-inverse weighted coefficient space. -/
def cmPhysicalChaosEquiv : CameronMartinSpace Γ ≃ₗᵢ[ℝ]
    NlsGge.Pilot.WeightedRealHilbert (fun n => 2 * S (cmPhysicalFrequency L n)) :=
  (cmPhysicalChaosBasis S L s Γ hΓ hc).repr.trans
    (NlsGge.Pilot.weightedRealHilbertBasis (fun n => 2 * S (cmPhysicalFrequency L n))).repr.symm

theorem cmPhysicalChaosEquiv_coefficient (h : CameronMartinSpace Γ) (n : ℤ) :
    (show NlsGge.Pilot.WeightedHilbert (fun n => 2 * S (cmPhysicalFrequency L n)) from
      cmPhysicalChaosEquiv S L s Γ hΓ hc h) n =
        cmPhysicalCoefficients S L s (cameronMartinInclusion Γ h) n := by
  let w : ℤ → ℝ := fun n => 2 * S (cmPhysicalFrequency L n)
  let y := cmPhysicalChaosEquiv S L s Γ hΓ hc h
  have hrepr (p : ℤ × Fin 2) :
      (NlsGge.Pilot.weightedRealHilbertBasis w).repr y p =
        (cmPhysicalChaosBasis S L s Γ hΓ hc).repr h p := by
    change (NlsGge.Pilot.weightedRealHilbertBasis w).repr
      ((NlsGge.Pilot.weightedRealHilbertBasis w).repr.symm
        ((cmPhysicalChaosBasis S L s Γ hΓ hc).repr h)) p = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hcpt (j : Fin 2) :
      inner ℝ (Complex.orthonormalBasisOneI j)
        ((show NlsGge.Pilot.WeightedHilbert w from y) n) =
      inner ℝ (Complex.orthonormalBasisOneI j)
        (cmPhysicalCoefficients S L s (cameronMartinInclusion Γ h) n) := by
    have hi := hrepr (n,j)
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      cmPhysicalChaosBasis_apply, cmPhysicalChaosVector_inner S L s Γ hc,
      cmPhysicalComponent_apply, NlsGge.Pilot.weightedRealHilbertBasis_apply,
      NlsGge.Pilot.weightedRealBasisVector_inner, NlsGge.Pilot.weightedIsometry_apply] at hi
    change inner ℝ (Complex.orthonormalBasisOneI j)
        ((Real.sqrt (w n) : ℂ) * (show NlsGge.Pilot.WeightedHilbert w from y) n) = _ at hi
    have hi' : Real.sqrt (w n) * inner ℝ (Complex.orthonormalBasisOneI j)
        ((show NlsGge.Pilot.WeightedHilbert w from y) n) =
        Real.sqrt (w n) * inner ℝ (Complex.orthonormalBasisOneI j)
        (cmPhysicalCoefficients S L s (cameronMartinInclusion Γ h) n) := by
      convert hi using 1
      exact (real_inner_smul_right (Complex.orthonormalBasisOneI j)
        ((show NlsGge.Pilot.WeightedHilbert w from y) n) (Real.sqrt (w n))).symm
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr ((cmPhysicalDirectionWeight_pos S L).out n)).ne' hi'
  apply Complex.orthonormalBasisOneI.repr.injective
  ext j
  simp only [OrthonormalBasis.repr_apply_apply]
  exact hcpt j

theorem physicalFourierGaussian_cm_norm (h : CameronMartinSpace Γ) :
    Summable (fun n : ℤ => S (cmPhysicalFrequency L n) *
      ‖cmPhysicalCoefficients S L s (cameronMartinInclusion Γ h) n‖ ^ 2) ∧
    cameronMartinNormSq Γ h = 2 * ∑' n : ℤ, S (cmPhysicalFrequency L n) *
      ‖cmPhysicalCoefficients S L s (cameronMartinInclusion Γ h) n‖ ^ 2 ∧
    ENNReal.ofReal (cameronMartinNormSq Γ h) =
      cmPhysicalEnergy S L (cmPhysicalCoefficients S L s (cameronMartinInclusion Γ h)) := by
  let w : ℤ → ℝ := fun n => 2 * S (cmPhysicalFrequency L n)
  let y := cmPhysicalChaosEquiv S L s Γ hΓ hc h
  have hy (n : ℤ) : (show NlsGge.Pilot.WeightedHilbert w from y) n =
      cmPhysicalCoefficients S L s (cameronMartinInclusion Γ h) n :=
    cmPhysicalChaosEquiv_coefficient S L s Γ hΓ hc h n
  have hsum := (NlsGge.Pilot.weightedHilbert_hasSum w y).summable
  have hsum' : Summable (fun n : ℤ => S (cmPhysicalFrequency L n) *
      ‖cmPhysicalCoefficients S L s (cameronMartinInclusion Γ h) n‖ ^ 2) := by
    apply (hsum.mul_left (1 / 2 : ℝ)).congr
    intro n
    rw [hy]
    dsimp only [w]
    ring
  have hn : cameronMartinNormSq Γ h = 2 * ∑' n : ℤ, S (cmPhysicalFrequency L n) *
      ‖cmPhysicalCoefficients S L s (cameronMartinInclusion Γ h) n‖ ^ 2 := by
    calc
      cameronMartinNormSq Γ h = ‖y‖ ^ 2 :=
        congrArg (fun r : ℝ => r ^ 2) ((cmPhysicalChaosEquiv S L s Γ hΓ hc).norm_map h).symm
      _ = ∑' n : ℤ, w n * ‖(show NlsGge.Pilot.WeightedHilbert w from y) n‖ ^ 2 :=
        NlsGge.Pilot.weightedHilbert_norm_sq w y
      _ = 2 * ∑' n : ℤ, S (cmPhysicalFrequency L n) *
          ‖cmPhysicalCoefficients S L s (cameronMartinInclusion Γ h) n‖ ^ 2 := by
        rw [← hsum'.tsum_mul_left]
        apply tsum_congr
        intro n
        rw [hy]
        dsimp only [w]
        ring
  refine ⟨hsum', hn, ?_⟩
  rw [hn, cmPhysicalEnergy, NlsGge.Measure.sequenceEnergy,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hS.out _).le (sq_nonneg _)) hsum']

theorem physicalFourierGaussian_cm_range (x : CMPhysicalAmbient S L s) :
    x ∈ Set.range (cameronMartinInclusion Γ) ↔
      cmPhysicalEnergy S L (cmPhysicalCoefficients S L s x) < ⊤ := by
  constructor
  · rintro ⟨h,rfl⟩
    rw [← (physicalFourierGaussian_cm_norm S L s Γ hΓ hc h).2.2]
    exact ENNReal.ofReal_lt_top
  · intro hx
    have he : NlsGge.Measure.sequenceEnergy (fun n => S (cmPhysicalFrequency L n))
        (cmPhysicalCoefficients S L s x) ≠ ⊤ := by
      intro he
      simp only [cmPhysicalEnergy, he] at hx
      norm_num at hx
    have hsum := (NlsGge.Measure.sequenceEnergy_ne_top_iff
      (fun n => S (cmPhysicalFrequency L n)) (fun n => (hS.out _).le)
      (cmPhysicalCoefficients S L s x)).mp he
    let w : ℤ → ℝ := fun n => 2 * S (cmPhysicalFrequency L n)
    have hsum2 : Summable (fun n : ℤ => w n * ‖cmPhysicalCoefficients S L s x n‖ ^ 2) := by
      apply (hsum.mul_left 2).congr
      intro n
      dsimp only [w]
      ring
    let y : NlsGge.Pilot.WeightedRealHilbert w :=
      ⟨cmPhysicalCoefficients S L s x,
        (NlsGge.Pilot.weightedCoordinates_mem_l2_iff w
          (fun n => (cmPhysicalDirectionWeight_pos S L).out n |>.le) _).mpr hsum2⟩
    let h := (cmPhysicalChaosEquiv S L s Γ hΓ hc).symm y
    refine ⟨h, ?_⟩
    apply cmPhysicalCoefficients_injective S L s
    funext n
    have hy := cmPhysicalChaosEquiv_coefficient S L s Γ hΓ hc h n
    have heq : cmPhysicalChaosEquiv S L s Γ hΓ hc h = y :=
      (cmPhysicalChaosEquiv S L s Γ hΓ hc).apply_symm_apply y
    rw [heq] at hy
    exact hy.symm

end ChaosBasis

theorem physicalFourierGaussian_map_components
    (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    (Γ : Measure (CMPhysicalAmbient S L s)) [IsProbabilityMeasure Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)))
    (n : ℤ) :
    Γ.map (fun x => (cmPhysicalCoefficients S L s x n).re) =
        gaussianReal 0 (Real.toNNReal (1 / (2 * S (cmPhysicalFrequency L n)))) ∧
    Γ.map (fun x => (cmPhysicalCoefficients S L s x n).im) =
        gaussianReal 0 (Real.toNNReal (1 / (2 * S (cmPhysicalFrequency L n)))) := by
  have hn := physicalFourierGaussian_map_coordinate S L s Γ hΓ n
  have hm : Measurable (fun x => cmPhysicalCoefficients S L s x n) :=
    (measurable_pi_apply n).comp (continuous_cmPhysicalCoefficients S L s).measurable
  constructor
  · calc
      _ = (NlsGge.Measure.complexGaussian (S (cmPhysicalFrequency L n))).map Complex.re := by
        rw [← hn, Measure.map_map Complex.measurable_re hm]; rfl
      _ = _ := by
        rw [NlsGge.Measure.complexGaussian,
          Measure.map_map Complex.measurable_re NlsGge.Measure.complexGaussian_measurable_transport]
        have heq : Complex.re ∘ Complex.measurableEquivRealProd.symm =
            (Prod.fst : ℝ × ℝ → ℝ) := by ext z; rfl
        rw [heq, Measure.map_fst_prod, measure_univ, one_smul]
        rfl
  · calc
      _ = (NlsGge.Measure.complexGaussian (S (cmPhysicalFrequency L n))).map Complex.im := by
        rw [← hn, Measure.map_map Complex.measurable_im hm]; rfl
      _ = _ := by
        rw [NlsGge.Measure.complexGaussian,
          Measure.map_map Complex.measurable_im NlsGge.Measure.complexGaussian_measurable_transport]
        have heq : Complex.im ∘ Complex.measurableEquivRealProd.symm =
            (Prod.snd : ℝ × ℝ → ℝ) := by ext z; rfl
        rw [heq, Measure.map_snd_prod, measure_univ, one_smul]
        rfl

/-- Exact existence, uniqueness and CM identification of the physical diagonal Gaussian.
No Gaussian law or CM classification is a hypothesis. -/
theorem physicalFourierGaussian_existsUnique_cameronMartin
    (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)]
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : (1 : ℝ) / 2 < s) :
    ∃! Γ : Measure (CMPhysicalAmbient S L s),
      IsProbabilityMeasure Γ ∧
      Γ.map (cmPhysicalCoefficients S L s) =
        NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)) ∧
      ∃ hG : IsGaussian Γ,
        (letI : IsGaussian Γ := hG;
        (∀ Λ : CMPhysicalAmbient S L s →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0) ∧
        (∀ n : ℤ,
          Γ.map (fun x => (cmPhysicalCoefficients S L s x n).re) =
              gaussianReal 0 (Real.toNNReal (1 / (2 * S (cmPhysicalFrequency L n)))) ∧
          Γ.map (fun x => (cmPhysicalCoefficients S L s x n).im) =
              gaussianReal 0 (Real.toNNReal (1 / (2 * S (cmPhysicalFrequency L n))))) ∧
        (∀ h : @CameronMartinSpace (CMPhysicalAmbient S L s) _ _ _ _ Γ hG,
          Summable (fun n : ℤ => S (cmPhysicalFrequency L n) *
            ‖cmPhysicalCoefficients S L s (@cameronMartinInclusion (CMPhysicalAmbient S L s) _ _ _ _ _ _ Γ hG h) n‖ ^ 2) ∧
          @cameronMartinNormSq (CMPhysicalAmbient S L s) _ _ _ _ Γ hG h =
            2 * ∑' n : ℤ, S (cmPhysicalFrequency L n) *
              ‖cmPhysicalCoefficients S L s (@cameronMartinInclusion (CMPhysicalAmbient S L s) _ _ _ _ _ _ Γ hG h) n‖ ^ 2 ∧
          ENNReal.ofReal (@cameronMartinNormSq (CMPhysicalAmbient S L s) _ _ _ _ Γ hG h) =
            cmPhysicalEnergy S L (cmPhysicalCoefficients S L s (@cameronMartinInclusion (CMPhysicalAmbient S L s) _ _ _ _ _ _ Γ hG h))) ∧
        (∀ x : CMPhysicalAmbient S L s,
          x ∈ Set.range (@cameronMartinInclusion (CMPhysicalAmbient S L s) _ _ _ _ _ _ Γ hG) ↔
            cmPhysicalEnergy S L (cmPhysicalCoefficients S L s x) < ⊤)) := by
  obtain ⟨Γ, ⟨hprob, hmap⟩, huniq⟩ := physicalFourierGaussian_existsUnique_lift S L hL s hs
  let : IsProbabilityMeasure Γ := hprob
  obtain ⟨hG, hcenter⟩ := physicalFourierGaussian_isGaussian_centered S L s Γ hmap hL hs
  have hGN : @IsGaussian (CMPhysicalAmbient S L s) _ _
      (inferInstance : NormedSpace ℝ (CMPhysicalAmbient S L s)).toModule _ Γ := by
    convert! hG using 1
  refine ⟨Γ, ⟨hprob, hmap, hG, ?_⟩, ?_⟩
  · refine ⟨hcenter, physicalFourierGaussian_map_components S L s Γ hmap, ?_, ?_⟩
    · intro h
      exact physicalFourierGaussian_cm_norm S L s Γ (hG := hGN) hmap hcenter h
    · intro x
      exact physicalFourierGaussian_cm_range S L s Γ (hG := hGN) hmap hcenter x
  · intro ν hν
    exact huniq ν ⟨hν.1, hν.2.1⟩

end NlsGge.Probability
