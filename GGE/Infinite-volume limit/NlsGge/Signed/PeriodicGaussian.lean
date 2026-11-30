import NlsGge.Atomic.LIB.LIB002
import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.Probability.FourierCameronMartin
import NlsGge.InfiniteVolume.Fields.Smooth
import NlsGge.Signed.ReferenceDefinitions

open MeasureTheory ProbabilityTheory Filter AddCircle
open scoped ENNReal Topology ContDiff

noncomputable section
namespace NlsGge.Signed.Periodic

/-- Physical frequencies of the orthonormal Fourier basis on the L-circle. -/
def physicalFrequency (L : ℝ) (n : ℤ) : ℝ := 2 * Real.pi * n / L

/-- Independent proper-complex physical Fourier coefficients, including zero. -/
def fourierCoordinateLaw (S : ℝ → ℝ) (L : ℝ) : Measure (ℤ → ℂ) :=
  NlsGge.Measure.countableComplexGaussian (fun n => S (physicalFrequency L n))

/-- Genuine smooth L-periodic fields, with the inherited smooth topology. -/
abbrev SmoothPeriodic (L : ℝ) :=
  {u : NlsGge.InfiniteVolume.SmoothLocal // Function.Periodic u.toFun L}

/-- Orthonormal Fourier coefficients, with the negative exponential. -/
def smoothFourierCoefficients (L : ℝ) (u : SmoothPeriodic L) (n : ℤ) : ℂ :=
  (Real.sqrt L : ℂ)⁻¹ * ∫ x in (0 : ℝ)..L,
    u.val.toFun x * Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)

/-- Symmetric positive-exponential reconstruction, retaining n=0. -/
def fourierPartial (L : ℝ) (N : ℕ) (z : ℤ → ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt L : ℂ)⁻¹ * ∑ n ∈ NlsGge.Pilot.symmetricModes N,
    z n * Complex.exp (((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)

/-- Physical Sobolev squared-norm weight in orthonormal coefficients. -/
def physicalSobolevWeight (L : ℝ) (m : ℕ) (n : ℤ) : ℝ :=
  (1 + physicalFrequency L n ^ 2) ^ m

instance physicalSobolevWeight_pos (L : ℝ) (m : ℕ) :
    Fact (∀ n, 0 < physicalSobolevWeight L m n) := ⟨fun n => by
  dsimp [physicalSobolevWeight]; positivity⟩

/-- H^m represented by its physical orthonormal Fourier coefficients. -/
abbrev PeriodicSobolev (L : ℝ) (m : ℕ) :=
  NlsGge.Pilot.WeightedRealHilbert (physicalSobolevWeight L m)

/-- Squared norm Σ S(ξ_n)⟨ξ_n⟩^(-2s)|z_n|², with its norm-Borel structure. -/
abbrev GaussianHilbert (S : ℝ → ℝ) (L s : ℝ) :=
  NlsGge.Probability.CMPhysicalAmbient S L s

/-- Extended nonnegative squared real CM norm, before finiteness conversion. -/
def physicalCMEnergy (S : ℝ → ℝ) (L : ℝ) (z : ℤ → ℂ) : ℝ≥0∞ :=
  2 * NlsGge.Measure.sequenceEnergy (fun n => S (physicalFrequency L n)) z

theorem smoothPeriodic_contDiff (L : ℝ) (u : SmoothPeriodic L) :
    ContDiff ℝ ∞ u.val.toFun :=
  contDiffOn_univ.mp (by simpa only [TopologicalSpace.Opens.coe_top] using u.val.contDiffOn)

theorem smoothPeriodic_derivative_integrable (L : ℝ) (u : SmoothPeriodic L) (k : ℕ) :
    IntervalIntegrable (fun t => ‖iteratedDeriv k u.val.toFun t‖ ^ 2) volume 0 L := by
  have hc : Continuous (iteratedDeriv k u.val.toFun) :=
    continuousOn_univ.mp (by
      simpa only [TopologicalSpace.Opens.coe_top] using u.val.continuousOn_iteratedDeriv k)
  exact (hc.norm.pow 2).intervalIntegrable 0 L

/-- Exact compatibility with the admitted physical-period Fourier integral. -/
theorem smoothFourierCoefficients_eq_periodicFourierCoeff
    (L : ℝ) (u : SmoothPeriodic L) :
    smoothFourierCoefficients L u =
      NlsGge.InfiniteVolume.periodicFourierCoeff L u.val.toFun := by
  funext n
  unfold smoothFourierCoefficients NlsGge.InfiniteVolume.periodicFourierCoeff
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only [physicalFrequency, NlsGge.InfiniteVolume.freq]
  push_cast
  ring

/-- Same-series smooth realization on the genuine finite weighted-norm carrier.
Every coefficient on this carrier has all derivative series absolutely summable. -/
def smoothFromCoefficients {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : NlsGge.Signed.IsConvexReference p b σ)
    (s : ℝ) {L : ℝ} (hL : 0 < L)
    (c : NlsGge.InfiniteVolume.WeightedCircle
      (NlsGge.InfiniteVolume.convexSobolevWeight hp hσ s) L) : SmoothPeriodic L :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff
    (NlsGge.InfiniteVolume.convexFieldOfCoeffs hp hb hσ s hL c)
    (NlsGge.InfiniteVolume.convexFieldOfCoeffs_contDiff hp hb hσ s hL c),
    NlsGge.InfiniteVolume.convexFieldOfCoeffs_periodic hp hb hσ s hL c⟩

theorem smoothFromCoefficients_fourier {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : NlsGge.Signed.IsConvexReference p b σ)
    (s : ℝ) {L : ℝ} (hL : 0 < L)
    (c : NlsGge.InfiniteVolume.WeightedCircle
      (NlsGge.InfiniteVolume.convexSobolevWeight hp hσ s) L) :
    smoothFourierCoefficients L (smoothFromCoefficients hp hb hσ s hL c) =
      (c : ℤ → ℂ) := by
  rw [smoothFourierCoefficients_eq_periodicFourierCoeff]
  exact funext (NlsGge.InfiniteVolume.periodicFourierCoeff_convexFieldOfCoeffs
    hp hb hσ s hL c)

theorem smoothPeriodic_continuous_eval (L : ℝ) :
    Continuous (fun p : SmoothPeriodic L × ℝ => p.1.val.toFun p.2) := by
  let : LocallyCompactSpace (((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
    (⊤ : TopologicalSpace.Opens ℝ).isOpen.locallyCompactSpace
  have hjetall : Continuous (fun u : NlsGge.InfiniteVolume.SmoothLocal =>
      fun k : ℕ => u.jet k) := continuous_induced_dom
  have hjet : Continuous (fun u : SmoothPeriodic L => u.val.jet 0) :=
    (continuous_apply 0).comp (hjetall.comp continuous_subtype_val)
  have heval := (hjet.comp continuous_fst).eval
    (continuous_snd.subtype_mk (fun x => Set.mem_univ x))
  simpa only [Function.comp_def, NlsGge.InfiniteVolume.SmoothField.jet, ContinuousMap.coe_mk,
    iteratedDeriv_zero] using heval

theorem measurable_smoothFourierCoefficients (L : ℝ) :
    Measurable (smoothFourierCoefficients L) := by
  apply Measurable.of_eval
  intro n
  have hm : Measurable (fun p : SmoothPeriodic L × ℝ =>
      p.1.val.toFun p.2 * Complex.exp
        (-((physicalFrequency L n * p.2 : ℝ) : ℂ) * Complex.I)) :=
    (smoothPeriodic_continuous_eval L).measurable.mul (by fun_prop)
  change Measurable (fun u : SmoothPeriodic L => (Real.sqrt L : ℂ)⁻¹ *
    ((∫ x in Set.Ioc (0 : ℝ) L, u.val.toFun x *
      Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)) -
     (∫ x in Set.Ioc L (0 : ℝ), u.val.toFun x *
      Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I))))
  exact measurable_const.mul
    (hm.stronglyMeasurable.integral_prod_right'.measurable.sub
      hm.stronglyMeasurable.integral_prod_right'.measurable)

/-- The same periodic field descended to the physical circle. -/
def smoothCircle (L : ℝ) (u : SmoothPeriodic L) : C(AddCircle L, ℂ) :=
  ⟨u.property.lift, continuous_coinduced_dom.mpr (smoothPeriodic_contDiff L u).continuous⟩

theorem smoothCircle_coe (L : ℝ) (u : SmoothPeriodic L) (x : ℝ) :
    smoothCircle L u (x : AddCircle L) = u.val.toFun x :=
  Function.Periodic.lift_coe u.property x

theorem smoothCircle_fourierCoeff (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (n : ℤ) :
    letI : Fact (0 < L) := ⟨hL⟩
    fourierCoeff (smoothCircle L u) n =
      (Real.sqrt L : ℂ)⁻¹ * smoothFourierCoefficients L u n := by
  let : Fact (0 < L) := ⟨hL⟩
  rw [fourierCoeff_eq_intervalIntegral (smoothCircle L u) n 0, zero_add]
  have hint : (∫ x in (0 : ℝ)..L,
      fourier (-n) (x : AddCircle L) • smoothCircle L u (x : AddCircle L)) =
      ∫ x in (0 : ℝ)..L, u.val.toFun x *
        Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [smoothCircle_coe, smul_eq_mul, mul_comm]
    congr 1
    simp only [fourier_coe_apply]
    congr 1
    dsimp only [physicalFrequency]
    push_cast
    ring
  rw [hint]
  have hsq : (Real.sqrt L : ℂ) ^ 2 = (L : ℂ) := by exact_mod_cast Real.sq_sqrt hL.le
  have hinv : (Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹ = (L : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, hsq]
  dsimp only [smoothFourierCoefficients]
  rw [← mul_assoc, hinv, Complex.real_smul]
  push_cast
  ring

theorem smoothFourierCoefficients_injective (L : ℝ) (hL : 0 < L) :
    Function.Injective (smoothFourierCoefficients L) := by
  let : Fact (0 < L) := ⟨hL⟩
  intro u v huv
  have hcoeff : ∀ n : ℤ, fourierCoeff (smoothCircle L u) n =
      fourierCoeff (smoothCircle L v) n := by
    intro n
    rw [smoothCircle_fourierCoeff L hL u n, smoothCircle_fourierCoeff L hL v n,
      congrFun huv n]
  have hlp : ContinuousMap.toLp 2 haarAddCircle ℂ (smoothCircle L u) =
      ContinuousMap.toLp 2 haarAddCircle ℂ (smoothCircle L v) := by
    apply (fourierBasis (T := L)).repr.injective
    ext n
    rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_toLp, fourierCoeff_toLp]
    exact hcoeff n
  have hcircle : smoothCircle L u = smoothCircle L v :=
    ContinuousMap.toLp_injective haarAddCircle hlp
  apply Subtype.ext
  apply NlsGge.InfiniteVolume.SmoothField.ext
  funext x
  exact (smoothCircle_coe L u x).symm.trans
    ((congrArg (fun f : C(AddCircle L, ℂ) => f (x : AddCircle L)) hcircle).trans
      (smoothCircle_coe L v x))

section Reconstruction

open NlsGge.InfiniteVolume

variable {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : NlsGge.Signed.IsConvexReference p b σ)
    (s : ℝ) {L : ℝ} (hL : 0 < L)

include hb hL in
theorem derivative_series_summable
    (c : WeightedCircle (convexSobolevWeight hp hσ s) L) (k : ℕ) (x : ℝ) :
    Summable (fun n : ℤ => iteratedDeriv k (fourierTerm L ((c : ℤ → ℂ) n) n) x) := by
  apply Summable.of_norm_bounded
    ((summable_norm_mul_pow_freq hp hb hσ s hL c k).mul_right (Real.sqrt L)⁻¹)
  intro n
  rw [iteratedDeriv_fourierTerm]
  exact le_of_eq (by ring)

theorem smoothFromCoefficients_derivative_series
    (c : WeightedCircle (convexSobolevWeight hp hσ s) L) (k : ℕ) :
    iteratedDeriv k (smoothFromCoefficients hp hb hσ s hL c).val.toFun =
      fun x => ∑' n : ℤ, iteratedDeriv k (fourierTerm L ((c : ℤ → ℂ) n) n) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    have hd : ∀ n : ℤ, Differentiable ℝ
        (iteratedDeriv k (fourierTerm L ((c : ℤ → ℂ) n) n)) := by
      intro n
      exact (fourierTerm_contDiff L _ n).differentiable_iteratedDeriv k
        (by exact_mod_cast WithTop.coe_lt_top (k : ℕ))
    have hbnd : ∀ (n : ℤ) (x : ℝ),
        ‖deriv (iteratedDeriv k (fourierTerm L ((c : ℤ → ℂ) n) n)) x‖ ≤
          ‖(c : ℤ → ℂ) n‖ * |freq L n| ^ (k + 1) * (Real.sqrt L)⁻¹ := by
      intro n x
      rw [← iteratedDeriv_succ, iteratedDeriv_fourierTerm]
      exact le_of_eq (by ring)
    rw [deriv_tsum ((summable_norm_mul_pow_freq hp hb hσ s hL c (k + 1)).mul_right
      (Real.sqrt L)⁻¹) hd hbnd (derivative_series_summable hp hb hσ s hL c k 0)]
    simp only [iteratedDeriv_succ]

theorem derivative_fourierTerm_formula (a : ℂ) (n : ℤ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fourierTerm L a n) x =
      (a * (Real.sqrt L : ℂ)⁻¹) *
        ((Complex.I * (freq L n : ℂ)) ^ k *
          Complex.exp ((Complex.I * (freq L n : ℂ)) * (x : ℂ))) := by
  rw [fourierTerm_eq]
  have hcd : ContDiffAt ℝ (k : ℕ∞)
      (fun y : ℝ => Complex.exp ((Complex.I * (freq L n : ℂ)) * (y : ℂ))) x :=
    ((contDiff_cexp_mul _).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [iteratedDeriv_const_mul _ hcd, iteratedDeriv_cexp_mul]

theorem measurable_smoothFromCoefficients :
    @Measurable (WeightedCircle (convexSobolevWeight hp hσ s) L) (SmoothPeriodic L)
      (borel _) inferInstance (smoothFromCoefficients hp hb hσ s hL) := by
  let H := WeightedCircle (convexSobolevWeight hp hσ s) L
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : LocallyCompactSpace (((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
    (⊤ : TopologicalSpace.Opens ℝ).isOpen.locallyCompactSpace
  apply Measurable.subtype_mk
  change @Measurable H SmoothLocal _ (borel _)
    (fun c => (smoothFromCoefficients hp hb hσ s hL c).val)
  rw [show borel SmoothLocal =
      (borel (ℕ → C(((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ), ℂ))).comap
        (fun u : SmoothLocal => fun k : ℕ => u.jet k) from borel_comap]
  apply measurable_comap_iff.mpr
  rw [← BorelSpace.measurable_eq (α := ℕ → C(((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ), ℂ))]
  apply Measurable.of_eval
  intro k
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  change Measurable (fun c : H =>
    iteratedDeriv k (smoothFromCoefficients hp hb hσ s hL c).val.toFun x.val)
  simp_rw [smoothFromCoefficients_derivative_series hp hb hσ s hL]
  apply Measurable.tsum
  intro n
  simp_rw [derivative_fourierTerm_formula]
  have hm : Measurable (fun c : H => (c : ℤ → ℂ) n) := by
    have hc : Continuous (fun c : H => NlsGge.Pilot.rawCoordinateCLM
        (fun n : ℤ => (convexSobolevWeight hp hσ s).toFun (freq L n)) n c) :=
      (NlsGge.Pilot.rawCoordinateCLM _ n).continuous
    have heq : (fun c : H => (c : ℤ → ℂ) n) =
        (fun c : H => NlsGge.Pilot.rawCoordinateCLM
          (fun n : ℤ => (convexSobolevWeight hp hσ s).toFun (freq L n)) n c) :=
      funext fun c => (NlsGge.Pilot.rawCoordinateCLM_apply _ n c).symm
    rw [heq]
    exact hc.measurable
  exact (hm.mul_const _).mul_const _

theorem fourierPartial_eq_sum_fourierTerm (N : ℕ) (z : ℤ → ℂ) :
    fourierPartial L N z =
      fun x => ∑ n ∈ NlsGge.Pilot.symmetricModes N, fourierTerm L (z n) n x := by
  funext x
  unfold fourierPartial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  dsimp only [fourierTerm]
  have he : Complex.exp (((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (freq L n : ℂ) * (x : ℂ)) := by
    congr 1
    dsimp only [physicalFrequency, freq]
    push_cast
    ring
  rw [he]
  ring

theorem smoothFromCoefficients_uniform_derivatives
    (c : WeightedCircle (convexSobolevWeight hp hσ s) L) (k : ℕ) :
    TendstoUniformlyOn
      (fun N x => iteratedDeriv k (fourierPartial L N (c : ℤ → ℂ)) x)
      (iteratedDeriv k (smoothFromCoefficients hp hb hσ s hL c).val.toFun)
      atTop (Set.Icc 0 L) := by
  have hu := HasSumUniformlyOn.of_norm_le_summable
    ((summable_norm_mul_pow_freq hp hb hσ s hL c k).mul_right (Real.sqrt L)⁻¹)
    (f := fun n : ℤ => iteratedDeriv k (fourierTerm L ((c : ℤ → ℂ) n) n))
    (s := Set.Icc 0 L) (fun n x hx => by
      rw [iteratedDeriv_fourierTerm]; exact le_of_eq (by ring))
  have ht : TendstoUniformlyOn
      (fun N x => ∑ n ∈ NlsGge.Pilot.symmetricModes N,
        iteratedDeriv k (fourierTerm L ((c : ℤ → ℂ) n) n) x)
      (fun x => ∑' n : ℤ, iteratedDeriv k (fourierTerm L ((c : ℤ → ℂ) n) n) x)
      atTop (Set.Icc 0 L) :=
    fun U hU => NlsGge.Pilot.symmetricModes_tendsto.eventually (hu.tendstoUniformlyOn U hU)
  rw [smoothFromCoefficients_derivative_series hp hb hσ s hL]
  convert ht using 1
  funext N x
  rw [fourierPartial_eq_sum_fourierTerm]
  apply iteratedDeriv_fun_sum
  intro n hn
  exact ((fourierTerm_contDiff L _ n).of_le (by exact_mod_cast le_top)).contDiffAt

end Reconstruction

/-- Existence and unique Fourier-law characterization on actual smooth fields. -/
theorem physicalGaussianLaw_existsUnique
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : NlsGge.Signed.IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) :
    Measurable (smoothFourierCoefficients L) ∧
    ∃! γ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure γ ∧
      γ.map (smoothFourierCoefficients L) = fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L ∧
      ∃ U : (ℤ → ℂ) → SmoothPeriodic L,
        Measurable U ∧ (fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L).map U = γ ∧
        (∀ᵐ z ∂fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L,
          smoothFourierCoefficients L (U z) = z ∧
          ∀ k : ℕ, TendstoUniformlyOn
            (fun N y => iteratedDeriv k (fourierPartial L N z) y)
            (iteratedDeriv k (U z).val.toFun) atTop (Set.Icc 0 L)) := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  let S : ℝ → ℝ := NlsGge.Signed.evenSeries σ
  let : Fact (∀ ξ, 0 < S ξ) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos hp0 hσ⟩
  let H := NlsGge.Probability.CMPhysicalAmbient S L 1
  let f : H → ℤ → ℂ := NlsGge.Probability.cmPhysicalCoefficients S L 1
  let R : H → SmoothPeriodic L :=
    fun c => smoothFromCoefficients hp0 hb hσ 1 hL c
  have hf : MeasurableEmbedding f :=
    NlsGge.Probability.measurableEmbedding_cmPhysicalCoefficients S L 1
  have hRm : Measurable R := measurable_smoothFromCoefficients hp0 hb hσ 1 hL
  obtain ⟨U, hU, hUf⟩ := hf.exists_measurable_extend hRm (fun _ => ⟨R 0⟩)
  let μ : Measure (ℤ → ℂ) := fourierCoordinateLaw S L
  have hrange : ∀ᵐ z ∂μ, z ∈ Set.range f :=
    NlsGge.Probability.ae_cmPhysicalCoefficients_range S L hL 1 (by norm_num)
  have hsample : ∀ᵐ z ∂μ, smoothFourierCoefficients L (U z) = z ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun N y => iteratedDeriv k (fourierPartial L N z) y)
        (iteratedDeriv k (U z).val.toFun) atTop (Set.Icc 0 L) := by
    filter_upwards [hrange] with z hz
    obtain ⟨c, rfl⟩ := hz
    have hUfc : U (f c) = R c := congrFun hUf c
    rw [hUfc]
    exact ⟨smoothFromCoefficients_fourier hp0 hb hσ 1 hL c,
      fun k => smoothFromCoefficients_uniform_derivatives hp0 hb hσ 1 hL c k⟩
  have hsection : (fun z => smoothFourierCoefficients L (U z)) =ᵐ[μ] id :=
    hsample.mono fun z hz => hz.1
  have hmaps : (μ.map U).map (smoothFourierCoefficients L) = μ := by
    rw [Measure.map_map (measurable_smoothFourierCoefficients L) hU]
    exact (Measure.map_congr hsection).trans (Measure.map_id)
  have hprobμ : IsProbabilityMeasure μ := by
    dsimp only [μ, fourierCoordinateLaw]
    infer_instance
  let : IsProbabilityMeasure μ := hprobμ
  refine ⟨measurable_smoothFourierCoefficients L, μ.map U,
    ⟨inferInstance, hmaps, U, hU, rfl, hsample⟩, ?_⟩
  intro γ hγ
  have hγmap : γ.map (smoothFourierCoefficients L) = μ := hγ.2.1
  have hγsection : ∀ᵐ z ∂γ.map (smoothFourierCoefficients L),
      smoothFourierCoefficients L (U z) = z := by
    rw [hγmap]
    exact hsection
  have hinverse : (fun u => U (smoothFourierCoefficients L u)) =ᵐ[γ] id :=
    (ae_of_ae_map (measurable_smoothFourierCoefficients L).aemeasurable hγsection).mono
      (fun u hu => smoothFourierCoefficients_injective L hL hu)
  have hrecover : μ.map U = γ := by
    rw [← hγmap, Measure.map_map hU (measurable_smoothFourierCoefficients L)]
    exact (Measure.map_congr hinverse).trans (Measure.map_id)
  exact hrecover.symm

section PhysicalSobolev

open NlsGge.InfiniteVolume

theorem smoothFourierCoefficients_eq_sqrt_mul_coeffOn
    (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (n : ℤ) :
    smoothFourierCoefficients L u n =
      (Real.sqrt L : ℂ) * fourierCoeffOn hL u.val.toFun n := by
  rw [fourierCoeffOn_eq_integral u.val.toFun n hL, sub_zero, Complex.real_smul]
  have hint : (∫ x in (0 : ℝ)..L,
      fourier (-n) (x : AddCircle L) • u.val.toFun x) =
      ∫ x in (0 : ℝ)..L, u.val.toFun x *
        Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 1
    simp only [fourier_coe_apply]
    congr 1
    dsimp only [physicalFrequency]
    push_cast
    ring
  rw [hint]
  have hsq : (Real.sqrt L : ℂ) ^ 2 = (L : ℂ) := by exact_mod_cast Real.sq_sqrt hL.le
  have hs0 : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  dsimp only [smoothFourierCoefficients]
  rw [← mul_assoc]
  congr 1
  push_cast
  field_simp
  rw [← hsq]

def smoothIterated (L : ℝ) (u : SmoothPeriodic L) (k : ℕ) : SmoothPeriodic L :=
  ⟨SmoothField.ofContDiff (iteratedDeriv k u.val.toFun)
      (by rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv k (smoothPeriodic_contDiff L u)),
    NlsGge.Atomic.LIB002.SmoothPeriodicTest.periodic_iteratedDeriv
      u.val.toFun (smoothPeriodic_contDiff L u) u.property k⟩

theorem smoothFourierCoefficients_iterated (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) (k : ℕ) (n : ℤ) :
    smoothFourierCoefficients L (smoothIterated L u k) n =
      (Complex.I * (physicalFrequency L n : ℂ)) ^ k * smoothFourierCoefficients L u n := by
  rw [smoothFourierCoefficients_eq_sqrt_mul_coeffOn L hL,
    smoothFourierCoefficients_eq_sqrt_mul_coeffOn L hL]
  change (Real.sqrt L : ℂ) * fourierCoeffOn hL (iteratedDeriv k u.val.toFun) n = _
  rw [NlsGge.Atomic.LIB002.fourierCoeffOn_iteratedDeriv_of_smooth_periodic hL
    u.val.toFun (smoothPeriodic_contDiff L u) u.property]
  have hmult : NlsGge.Atomic.LIB002.fourierMultiplier L n =
      Complex.I * (physicalFrequency L n : ℂ) := by
    dsimp only [NlsGge.Atomic.LIB002.fourierMultiplier, physicalFrequency]
    push_cast
    ring
  rw [hmult]
  ring

theorem smoothFourierCoefficients_parseval (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    HasSum (fun n : ℤ => ‖smoothFourierCoefficients L u n‖ ^ 2)
      (∫ x in (0 : ℝ)..L, ‖u.val.toFun x‖ ^ 2) := by
  have hu : MemLp u.val.toFun 2 (volume.restrict (Set.Ioc (0 : ℝ) L)) :=
    (memLp_two_iff_integrable_sq_norm (smoothPeriodic_contDiff L u).continuous.aestronglyMeasurable).mpr
      ((smoothPeriodic_derivative_integrable L u 0).1)
  have hparseval := (hasSum_sq_fourierCoeffOn hL hu).mul_left L
  change HasSum _ (L * ((L - 0)⁻¹ *
    (∫ x in (0 : ℝ)..L, ‖u.val.toFun x‖ ^ 2))) at hparseval
  simp only [sub_zero, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hparseval
  convert hparseval using 1
  funext n
  rw [smoothFourierCoefficients_eq_sqrt_mul_coeffOn L hL, norm_mul, mul_pow]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L),
    Real.sq_sqrt hL.le]

theorem smoothFourierCoefficients_moment (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) (k : ℕ) :
    HasSum (fun n : ℤ => (physicalFrequency L n ^ 2) ^ k *
      ‖smoothFourierCoefficients L u n‖ ^ 2)
      (∫ x in (0 : ℝ)..L, ‖iteratedDeriv k u.val.toFun x‖ ^ 2) := by
  have hsum := smoothFourierCoefficients_parseval L hL (smoothIterated L u k)
  change HasSum _ (∫ x in (0 : ℝ)..L, ‖iteratedDeriv k u.val.toFun x‖ ^ 2) at hsum
  apply hsum.congr_fun
  intro n
  symm
  rw [smoothFourierCoefficients_iterated L hL, norm_mul, mul_pow, norm_pow]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [← pow_mul, mul_comm k 2, pow_mul, sq_abs]

theorem smoothFourierCoefficients_sobolev_hasSum (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) (m : ℕ) :
    HasSum (fun n : ℤ => physicalSobolevWeight L m n *
      ‖smoothFourierCoefficients L u n‖ ^ 2)
      (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) *
        ∫ t in (0 : ℝ)..L, ‖iteratedDeriv k u.val.toFun t‖ ^ 2) := by
  have hs := hasSum_sum (s := Finset.range (m + 1))
    (fun k hk => (smoothFourierCoefficients_moment L hL u k).mul_left (Nat.choose m k : ℝ))
  convert hs using 1
  funext n
  have hw : physicalSobolevWeight L m n =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * (physicalFrequency L n ^ 2) ^ k := by
    simpa [physicalSobolevWeight, add_comm, mul_comm] using
      (add_pow (physicalFrequency L n ^ 2) (1 : ℝ) m)
  rw [hw, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring

def smoothPartial (L : ℝ) (hL : 0 < L) (N : ℕ) (z : ℤ → ℂ) : SmoothPeriodic L := by
  have hcd : ContDiff ℝ ∞ (fourierPartial L N z) := by
    rw [fourierPartial_eq_sum_fourierTerm]
    exact ContDiff.sum (fun n hn => fourierTerm_contDiff L _ n)
  refine ⟨SmoothField.ofContDiff (fourierPartial L N z) hcd, ?_⟩
  intro x
  change fourierPartial L N z (x + L) = fourierPartial L N z x
  rw [fourierPartial_eq_sum_fourierTerm]
  apply Finset.sum_congr rfl
  intro n hn
  exact fourierTerm_periodic hL _ n x

theorem periodicFourierCoeff_fourierTerm (L : ℝ) (hL : 0 < L) (a : ℂ) (n m : ℤ) :
    periodicFourierCoeff L (fourierTerm L a n) m = if n = m then a else 0 := by
  unfold periodicFourierCoeff
  have heq : (fun x : ℝ => fourierTerm L a n x *
      Complex.exp (-(Complex.I * (freq L m : ℂ) * (x : ℂ)))) =
      fun x : ℝ => (a * (Real.sqrt L : ℂ)⁻¹) *
        (Complex.exp (Complex.I * (freq L n : ℂ) * (x : ℂ)) *
          Complex.exp (-(Complex.I * (freq L m : ℂ) * (x : ℂ)))) := by
    funext x
    unfold fourierTerm
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_mode_orth hL]
  split_ifs with h
  · have hsq : (Real.sqrt L : ℂ) ^ 2 = (L : ℂ) := by exact_mod_cast Real.sq_sqrt hL.le
    have hs0 : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
    rw [← hsq]
    field_simp
  · ring

theorem smoothPartial_fourier (L : ℝ) (hL : 0 < L) (N : ℕ) (z : ℤ → ℂ) (m : ℤ) :
    smoothFourierCoefficients L (smoothPartial L hL N z) m =
      if m ∈ NlsGge.Pilot.symmetricModes N then z m else 0 := by
  classical
  rw [smoothFourierCoefficients_eq_periodicFourierCoeff]
  change periodicFourierCoeff L (fourierPartial L N z) m = _
  rw [fourierPartial_eq_sum_fourierTerm]
  unfold periodicFourierCoeff
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    have hterm (n : ℤ) : (Real.sqrt L : ℂ)⁻¹ *
        (∫ x in (0 : ℝ)..L, fourierTerm L (z n) n x *
          Complex.exp (-(Complex.I * (freq L m : ℂ) * (x : ℂ)))) =
        if n = m then z n else 0 := periodicFourierCoeff_fourierTerm L hL (z n) n m
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
  · intro n hn
    exact ((fourierTerm_contDiff L (z n) n).continuous.mul
      (by fun_prop)).intervalIntegrable 0 L

def physicalSobolevEmbedding (L : ℝ) (hL : 0 < L) (m : ℕ)
    (u : SmoothPeriodic L) : PeriodicSobolev L m :=
  ⟨smoothFourierCoefficients L u,
    (NlsGge.Pilot.weightedCoordinates_mem_l2_iff (physicalSobolevWeight L m)
      (fun n => (physicalSobolevWeight_pos L m).out n |>.le) _).mpr
      (smoothFourierCoefficients_sobolev_hasSum L hL u m).summable⟩

theorem physicalSobolevEmbedding_partial (L : ℝ) (hL : 0 < L) (m N : ℕ)
    (v : PeriodicSobolev L m) :
    physicalSobolevEmbedding L hL m (smoothPartial L hL N (show NlsGge.Pilot.WeightedHilbert (physicalSobolevWeight L m) from v).val) =
      NlsGge.Pilot.weightedRealProjectionContinuous (physicalSobolevWeight L m)
        (NlsGge.Pilot.symmetricModes N) v := by
  apply Subtype.ext
  funext n
  exact (smoothPartial_fourier L hL N (show NlsGge.Pilot.WeightedHilbert (physicalSobolevWeight L m) from v).val n).trans
    (NlsGge.Pilot.weightedRealProjection_apply (physicalSobolevWeight L m)
      (NlsGge.Pilot.symmetricModes N) v n).symm

/-- The physical derivative norm identifies the dense smooth subspace of the
coefficient Hilbert completion, with the actual physical Fourier projections. -/
theorem physicalSobolev_characterization (L : ℝ) (hL : 0 < L) :
    (∀ (u : SmoothPeriodic L) (k : ℕ),
      IntervalIntegrable (fun t => ‖iteratedDeriv k u.val.toFun t‖ ^ 2) volume 0 L) ∧
    ∀ m : ℕ, ∃ J : SmoothPeriodic L → PeriodicSobolev L m,
      (∀ u : SmoothPeriodic L,
        (show NlsGge.Pilot.WeightedHilbert (physicalSobolevWeight L m) from J u).val =
          smoothFourierCoefficients L u) ∧
      DenseRange J ∧
      (∀ u : SmoothPeriodic L, ‖J u‖ ^ 2 =
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) *
          ∫ t in (0 : ℝ)..L, ‖iteratedDeriv k u.val.toFun t‖ ^ 2) ∧
      (∀ (u : SmoothPeriodic L) (N : ℕ), ∃ uN : SmoothPeriodic L,
        uN.val.toFun = fourierPartial L N (smoothFourierCoefficients L u) ∧
        J uN = NlsGge.Pilot.weightedRealProjectionContinuous
          (physicalSobolevWeight L m) (NlsGge.Pilot.symmetricModes N) (J u)) := by
  refine ⟨fun u k => smoothPeriodic_derivative_integrable L u k, fun m =>
    ⟨physicalSobolevEmbedding L hL m, fun _ => rfl, ?_, ?_, ?_⟩⟩
  · intro v
    have ht : Tendsto (fun N : ℕ => NlsGge.Pilot.weightedRealProjectionContinuous
        (physicalSobolevWeight L m) (NlsGge.Pilot.symmetricModes N) v) atTop (𝓝 v) :=
      NlsGge.Pilot.weightedProjection_tendsto (physicalSobolevWeight L m) v
    apply isClosed_closure.mem_of_tendsto ht
    exact Eventually.of_forall fun N => subset_closure
      ⟨smoothPartial L hL N (show NlsGge.Pilot.WeightedHilbert (physicalSobolevWeight L m) from v).val, physicalSobolevEmbedding_partial L hL m N v⟩
  · intro u
    have hn := NlsGge.Pilot.weightedHilbert_norm_sq (physicalSobolevWeight L m)
      (show NlsGge.Pilot.WeightedHilbert (physicalSobolevWeight L m) from
        physicalSobolevEmbedding L hL m u)
    exact hn.trans (smoothFourierCoefficients_sobolev_hasSum L hL u m).tsum_eq
  · intro u N
    exact ⟨smoothPartial L hL N (smoothFourierCoefficients L u), rfl,
      physicalSobolevEmbedding_partial L hL m N (physicalSobolevEmbedding L hL m u)⟩

end PhysicalSobolev

/-- The physical periodic Gaussian on actual smooth fields. The same-series
existence and uniqueness theorem is proved before making this choice. -/
def physicalGaussianLaw (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : NlsGge.Signed.IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    Measure (SmoothPeriodic L) :=
  Classical.choose (physicalGaussianLaw_existsUnique p b hp hb σ hσ L hL).2.exists

theorem physicalGaussianLaw_characterization (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : NlsGge.Signed.IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    IsProbabilityMeasure (physicalGaussianLaw p b hp hb σ hσ L hL) ∧
    (physicalGaussianLaw p b hp hb σ hσ L hL).map (smoothFourierCoefficients L) =
      fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L ∧
    ∃ U : (ℤ → ℂ) → SmoothPeriodic L,
      Measurable U ∧ (fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L).map U =
        physicalGaussianLaw p b hp hb σ hσ L hL ∧
      (∀ᵐ z ∂fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L,
        smoothFourierCoefficients L (U z) = z ∧
        ∀ k : ℕ, TendstoUniformlyOn
          (fun N y => iteratedDeriv k (fourierPartial L N z) y)
          (iteratedDeriv k (U z).val.toFun) atTop (Set.Icc 0 L)) :=
  Classical.choose_spec (physicalGaussianLaw_existsUnique p b hp hb σ hσ L hL).2.exists

/-- The Fourier pushforward alone determines the smooth-field law, independently
of any choice of reconstruction or Hilbert support presentation. -/
theorem physicalGaussianLaw_unique (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : NlsGge.Signed.IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (γ : Measure (SmoothPeriodic L))
    (hγ : γ.map (smoothFourierCoefficients L) = fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L) :
    γ = physicalGaussianLaw p b hp hb σ hσ L hL := by
  obtain ⟨_, _, U, hU, hmapU, hsample⟩ := physicalGaussianLaw_characterization p b hp hb σ hσ L hL
  have hsection : ∀ᵐ z ∂γ.map (smoothFourierCoefficients L),
      smoothFourierCoefficients L (U z) = z := by
    rw [hγ]
    exact hsample.mono fun z hz => hz.1
  have hinverse : (fun u => U (smoothFourierCoefficients L u)) =ᵐ[γ] id :=
    (ae_of_ae_map (measurable_smoothFourierCoefficients L).aemeasurable hsection).mono
      (fun u hu => smoothFourierCoefficients_injective L hL hu)
  have hrecover : (fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L).map U = γ := by
    rw [← hγ, Measure.map_map hU (measurable_smoothFourierCoefficients L)]
    exact (Measure.map_congr hinverse).trans Measure.map_id
  exact hrecover.symm.trans hmapU


/-- The chosen smooth law transports to ANY weighted realization of its same
Fourier-coordinate law. Weighted membership is asserted only almost everywhere. -/
theorem physicalGaussianLaw_weighted_transport
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : NlsGge.Signed.IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : (1 : ℝ) / 2 < s)
    [Fact (∀ ξ : ℝ, 0 < NlsGge.Signed.evenSeries σ ξ)]
    (Γ : Measure (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s))
    (hΓ : Γ.map (NlsGge.Probability.cmPhysicalCoefficients
      (NlsGge.Signed.evenSeries σ) L s) =
        fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L) :
    ∃ K : SmoothPeriodic L → GaussianHilbert (NlsGge.Signed.evenSeries σ) L s,
      Measurable K ∧ (physicalGaussianLaw p b hp hb σ hσ L hL).map K = Γ ∧
      (∀ᵐ u ∂physicalGaussianLaw p b hp hb σ hσ L hL,
        NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (K u) =
          smoothFourierCoefficients L u) := by
  let S := NlsGge.Signed.evenSeries σ
  let f := NlsGge.Probability.cmPhysicalCoefficients S L s
  have hf : MeasurableEmbedding f :=
    NlsGge.Probability.measurableEmbedding_cmPhysicalCoefficients S L s
  let K := hf.invFun ∘ smoothFourierCoefficients L
  have hK : Measurable K := hf.measurable_invFun.comp (measurable_smoothFourierCoefficients L)
  have hγ := (physicalGaussianLaw_characterization p b hp hb σ hσ L hL).2.1
  have hrange : ∀ᵐ z ∂(physicalGaussianLaw p b hp hb σ hσ L hL).map
      (smoothFourierCoefficients L), z ∈ Set.range f := by
    rw [hγ]
    exact NlsGge.Probability.ae_cmPhysicalCoefficients_range S L hL s hs
  have hsample : ∀ᵐ u ∂physicalGaussianLaw p b hp hb σ hσ L hL,
      f (K u) = smoothFourierCoefficients L u := by
    filter_upwards [ae_of_ae_map (measurable_smoothFourierCoefficients L).aemeasurable hrange] with u hu
    obtain ⟨x, hx⟩ := hu
    dsimp only [K, Function.comp_def]
    rw [← hx, hf.leftInverse_invFun x]
  refine ⟨K, hK, ?_, hsample⟩
  apply hf.map_injective
  rw [Measure.map_map hf.measurable hK]
  exact (Measure.map_congr hsample).trans (hγ.trans hΓ.symm)


/-- The actual chosen smooth Gaussian and the SAME weighted Gaussian, together
with its centered real Gaussian law and actual real Cameron--Martin norm. -/
theorem physicalGaussianLaw_cameronMartin
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : NlsGge.Signed.IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : (1 : ℝ) / 2 < s) :
    ∃ hS : Fact (∀ ξ : ℝ, 0 < NlsGge.Signed.evenSeries σ ξ),
      letI : Fact (∀ ξ : ℝ, 0 < NlsGge.Signed.evenSeries σ ξ) := hS
      ∃ Γ : Measure (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s),
      ∃ K : SmoothPeriodic L → GaussianHilbert (NlsGge.Signed.evenSeries σ) L s,
        IsProbabilityMeasure Γ ∧ Measurable K ∧
        (physicalGaussianLaw p b hp hb σ hσ L hL).map K = Γ ∧
        (∀ᵐ u ∂physicalGaussianLaw p b hp hb σ hσ L hL,
          NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (K u) =
            smoothFourierCoefficients L u) ∧
        Γ.map (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s) =
          fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L ∧
        ∃ hG : IsGaussian Γ,
        (letI : IsGaussian Γ := hG;
        (∀ Λ : GaussianHilbert (NlsGge.Signed.evenSeries σ) L s →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0) ∧
        (∀ n : ℤ,
          Γ.map (fun x => (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s x n).re) =
              gaussianReal 0 (Real.toNNReal (1 / (2 * (NlsGge.Signed.evenSeries σ) (physicalFrequency L n)))) ∧
          Γ.map (fun x => (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s x n).im) =
              gaussianReal 0 (Real.toNNReal (1 / (2 * (NlsGge.Signed.evenSeries σ) (physicalFrequency L n))))) ∧
        (∀ h : @NlsGge.Probability.CameronMartinSpace (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ Γ hG,
          Summable (fun n : ℤ => (NlsGge.Signed.evenSeries σ) (physicalFrequency L n) *
            ‖NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (@NlsGge.Probability.cameronMartinInclusion (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ _ _ Γ hG h) n‖ ^ 2) ∧
          @NlsGge.Probability.cameronMartinNormSq (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ Γ hG h =
            2 * ∑' n : ℤ, (NlsGge.Signed.evenSeries σ) (physicalFrequency L n) *
              ‖NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (@NlsGge.Probability.cameronMartinInclusion (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ _ _ Γ hG h) n‖ ^ 2 ∧
          ENNReal.ofReal (@NlsGge.Probability.cameronMartinNormSq (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ Γ hG h) =
            physicalCMEnergy (NlsGge.Signed.evenSeries σ) L (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (@NlsGge.Probability.cameronMartinInclusion (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ _ _ Γ hG h))) ∧
        (∀ x : GaussianHilbert (NlsGge.Signed.evenSeries σ) L s,
          x ∈ Set.range (@NlsGge.Probability.cameronMartinInclusion (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ _ _ Γ hG) ↔
            physicalCMEnergy (NlsGge.Signed.evenSeries σ) L (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s x) < ⊤)) := by
  let S := NlsGge.Signed.evenSeries σ
  let hS : Fact (∀ ξ : ℝ, 0 < S ξ) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hσ⟩
  letI : Fact (∀ ξ : ℝ, 0 < S ξ) := hS
  obtain ⟨Γ, ⟨hprob, hΓ, hCM⟩, _⟩ :=
    NlsGge.Probability.physicalFourierGaussian_existsUnique_cameronMartin S L hL s hs
  obtain ⟨K, hK, hmap, hsample⟩ :=
    physicalGaussianLaw_weighted_transport p b hp hb σ hσ L hL s hs Γ hΓ
  exact ⟨hS, Γ, K, hprob, hK, hmap, hsample, hΓ, hCM⟩

end NlsGge.Signed.Periodic
