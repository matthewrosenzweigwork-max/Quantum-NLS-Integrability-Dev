import NlsGge.InfiniteVolume.Specification.CollarLocality
import NlsGge.InfiniteVolume.Fields.SupportedEnergySeries
import NlsGge.InfiniteVolume.Fields.LocalizationSymbols
import NlsGge.InfiniteVolume.Specification.GaussianClass
import NlsGge.InfiniteVolume.Specification.Exterior
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Specification.HSACarrierEqualities
import NlsGge.Signed.PeriodicGaussian

/-!
SP-03 collar Markov decomposition (author `signed2`), module 2/ : energy locality in the Cameron--Martin space.
Contains only the new declarations of the former part 3b; the analytic lemmas of part 3a are imported from
`CollarLocality` and the coefficient-series lemmas from the built `SupportedEnergySeries` (no copies).
Uncertified dependencies: `HSACarrierEqualities`, `KernelDefinitions`.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal
noncomputable section

namespace NlsGge.Specification.SP03

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability
open NlsGge.Thermodynamic.GaussianLocalization



/-! ### Fourier energy as a derivative series for smooth periodic fields -/

/-- `q_j(u) = ∫_0^L ‖u^{(j)}‖²`. -/
def derivMoment (L : ℝ) (u : SmoothPeriodic L) (j : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u.val.toFun x‖ ^ 2

theorem derivMoment_nonneg {L : ℝ} (hL : 0 < L) (u : SmoothPeriodic L) (j : ℕ) :
    0 ≤ derivMoment L u j :=
  intervalIntegral.integral_nonneg hL.le (fun _ _ => by positivity)

theorem hasSum_derivMoment {L : ℝ} (hL : 0 < L) (u : SmoothPeriodic L) (j : ℕ) :
    HasSum (fun n : ℤ => freq L n ^ (2 * j) * ‖smoothFourierCoefficients L u n‖ ^ 2)
      (derivMoment L u j) := by
  have h := smoothFourierCoefficients_moment L hL u j
  refine h.congr_fun ?_
  intro n
  simp only [freq, physicalFrequency, pow_mul]

theorem energy_of_abs {p b : ℝ} (hp : 0 < p) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    {L : ℝ} (hL : 0 < L) (u : SmoothPeriodic L)
    (habs : Summable (fun j : ℕ => |sc j| * derivMoment L u j)) :
    Summable (fun n : ℤ => evenSeries sc (freq L n) * ‖smoothFourierCoefficients L u n‖ ^ 2) ∧
      0 ≤ ∑' j : ℕ, sc j * derivMoment L u j ∧
      physicalCMEnergy (evenSeries sc) L (smoothFourierCoefficients L u) =
        ENNReal.ofReal (2 * ∑' j : ℕ, sc j * derivMoment L u j) :=
  convex_energy_of_absolute_moments hp hsc L (smoothFourierCoefficients L u)
    (derivMoment L u) (hasSum_derivMoment hL u) habs

theorem abs_of_energy {p b : ℝ} (hp : 0 < p) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    {L : ℝ} (hL : 0 < L) (u : SmoothPeriodic L)
    (hs : Summable (fun n : ℤ => evenSeries sc (freq L n) * ‖smoothFourierCoefficients L u n‖ ^ 2)) :
    Summable (fun j : ℕ => |sc j| * derivMoment L u j) :=
  summable_absolute_moments hp hsc L (smoothFourierCoefficients L u) (derivMoment L u)
    (hasSum_derivMoment hL u) hs

theorem smoothFourierCoefficients_add (L : ℝ) (u v w : SmoothPeriodic L)
    (hw : ∀ x, w.val.toFun x = u.val.toFun x + v.val.toFun x) :
    smoothFourierCoefficients L w = smoothFourierCoefficients L u + smoothFourierCoefficients L v := by
  funext n
  unfold smoothFourierCoefficients
  have hcu := (smoothPeriodic_contDiff L u).continuous
  have hcv := (smoothPeriodic_contDiff L v).continuous
  have hint : ∀ f : ℝ → ℂ, Continuous f → IntervalIntegrable (fun x : ℝ =>
      f x * Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)) MeasureTheory.volume 0 L :=
    fun f hf => (hf.mul (by fun_prop)).intervalIntegrable _ _
  have e : (fun x : ℝ => w.val.toFun x * Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)) =
      fun x => u.val.toFun x * Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I) +
        v.val.toFun x * Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I) := by
    funext x; rw [hw x]; ring
  rw [e, intervalIntegral.integral_add (hint _ hcu) (hint _ hcv)]
  simp only [Pi.add_apply]
  ring

theorem derivMoment_add {L : ℝ} (hL : 0 < L) (u v w : SmoothPeriodic L)
    {U₁ U₂ : Set ℝ} (h1 : IsOpen U₁) (h2 : IsOpen U₂) (hcover : ∀ x, x ∈ U₁ ∨ x ∈ U₂)
    (hv0 : ∀ x ∈ U₁, v.val.toFun x = 0) (hu0 : ∀ x ∈ U₂, u.val.toFun x = 0)
    (hw : ∀ x, w.val.toFun x = u.val.toFun x + v.val.toFun x) (j : ℕ) :
    derivMoment L w j = derivMoment L u j + derivMoment L v j := by
  unfold derivMoment
  have hfun : w.val.toFun = fun y => u.val.toFun y + v.val.toFun y := funext hw
  rw [← intervalIntegral.integral_add (smoothPeriodic_derivative_integrable L u j)
    (smoothPeriodic_derivative_integrable L v j)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only
  rw [hfun]
  exact sq_norm_iteratedDeriv_add_of_cover h1 h2 hcover hv0 hu0 j x

theorem derivMoment_le_of_piece {L : ℝ} (hL : 0 < L) (f g : SmoothPeriodic L)
    {U₁ U₂ : Set ℝ} (hcover : ∀ x, x ∈ U₁ ∨ x ∈ U₂)
    (hg1 : ∀ (j : ℕ) (x : ℝ), x ∈ U₁ → iteratedDeriv j g.val.toFun x = iteratedDeriv j f.val.toFun x)
    (hg2 : ∀ (j : ℕ) (x : ℝ), x ∈ U₂ → iteratedDeriv j g.val.toFun x = 0) (j : ℕ) :
    derivMoment L g j ≤ derivMoment L f j := by
  unfold derivMoment
  apply intervalIntegral.integral_mono_on hL.le (smoothPeriodic_derivative_integrable L g j)
    (smoothPeriodic_derivative_integrable L f j)
  intro x _
  rcases hcover x with hx | hx
  · rw [hg1 j x hx]
  · rw [hg2 j x hx]; simp

/-! ### The Cameron--Martin data of the physical Gaussian, as a property bundle -/

/-- Exactly the CM conclusions of `physicalGaussianLaw_cameronMartin` (at `s = 1`) that the
locality argument consumes: finite precision energy, the real norm formula with the factor
two, its extended-energy form, and the range characterization. -/
structure CMData (S : ℝ → ℝ) [Fact (∀ ξ : ℝ, 0 < S ξ)] (L : ℝ)
    (Γ : Measure (GaussianHilbert S L 1))
    [hG : @IsGaussian (GaussianHilbert S L 1) _ _
      (inferInstance : NormedSpace ℝ (GaussianHilbert S L 1)).toModule _ Γ] : Prop where
  summ : ∀ h : CameronMartinSpace Γ,
    Summable (fun n : ℤ => S (physicalFrequency L n) *
      ‖cmPhysicalCoefficients S L 1 (cameronMartinInclusion Γ h) n‖ ^ 2)
  normSq : ∀ h : CameronMartinSpace Γ, cameronMartinNormSq Γ h =
    2 * ∑' n : ℤ, S (physicalFrequency L n) *
      ‖cmPhysicalCoefficients S L 1 (cameronMartinInclusion Γ h) n‖ ^ 2
  ofReal : ∀ h : CameronMartinSpace Γ, ENNReal.ofReal (cameronMartinNormSq Γ h) =
    physicalCMEnergy S L (cmPhysicalCoefficients S L 1 (cameronMartinInclusion Γ h))
  range : ∀ x : GaussianHilbert S L 1,
    x ∈ Set.range (cameronMartinInclusion Γ) ↔
      physicalCMEnergy S L (cmPhysicalCoefficients S L 1 x) < ⊤

section CM

variable {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
  {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
  [hS : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ)]
  {L : ℝ} (hL : 0 < L)
  (Γ : Measure (GaussianHilbert (evenSeries sc) L 1))
  [hG : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
    (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ]

/-- The smooth periodic field of a Cameron--Martin vector. -/
def fld (h : CameronMartinSpace Γ) : SmoothPeriodic L :=
  hilbertSmooth hp hb hsc 1 hL (cameronMartinInclusion Γ h)

theorem fld_fourier (h : CameronMartinSpace Γ) :
    smoothFourierCoefficients L (fld hp hb hsc hL Γ h) =
      cmPhysicalCoefficients (evenSeries sc) L 1 (cameronMartinInclusion Γ h) :=
  hilbertSmooth_fourier hp hb hsc 1 hL _

include hS in
theorem hilbertSmooth_add_apply (x y : GaussianHilbert (evenSeries sc) L 1) (z : ℝ) :
    (hilbertSmooth hp hb hsc 1 hL (x + y)).val.toFun z =
      (hilbertSmooth hp hb hsc 1 hL x).val.toFun z +
        (hilbertSmooth hp hb hsc 1 hL y).val.toFun z := by
  let u := hilbertSmooth hp hb hsc 1 hL x
  let v := hilbertSmooth hp hb hsc 1 hL y
  let s : SmoothPeriodic L :=
    ⟨SmoothField.ofContDiff (fun t => u.val.toFun t + v.val.toFun t)
      ((smoothPeriodic_contDiff L u).add (smoothPeriodic_contDiff L v)),
      fun t => by
        change u.val.toFun (t + L) + v.val.toFun (t + L) = u.val.toFun t + v.val.toFun t
        rw [u.property t, v.property t]⟩
  have hs : smoothFourierCoefficients L s =
      smoothFourierCoefficients L u + smoothFourierCoefficients L v :=
    smoothFourierCoefficients_add L u v s (fun _ => rfl)
  have hcoef : smoothFourierCoefficients L (hilbertSmooth hp hb hsc 1 hL (x + y)) =
      smoothFourierCoefficients L s := by
    rw [hilbertSmooth_fourier, hs, hilbertSmooth_fourier, hilbertSmooth_fourier]
    rfl
  have := smoothFourierCoefficients_injective L hL hcoef
  exact congrArg (fun w : SmoothPeriodic L => w.val.toFun z) this

variable {Γ}

theorem normSq_eq_moments (hd : CMData (evenSeries sc) L Γ) (h : CameronMartinSpace Γ) :
    Summable (fun j : ℕ => |sc j| * derivMoment L (fld hp hb hsc hL Γ h) j) ∧
      cameronMartinNormSq Γ h =
        2 * ∑' j : ℕ, sc j * derivMoment L (fld hp hb hsc hL Γ h) j := by
  have hc := fld_fourier hp hb hsc hL Γ h
  have hs : Summable (fun n : ℤ => evenSeries sc (freq L n) *
      ‖smoothFourierCoefficients L (fld hp hb hsc hL Γ h) n‖ ^ 2) := by
    rw [hc]; exact hd.summ h
  have habs := abs_of_energy hp hsc hL _ hs
  obtain ⟨-, hnn, he⟩ := energy_of_abs hp hsc hL _ habs
  refine ⟨habs, ?_⟩
  have h1 := hd.ofReal h
  rw [← hc, he] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (by unfold cameronMartinNormSq; positivity)
    (by linarith)).1 h1

theorem summable_sc_mul_derivMoment (hd : CMData (evenSeries sc) L Γ) (h : CameronMartinSpace Γ) :
    Summable (fun j : ℕ => sc j * derivMoment L (fld hp hb hsc hL Γ h) j) := by
  have habs := (normSq_eq_moments hp hb hsc hL hd h).1
  refine summable_abs_iff.mp ?_
  simpa [abs_mul, abs_of_nonneg (derivMoment_nonneg hL _ _)] using habs

/-- Energy locality: Cameron--Martin vectors whose fields vanish on the two members of an open
cover are orthogonal. -/
theorem inner_eq_zero_of_cover (hd : CMData (evenSeries sc) L Γ) (a c : CameronMartinSpace Γ)
    {U₁ U₂ : Set ℝ} (h1 : IsOpen U₁) (h2 : IsOpen U₂) (hcover : ∀ x, x ∈ U₁ ∨ x ∈ U₂)
    (hc0 : ∀ x ∈ U₁, (fld hp hb hsc hL Γ c).val.toFun x = 0)
    (ha0 : ∀ x ∈ U₂, (fld hp hb hsc hL Γ a).val.toFun x = 0) :
    inner ℝ a c = 0 := by
  have hfld : ∀ z, (fld hp hb hsc hL Γ (a + c)).val.toFun z =
      (fld hp hb hsc hL Γ a).val.toFun z + (fld hp hb hsc hL Γ c).val.toFun z := by
    intro z
    unfold fld
    rw [map_add]
    exact hilbertSmooth_add_apply hp hb hsc hL _ _ z
  have hq : ∀ j, derivMoment L (fld hp hb hsc hL Γ (a + c)) j =
      derivMoment L (fld hp hb hsc hL Γ a) j + derivMoment L (fld hp hb hsc hL Γ c) j :=
    derivMoment_add hL _ _ _ h1 h2 hcover hc0 ha0 hfld
  have hA := (normSq_eq_moments hp hb hsc hL hd a).2
  have hC := (normSq_eq_moments hp hb hsc hL hd c).2
  have hS' := (normSq_eq_moments hp hb hsc hL hd (a + c)).2
  have hsA := summable_sc_mul_derivMoment hp hb hsc hL hd a
  have hsC := summable_sc_mul_derivMoment hp hb hsc hL hd c
  have hsum : cameronMartinNormSq Γ (a + c) = cameronMartinNormSq Γ a + cameronMartinNormSq Γ c := by
    rw [hS', hA, hC]
    simp_rw [hq, mul_add]
    rw [hsA.tsum_add hsC]
    ring
  have hn : ‖a + c‖ ^ 2 = ‖a‖ ^ 2 + 2 * inner ℝ a c + ‖c‖ ^ 2 := norm_add_sq_real a c
  unfold cameronMartinNormSq at hsum
  linarith

/-- Piece of a Cameron--Martin vector: the indicator of an open periodic set applied to its
field is again the field of a Cameron--Martin vector. -/
theorem exists_piece_vector (hd : CMData (evenSeries sc) L Γ) (h : CameronMartinSpace Γ)
    {U₁ U₂ : Set ℝ} (h1 : IsOpen U₁) (h2 : IsOpen U₂) (hcover : ∀ x, x ∈ U₁ ∨ x ∈ U₂)
    (hper : ∀ x, x + L ∈ U₁ ↔ x ∈ U₁)
    (hf0 : ∀ x, x ∈ U₁ → x ∈ U₂ → (fld hp hb hsc hL Γ h).val.toFun x = 0) :
    ∃ q : CameronMartinSpace Γ,
      ∀ x, (fld hp hb hsc hL Γ q).val.toFun x = U₁.indicator (fld hp hb hsc hL Γ h).val.toFun x := by
  obtain ⟨g, hg, hg1, hg2⟩ := exists_periodic_piece (fld hp hb hsc hL Γ h) h1 h2 hcover hper hf0
  have habsf := (normSq_eq_moments hp hb hsc hL hd h).1
  have habsg : Summable (fun j : ℕ => |sc j| * derivMoment L g j) :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (abs_nonneg _) (derivMoment_nonneg hL _ _))
      (fun j => mul_le_mul_of_nonneg_left (derivMoment_le_of_piece hL _ g hcover hg1 hg2 j)
        (abs_nonneg _)) habsf
  obtain ⟨hsg, -, hEg⟩ := energy_of_abs hp hsc hL g habsg
  -- the coefficient sequence of `g` lies in the Gaussian Hilbert space
  have hsa : Summable (fun n : ℤ => cmPhysicalAmbientWeight (evenSeries sc) L 1 n *
      ‖smoothFourierCoefficients L g n‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun n => by
      exact mul_nonneg ((cmPhysicalAmbientWeight_pos (evenSeries sc) L 1).out n).le (sq_nonneg _))
      (fun n => ?_) hsg
    change evenSeries sc (freq L n) * (1 + freq L n ^ 2) ^ (-(1 : ℝ)) * _ ≤ _
    have hr : (1 + freq L n ^ 2) ^ (-(1 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (freq L n)]) (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hsc.evenSeries_pos hp _).le hr) (sq_nonneg _)
  have hrange : smoothFourierCoefficients L g ∈ Set.range (cmPhysicalCoefficients (evenSeries sc) L 1) := by
    rw [cmPhysicalCoefficients_range]
    exact hsa
  obtain ⟨x, hx⟩ := hrange
  have hxCM : x ∈ Set.range (cameronMartinInclusion Γ) := by
    rw [hd.range]
    rw [hx, hEg]
    exact ENNReal.ofReal_lt_top
  obtain ⟨q, hq⟩ := hxCM
  refine ⟨q, fun z => ?_⟩
  have hfq : fld hp hb hsc hL Γ q = g := by
    unfold fld
    rw [hq]
    exact hilbertSmooth_eq_of_fourier hp hb hsc 1 hL x g hx
  rw [hfq, hg z]

end CM

end NlsGge.Specification.SP03

