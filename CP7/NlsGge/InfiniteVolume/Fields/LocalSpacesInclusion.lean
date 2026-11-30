import NlsGge.InfiniteVolume.Fields.LocalSpacesFourierHelpers
import NlsGge.InfiniteVolume.Fields.LocalSpacesExhaustion
import NlsGge.InfiniteVolume.Fields.SmoothTopology
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
Continuity of the local weighted inclusion into the whole-line smooth topology.
The Fourier reconstruction is controlled by an explicit summable reciprocal
square-root weight, then cutoff coordinates localize the reconstruction to a
neighborhood of each point.
-/

set_option autoImplicit false
open Filter
open scoped ContDiff ENNReal Topology

namespace NlsGge.InfiniteVolume

lemma summable_inverse_freq_sq {T : ℝ} (hT : 0 < T) :
    Summable (fun n : ℤ => 1 / (freq T n ^ 2)) := by
  have hbase : Summable (fun n : ℤ =>
      (T / (2 * Real.pi)) ^ 2 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left _
  refine hbase.congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn, freq]
  · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    unfold freq
    field_simp [hnR, hT.ne', Real.pi_ne_zero]

/-- Convex-reference weights have summable inverse square-root frequency
moments of every order. The extra two powers leave an integrable `|n|⁻²`
majorant after taking square roots. -/
theorem summable_freqPow_div_sqrt_convexWeight {p b s : ℝ} {sc : ℕ → ℝ}
    (hp : 0 < p) (hb : 0 < b) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    {T : ℝ} (hT : 0 < T) (k : ℕ) :
    Summable (fun n : ℤ => |freq T n| ^ k /
      Real.sqrt ((convexSobolevWeight hp hsc s).toFun (freq T n))) := by
  let w : PositiveWeight := convexSobolevWeight hp hsc s
  have hr : Summable (fun n : ℤ =>
      freq T n ^ (2 * (k + 2)) / w.toFun (freq T n)) :=
    summable_pow_div_convexWeight hp hb hsc s hT (k + 2)
  have hinv := summable_inverse_freq_sq hT
  let bad : Set ℤ := {n | |freq T n| < 1}
  have hbad : bad.Finite := by
    refine (Set.finite_Icc (-(⌈T / (2 * Real.pi)⌉ : ℤ))
      (⌈T / (2 * Real.pi)⌉ : ℤ)).subset ?_
    intro n hn
    have hnsmall : |freq T n| < 1 := hn
    have hbound : |(n : ℝ)| < T / (2 * Real.pi) := by
      unfold freq at hnsmall
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hT, abs_of_pos Real.pi_pos] at hnsmall
      simp only [abs_two] at hnsmall
      have hmul : 2 * Real.pi * |(n : ℝ)| < T := (div_lt_one hT).1 hnsmall
      apply (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).2
      nlinarith [hmul]
    have hceil : T / (2 * Real.pi) ≤ (⌈T / (2 * Real.pi)⌉ : ℤ) := Int.le_ceil _
    have hbound' : |(n : ℝ)| ≤ (⌈T / (2 * Real.pi)⌉ : ℝ) := hbound.le.trans (by exact_mod_cast hceil)
    constructor
    · exact_mod_cast (abs_le.mp hbound').1
    · exact_mod_cast (abs_le.mp hbound').2
  refine Summable.of_norm_bounded_eventually (hinv.add hr) ?_
  filter_upwards [hbad.compl_mem_cofinite] with n hn
  have hξ : 1 ≤ |freq T n| := le_of_not_gt hn
  have hX : 1 ≤ freq T n ^ 2 := by nlinarith [sq_abs (freq T n)]
  have hw : 0 < w.toFun (freq T n) := w.pos _
  have hpow : freq T n ^ (2 * (k + 2)) =
      (freq T n ^ 2) ^ (k + 2) := by rw [pow_mul]
  have hrn : 0 ≤ freq T n ^ (2 * (k + 2)) / w.toFun (freq T n) := by
    rw [hpow]
    positivity
  have hroot : |freq T n| ^ k /
      Real.sqrt (w.toFun (freq T n)) =
      Real.sqrt (freq T n ^ (2 * (k + 2)) / w.toFun (freq T n)) /
        (freq T n ^ 2) := by
    have hXpos : 0 < freq T n ^ 2 := by nlinarith
    have hfreq : freq T n ≠ 0 := by
      intro h
      rw [h] at hXpos
      norm_num at hXpos
    apply (sq_eq_sq₀ (by positivity) (by positivity)).1
    simp only [div_pow, Real.sq_sqrt hw.le, Real.sq_sqrt hrn]
    rw [hpow]
    have habs : (|freq T n| ^ k) ^ 2 = (freq T n ^ 2) ^ k := by
      rw [← pow_mul, Nat.mul_comm k 2, pow_mul, sq_abs]
    rw [habs]
    have hsq : (freq T n ^ 2) ^ (k + 2) =
        (freq T n ^ 2) ^ k * (freq T n ^ 2) ^ 2 := by ring
    rw [hsq]
    field_simp [ne_of_gt hw, ne_of_gt hXpos, hfreq]
  have hsqrt : Real.sqrt
      (freq T n ^ (2 * (k + 2)) / w.toFun (freq T n)) ≤
      1 + freq T n ^ (2 * (k + 2)) / w.toFun (freq T n) := by
    have hs0 : 0 ≤ Real.sqrt
        (freq T n ^ (2 * (k + 2)) / w.toFun (freq T n)) := Real.sqrt_nonneg _
    have hs2 : (Real.sqrt
        (freq T n ^ (2 * (k + 2)) / w.toFun (freq T n))) ^ 2 =
        freq T n ^ (2 * (k + 2)) / w.toFun (freq T n) := Real.sq_sqrt hrn
    nlinarith
  have hden : 0 < freq T n ^ 2 := by nlinarith
  have hrdiv :
      (1 + freq T n ^ (2 * (k + 2)) / w.toFun (freq T n)) /
          (freq T n ^ 2) ≤
        1 / (freq T n ^ 2) +
          freq T n ^ (2 * (k + 2)) / w.toFun (freq T n) := by
    have hXle : 1 / (freq T n ^ 2) ≤ 1 := by
      rw [div_le_iff₀ hden]
      nlinarith
    have hrle :
        (freq T n ^ (2 * (k + 2)) / w.toFun (freq T n)) /
            (freq T n ^ 2) ≤
          freq T n ^ (2 * (k + 2)) / w.toFun (freq T n) := by
      exact (div_le_self hrn hX)
    calc
      (1 + freq T n ^ (2 * (k + 2)) / w.toFun (freq T n)) /
          (freq T n ^ 2) =
        1 / (freq T n ^ 2) +
          (freq T n ^ (2 * (k + 2)) / w.toFun (freq T n)) /
            (freq T n ^ 2) := by rw [add_div]
      _ ≤ 1 / (freq T n ^ 2) +
          freq T n ^ (2 * (k + 2)) / w.toFun (freq T n) :=
        add_le_add (le_refl _) hrle
  have hmain : |freq T n| ^ k /
      Real.sqrt (w.toFun (freq T n)) ≤
      1 / (freq T n ^ 2) +
        freq T n ^ (2 * (k + 2)) / w.toFun (freq T n) := by
    calc
      |freq T n| ^ k / Real.sqrt (w.toFun (freq T n)) =
          Real.sqrt (freq T n ^ (2 * (k + 2)) / w.toFun (freq T n)) /
            (freq T n ^ 2) := hroot
      _ ≤ (1 + freq T n ^ (2 * (k + 2)) / w.toFun (freq T n)) /
          (freq T n ^ 2) := div_le_div_of_nonneg_right hsqrt hden.le
      _ ≤ _ := hrdiv
  have hnonneg : 0 ≤ |freq T n| ^ k /
      Real.sqrt (w.toFun (freq T n)) := by positivity
  calc
    ‖|freq T n| ^ k / Real.sqrt (w.toFun (freq T n))‖ =
        |freq T n| ^ k / Real.sqrt (w.toFun (freq T n)) := by
          rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ ≤ _ := hmain

/-- A weighted Fourier coefficient is bounded by the Hilbert norm divided by
the square root of its frequency weight. -/
theorem weightedCircle_coeff_norm_le (w : PositiveWeight) {T : ℝ}
    (c : WeightedCircle w T) (n : ℤ) :
    ‖(c : ℤ → ℂ) n‖ ≤ ‖c‖ / Real.sqrt (w.toFun (freq T n)) := by
  let v : ℤ → ℝ := fun j => w.toFun (freq T j)
  haveI : Fact (∀ j : ℤ, 0 < v j) := ⟨fun j => w.pos _⟩
  have hcoord := lp.norm_apply_le_norm (p := (2 : ℝ≥0∞)) (by norm_num)
    (NlsGge.Pilot.weightedIsometry v c) n
  have hnorm : ‖NlsGge.Pilot.weightedIsometry v c‖ = ‖c‖ :=
    (NlsGge.Pilot.weightedIsometry v).norm_map c
  have hcoord' : ‖(NlsGge.Pilot.weightedIsometry v c) n‖ ≤ ‖c‖ :=
    hcoord.trans_eq hnorm
  have hraw : (c : ℤ → ℂ) n =
      (NlsGge.Pilot.weightedIsometry v c n) /
        (Real.sqrt (v n) : ℂ) := by
    rw [NlsGge.Pilot.weightedIsometry_apply]
    simp only [NlsGge.Pilot.weightedCoordinates, v]
    field_simp [ne_of_gt (Real.sqrt_pos.2 (w.pos (freq T n)))]
  have hsqrt : 0 < Real.sqrt (v n) := Real.sqrt_pos.2 (w.pos (freq T n))
  rw [hraw, norm_div]
  have hden : ‖(Real.sqrt (v n) : ℂ)‖ = Real.sqrt (v n) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hsqrt.le]
  rw [hden]
  exact div_le_div_of_nonneg_right hcoord' hsqrt.le

/-- Evaluation of a weighted circle at one Fourier mode is continuous. -/
theorem continuous_weightedCircle_coeff (w : PositiveWeight) {T : ℝ} (n : ℤ) :
    Continuous (fun c : WeightedCircle w T => (c : ℤ → ℂ) n) := by
  let v : ℤ → ℝ := fun j => w.toFun (freq T j)
  haveI : Fact (∀ j : ℤ, 0 < v j) := ⟨fun j => w.pos _⟩
  have hcoord : Continuous (fun c : WeightedCircle w T =>
      ((NlsGge.Pilot.weightedIsometry v c : lp (fun _ : ℤ => ℂ) 2) n)) :=
    ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).continuous).comp
      (NlsGge.Pilot.weightedIsometry v).continuous
  have hformula (c : WeightedCircle w T) : (c : ℤ → ℂ) n =
      (NlsGge.Pilot.weightedIsometry v c n) /
        (Real.sqrt (v n) : ℂ) := by
    rw [NlsGge.Pilot.weightedIsometry_apply]
    simp only [NlsGge.Pilot.weightedCoordinates, v]
    field_simp [ne_of_gt (Real.sqrt_pos.2 (w.pos (freq T n)))]
  have heq : (fun c : WeightedCircle w T => (c : ℤ → ℂ) n) =
      fun c => NlsGge.Pilot.weightedIsometry v c n / (Real.sqrt (v n) : ℂ) :=
    funext hformula
  rw [heq]
  exact hcoord.div_const _

/-- The derivative of one physical Fourier mode, with its exact frequency. -/
theorem iteratedDeriv_fourierTerm_value (T : ℝ) (a : ℂ) (n : ℤ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fourierTerm T a n) x =
      (a * ((Real.sqrt T : ℝ) : ℂ)⁻¹) *
        (Complex.I * (freq T n : ℝ)) ^ k *
          Complex.exp ((Complex.I * (freq T n : ℝ)) * (x : ℂ)) := by
  rw [fourierTerm_eq]
  have hcd : ContDiffAt ℝ (k : ℕ∞)
      (fun y : ℝ => Complex.exp ((Complex.I * (freq T n : ℝ)) * (y : ℂ))) x :=
    ((contDiff_cexp_mul _).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [iteratedDeriv_const_mul _ hcd, iteratedDeriv_cexp_mul]
  dsimp
  ring

/-- Derivatives of the convex Fourier reconstruction are the corresponding
absolutely convergent differentiated Fourier series. -/
theorem iteratedDeriv_fourierSeriesTsum (p b s : ℝ) {sc : ℕ → ℝ}
    (hp : 0 < p) (hb : 0 < b) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    {T : ℝ} (hT : 0 < T)
    (c : WeightedCircle (convexSobolevWeight hp hsc s) T) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fourierSeriesTsum T (c : ℤ → ℂ)) x =
      ∑' n : ℤ, iteratedDeriv k (fourierTerm T (c n) n) x := by
  rw [fourierSeriesTsum_eq]
  let v : ℕ → ℤ → ℝ := fun j n =>
    ‖(c : ℤ → ℂ) n‖ * |freq T n| ^ j * (Real.sqrt T)⁻¹
  have hv (j : ℕ) : Summable (v j) := by
    dsimp [v]
    exact (summable_norm_mul_pow_freq hp hb hsc s hT c j).mul_right _
  have hf (n : ℤ) : ContDiff ℝ ∞ (fourierTerm T (c n) n) :=
    fourierTerm_contDiff T _ n
  have hbound (j : ℕ) (n : ℤ) (y : ℝ) :
      ‖iteratedFDeriv ℝ j (fourierTerm T (c n) n) y‖ ≤ v j n := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fourierTerm]
    exact le_of_eq (by ring)
  rw [iteratedDeriv_eq_equiv_comp, Function.comp_apply,
    iteratedFDeriv_tsum_apply hf (fun j _ => hv j) (fun j n y _ => hbound j n y)
      (by exact_mod_cast le_top : (k : ℕ∞) ≤ ⊤) x]
  refine ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℂ).symm.toContinuousLinearEquiv.map_tsum
    (f := fun n : ℤ => iteratedFDeriv ℝ k (fourierTerm T (c n) n) x)).trans ?_
  apply tsum_congr
  intro n
  rfl

/-- One differentiated summand as a function of coefficients and evaluation point. -/
noncomputable def convexFourierJetTerm (w : PositiveWeight) {T : ℝ}
    (k : ℕ) (n : ℤ) : WeightedCircle w T × ℝ → ℂ := fun z =>
  iteratedDeriv k (fourierTerm T ((z.1 : ℤ → ℂ) n) n) z.2

theorem continuous_convexFourierJetTerm (w : PositiveWeight) {T : ℝ}
    (k : ℕ) (n : ℤ) : Continuous (convexFourierJetTerm w (T := T) k n) := by
  have hcoef : Continuous (fun z : WeightedCircle w T × ℝ => (z.1 : ℤ → ℂ) n) :=
    (continuous_weightedCircle_coeff w n).comp continuous_fst
  have heq : convexFourierJetTerm w (T := T) k n = fun z =>
      (((z.1 : ℤ → ℂ) n * ((Real.sqrt T : ℝ) : ℂ)⁻¹) *
        (Complex.I * (freq T n : ℝ)) ^ k *
          Complex.exp ((Complex.I * (freq T n : ℝ)) * (z.2 : ℂ))) := by
    funext z
    exact iteratedDeriv_fourierTerm_value T (z.1 n) n k z.2
  rw [heq]
  fun_prop

/-- Each derivative jet of a convex Fourier realization depends jointly
continuously on its coefficient sequence and evaluation point. -/
theorem continuous_convexFieldOfCoeffs_iteratedDeriv
    {p b s : ℝ} {sc : ℕ → ℝ} (hp : 0 < p) (hb : 0 < b)
    (hsc : NlsGge.Signed.IsConvexReference p b sc) {T : ℝ} (hT : 0 < T)
    (k : ℕ) :
    Continuous (fun z : WeightedCircle (convexSobolevWeight hp hsc s) T × ℝ =>
      iteratedDeriv k
        (convexFieldOfCoeffs hp hb hsc s hT z.1) z.2) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let c₀ : WeightedCircle (convexSobolevWeight hp hsc s) T := z₀.1
  let B : Set (WeightedCircle (convexSobolevWeight hp hsc s) T × ℝ) :=
    Metric.ball c₀ 1 ×ˢ Set.univ
  let C : ℝ := ‖c₀‖ + 1
  let M : ℝ := C * (Real.sqrt T)⁻¹
  have hmoment := summable_freqPow_div_sqrt_convexWeight
    (s := s) hp hb hsc hT k
  have hM : Summable (fun n : ℤ => M *
      (|freq T n| ^ k / Real.sqrt
        ((convexSobolevWeight hp hsc s).toFun (freq T n)))) :=
    hmoment.mul_left M
  have hterm_bound (n : ℤ) (z : WeightedCircle
      (convexSobolevWeight hp hsc s) T × ℝ) (hz : z ∈ B) :
      ‖convexFourierJetTerm (convexSobolevWeight hp hsc s) (T := T) k n z‖ ≤
        M * (|freq T n| ^ k / Real.sqrt
          ((convexSobolevWeight hp hsc s).toFun (freq T n))) := by
    rcases z with ⟨c, x⟩
    change (c, x) ∈ Metric.ball c₀ 1 ×ˢ Set.univ at hz
    have hball : dist c c₀ < 1 := by simpa using hz.1
    have hcnorm : ‖c‖ ≤ C := by
      have hdiff : ‖c - c₀‖ < 1 := by simpa [dist_eq_norm] using hball
      have heq : c = (c - c₀) + c₀ := by abel
      calc
        ‖c‖ = ‖(c - c₀) + c₀‖ := congrArg (fun y => ‖y‖) heq
        _ ≤ ‖c - c₀‖ + ‖c₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖c₀‖ := add_le_add hdiff.le le_rfl
        _ = C := by dsimp [C]; ring
    let f : ℝ := |freq T n| ^ k
    let bₙ : ℝ := Real.sqrt
      ((convexSobolevWeight hp hsc s).toFun (freq T n))
    have hf : 0 ≤ f := by dsimp [f]; positivity
    have hbₙ : 0 < bₙ := by
      dsimp [bₙ]
      exact Real.sqrt_pos.2 ((convexSobolevWeight hp hsc s).pos _)
    have hcoef := weightedCircle_coeff_norm_le
      (convexSobolevWeight hp hsc s) c n
    have hcf : ‖(c : ℤ → ℂ) n‖ * f ≤ C * (f / bₙ) := by
      calc
        ‖(c : ℤ → ℂ) n‖ * f ≤ (‖c‖ / bₙ) * f :=
          mul_le_mul_of_nonneg_right hcoef hf
        _ = (‖c‖ * f) / bₙ := by ring
        _ ≤ (C * f) / bₙ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcnorm hf) hbₙ.le
        _ = C * (f / bₙ) := by ring
    have ht : 0 ≤ (Real.sqrt T)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    calc
      ‖convexFourierJetTerm (convexSobolevWeight hp hsc s) (T := T) k n (c, x)‖ =
          ‖(c : ℤ → ℂ) n‖ * (Real.sqrt T)⁻¹ * |freq T n| ^ k := by
            exact iteratedDeriv_fourierTerm T (c n) n k x
      _ = (Real.sqrt T)⁻¹ * (‖(c : ℤ → ℂ) n‖ * f) := by dsimp [f]; ring
      _ ≤ (Real.sqrt T)⁻¹ * (C * (f / bₙ)) := mul_le_mul_of_nonneg_left hcf ht
      _ = M * (|freq T n| ^ k / Real.sqrt
          ((convexSobolevWeight hp hsc s).toFun (freq T n))) := by
            dsimp [M, C, f, bₙ]
            ring
  have hsum_cont : ContinuousOn (fun z :
      WeightedCircle (convexSobolevWeight hp hsc s) T × ℝ =>
        ∑' n : ℤ, convexFourierJetTerm (convexSobolevWeight hp hsc s) (T := T) k n z) B := by
    apply continuousOn_tsum (fun n => (continuous_convexFourierJetTerm
      (convexSobolevWeight hp hsc s) (T := T) k n).continuousOn) hM
    exact hterm_bound
  have hBopen : IsOpen B := Metric.isOpen_ball.prod isOpen_univ
  have hz₀ : z₀ ∈ B := by simp [B, c₀]
  have hsumAt : ContinuousAt (fun z :
      WeightedCircle (convexSobolevWeight hp hsc s) T × ℝ =>
        ∑' n : ℤ, convexFourierJetTerm (convexSobolevWeight hp hsc s) (T := T) k n z) z₀ :=
    hsum_cont.continuousAt (hBopen.mem_nhds hz₀)
  have hseries : (fun z : WeightedCircle (convexSobolevWeight hp hsc s) T × ℝ =>
      iteratedDeriv k (convexFieldOfCoeffs hp hb hsc s hT z.1) z.2) =
    fun z => ∑' n : ℤ, convexFourierJetTerm (convexSobolevWeight hp hsc s) (T := T) k n z := by
    funext z
    simpa only [convexFieldOfCoeffs, convexFourierJetTerm] using
      iteratedDeriv_fourierSeriesTsum p b s hp hb hsc hT z.1 k z.2
  rw [hseries]
  exact hsumAt

/-- A local cutoff coordinate reconstructs the cutoff field on its receiving
periodic circle. -/
theorem localCircleCoordinate_reconstruct_cutoff {p b s σ : ℝ} {sc : ℕ → ℝ}
    (hp : 0 < p) (hb : 0 < b) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (sys : GevreyCutoffSystem σ) (m : ℕ)
    (u : LocalSpace sys (convexSobolevWeight hp hsc s)) (a : ℝ)
    (ha : tsupport (sys.ζ m) ⊆ Set.Ioo a (a + sys.T m)) :
    convexFieldOfCoeffs hp hb hsc s (sys.T_pos m)
        (localCircleCoordinate sys (convexSobolevWeight hp hsc s) u m) =
      cellPeriodicLift (sys.T m) a (sys.T_pos m)
        (cutoffLocalization sys m u.1.toFun) := by
  let f : ℝ → ℂ := cutoffLocalization sys m u.1.toFun
  have hu : ContDiff ℝ ∞ u.1.toFun :=
    contDiffOn_univ.mp (by simpa using u.1.contDiffOn)
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun x => (sys.ζ m x : ℂ) * u.1.toFun x)
    exact (Complex.ofRealCLM.contDiff.comp (sys.smooth m)).mul hu
  have hcell : Function.support f ⊆ Set.Ioo a (a + sys.T m) := by
    intro x hx
    have hxζ : x ∈ Function.support (sys.ζ m) := by
      apply Function.mem_support.mpr
      intro hzero
      apply hx
      simp [f, cutoffLocalization, hzero]
    exact ha (subset_tsupport (sys.ζ m) hxζ)
  have hcoeff : (localCircleCoordinate sys
      (convexSobolevWeight hp hsc s) u m : ℤ → ℂ) = cellFourierCoeff (sys.T m) f := by
    funext n
    change ((localCircleCoordinate sys
      (convexSobolevWeight hp hsc s) u m : ℤ → ℂ) n) = _
    rw [localCircleCoordinate_apply]
  exact convexFieldOfCoeffs_eq_cellPeriodicLift hp hb hsc s (sys.T m) a
    (sys.T_pos m) f hf.continuous hcell
    (localCircleCoordinate sys (convexSobolevWeight hp hsc s) u m) hcoeff

/-- Evaluation of each derivative of a local weighted field is jointly
continuous in the local field and the evaluation point. -/
theorem continuous_localSpace_deriv_evaluation {p b s σ : ℝ} {sc : ℕ → ℝ}
    (hp : 0 < p) (hb : 0 < b) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (sys : GevreyCutoffSystem σ) (k : ℕ) :
    Continuous (fun z : LocalSpace sys (convexSobolevWeight hp hsc s) × ℝ =>
      iteratedDeriv k z.1.1.toFun z.2) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let u₀ : LocalSpace sys (convexSobolevWeight hp hsc s) := z₀.1
  let x₀ : ℝ := z₀.2
  obtain ⟨m, hm⟩ := exists_nat_gt |x₀|
  let a : ℝ := Classical.choose (sys.cell m)
  have ha : tsupport (sys.ζ m) ⊆ Set.Ioo a (a + sys.T m) :=
    Classical.choose_spec (sys.cell m)
  have hζ₀ : sys.ζ m x₀ = 1 := sys.eq_one m x₀ hm.le
  have hts₀ : x₀ ∈ tsupport (sys.ζ m) := by
    apply subset_tsupport (sys.ζ m)
    apply Function.mem_support.mpr
    rw [hζ₀]
    norm_num
  have hxcell : x₀ ∈ Set.Ioo a (a + sys.T m) := ha hts₀
  have hxball : x₀ ∈ Set.Ioo (-(m : ℝ)) (m : ℝ) := abs_lt.mp hm
  let V : Set ℝ := Set.Ioo a (a + sys.T m) ∩ Set.Ioo (-(m : ℝ)) (m : ℝ)
  have hVopen : IsOpen V := isOpen_Ioo.inter isOpen_Ioo
  have hxV : x₀ ∈ V := ⟨hxcell, hxball⟩
  have hcut (u : LocalSpace sys (convexSobolevWeight hp hsc s))
      (x : ℝ) (hx : x ∈ V) :
      cutoffLocalization sys m u.1.toFun x = u.1.toFun x := by
    have hxm : |x| < (m : ℝ) := abs_lt.mpr hx.2
    have hζ : sys.ζ m x = 1 := sys.eq_one m x hxm.le
    simp [cutoffLocalization, hζ]
  have hfield (u : LocalSpace sys (convexSobolevWeight hp hsc s))
      (x : ℝ) (hx : x ∈ V) :
      convexFieldOfCoeffs hp hb hsc s (sys.T_pos m)
          (localCircleCoordinate sys (convexSobolevWeight hp hsc s) u m) x =
        u.1.toFun x := by
    rw [localCircleCoordinate_reconstruct_cutoff hp hb hsc sys m u a ha]
    rw [cellPeriodicLift_eq_of_mem_Ioo (sys.T m) a (sys.T_pos m)
      (cutoffLocalization sys m u.1.toFun) hx.1]
    exact hcut u x hx
  have hderiv (u : LocalSpace sys (convexSobolevWeight hp hsc s))
      (x : ℝ) (hx : x ∈ V) :
      iteratedDeriv k u.1.toFun x =
        iteratedDeriv k
          (convexFieldOfCoeffs hp hb hsc s (sys.T_pos m)
            (localCircleCoordinate sys (convexSobolevWeight hp hsc s) u m)) x := by
    have heq : u.1.toFun =ᶠ[𝓝 x]
        convexFieldOfCoeffs hp hb hsc s (sys.T_pos m)
          (localCircleCoordinate sys (convexSobolevWeight hp hsc s) u m) := by
      filter_upwards [hVopen.mem_nhds hx] with y hy
      exact (hfield u y hy).symm
    exact heq.iteratedDeriv_eq k
  have hG : Continuous (fun z : LocalSpace sys
      (convexSobolevWeight hp hsc s) × ℝ =>
        iteratedDeriv k
          (convexFieldOfCoeffs hp hb hsc s (sys.T_pos m)
            (localCircleCoordinate sys (convexSobolevWeight hp hsc s) z.1 m)) z.2) := by
    have hmap : Continuous (fun z : LocalSpace sys
        (convexSobolevWeight hp hsc s) × ℝ =>
          (localCircleCoordinate sys (convexSobolevWeight hp hsc s) z.1 m, z.2)) :=
      ((continuous_localCircleCoordinate sys
        (convexSobolevWeight hp hsc s) m).comp continuous_fst).prodMk continuous_snd
    exact (continuous_convexFieldOfCoeffs_iteratedDeriv (s := s) hp hb hsc
      (sys.T_pos m) k).comp hmap
  have hG₀ : ContinuousAt (fun z : LocalSpace sys
      (convexSobolevWeight hp hsc s) × ℝ =>
        iteratedDeriv k
          (convexFieldOfCoeffs hp hb hsc s (sys.T_pos m)
            (localCircleCoordinate sys (convexSobolevWeight hp hsc s) z.1 m)) z.2) z₀ :=
    hG.continuousAt
  have hprod : IsOpen (Set.univ ×ˢ V :
      Set (LocalSpace sys (convexSobolevWeight hp hsc s) × ℝ)) :=
    isOpen_univ.prod hVopen
  have hzmem : z₀ ∈ Set.univ ×ˢ V := ⟨Set.mem_univ _, hxV⟩
  have hevent : (fun z : LocalSpace sys (convexSobolevWeight hp hsc s) × ℝ =>
      iteratedDeriv k z.1.1.toFun z.2) =ᶠ[𝓝 z₀]
    (fun z => iteratedDeriv k
      (convexFieldOfCoeffs hp hb hsc s (sys.T_pos m)
        (localCircleCoordinate sys (convexSobolevWeight hp hsc s) z.1 m)) z.2) := by
    filter_upwards [hprod.mem_nhds hzmem] with z hz
    exact hderiv z.1 z.2 hz.2
  exact hG₀.congr hevent.symm

/-- The canonical inclusion of the convex polynomial local space into the
whole-line smooth field space is continuous. -/
theorem continuous_localSpace_inclusion_convex {p b s σ : ℝ} {sc : ℕ → ℝ}
    (hp : 0 < p) (hb : 0 < b) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (sys : GevreyCutoffSystem σ) :
    Continuous (fun u : LocalSpace sys (convexSobolevWeight hp hsc s) => u.1) := by
  rw [SmoothField.continuous_iff_jet]
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hjoint := continuous_localSpace_deriv_evaluation (s := s) hp hb hsc sys k
  have hmap : Continuous (fun z : LocalSpace sys (convexSobolevWeight hp hsc s) ×
      ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) => (z.1, (z.2 : ℝ))) := by
    exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h := hjoint.comp hmap
  exact h.congr fun z => rfl

/-- Logarithmic local fields include continuously into the smooth topology by
the canonical coefficient comparison with the polynomial weight at exponent
`|q| + 1/2`. -/
theorem continuous_localLogWeighted_inclusion {p b q σ : ℝ} {sc : ℕ → ℝ}
    (hp : 0 < p) (hb : 0 < b) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (sys : GevreyCutoffSystem σ) :
    Continuous (fun u : LocalSpace sys
      (logSobolevWeight (NlsGge.Signed.evenSeries sc)
        (hsc.evenSeries_pos hp) q) => u.1) := by
  let S : ℝ → ℝ := NlsGge.Signed.evenSeries sc
  let hS : ∀ r, 0 < S r := hsc.evenSeries_pos hp
  let wL : PositiveWeight := logSobolevWeight S hS q
  let wP : PositiveWeight := convexSobolevWeight hp hsc (|q| + 1 / 2)
  let C : ℝ := (Real.exp 1 + 1) ^ |q|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcmp (m : ℕ) (n : ℤ) :
      wP.toFun (freq (sys.T m) n) ≤ C * wL.toFun (freq (sys.T m) n) := by
    have h := NlsGge.Thermodynamic.LogReconstruction.sobolevWeight_le_logWeight
      S hS q (freq (sys.T m) n)
    simpa [wL, wP, S, hS, C, convexSobolevWeight] using h
  let A : ∀ m, WeightedCircle wL (sys.T m) →L[ℂ] WeightedCircle wP (sys.T m) :=
    fun m => NlsGge.Pilot.weightedComparisonContinuous
      (fun n => wL.toFun (freq (sys.T m) n))
      (fun n => wP.toFun (freq (sys.T m) n)) C hC (hcmp m)
  have hA (m : ℕ) (c : WeightedCircle wL (sys.T m)) (n : ℤ) :
      ((A m c : ℤ → ℂ) n) = (c : ℤ → ℂ) n := by
    dsimp [A]
    exact NlsGge.Pilot.weightedComparison_apply _ _ C hC (hcmp m) c n
  let f : LocalSpace sys wL → LocalSpace sys wP := fun u => by
    refine ⟨u.1, ?_⟩
    intro m
    have hseq : (A m (localCircleCoordinate sys wL u m) : ℤ → ℂ) =
        cellFourierCoeff (sys.T m) (cutoffLocalization sys m u.1.toFun) := by
      funext n
      rw [hA, localCircleCoordinate_apply]
    change coeffNormSq wP (sys.T m)
      (cellFourierCoeff (sys.T m) (cutoffLocalization sys m u.1.toFun)) < ⊤
    rw [← hseq, coeffNormSq_eq]
    exact ENNReal.ofReal_lt_top
  have hcoord (u : LocalSpace sys wL) (m : ℕ) :
      localCircleCoordinate sys wP (f u) m = A m (localCircleCoordinate sys wL u m) := by
    apply Subtype.ext
    funext n
    rw [localCircleCoordinate_apply, hA, localCircleCoordinate_apply]
  have hf : Continuous f := by
    apply continuous_localSpaceMap_of_coordinates sys wP f
    intro m
    rw [show (fun u : LocalSpace sys wL => localCircleCoordinate sys wP (f u) m) =
      fun u => A m (localCircleCoordinate sys wL u m) from funext (hcoord · m)]
    exact (A m).continuous.comp (continuous_localCircleCoordinate sys wL m)
  have hpoly := continuous_localSpace_inclusion_convex
    (s := |q| + 1 / 2) hp hb hsc sys
  have hpolycomp := hpoly.comp hf
  change Continuous (fun u : LocalSpace sys wL => (f u).1) at hpolycomp
  simpa [wL, wP, S, hS] using hpolycomp

end NlsGge.InfiniteVolume
