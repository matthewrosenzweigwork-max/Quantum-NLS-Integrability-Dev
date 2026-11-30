import NlsGge.Signed.PeriodicInvarianceLimit
import NlsGge.Signed.FP06Chain
import NlsGge.Hierarchy.Positive.Coercivity
import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.SymbolDefinitions
import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.InfiniteVolume.Fields.Smooth
import NlsGge.InfiniteVolume.Fields.SmoothTopology
import NlsGge.Signed.IdentificationDefinitions
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import NlsGge.InfiniteVolume.Fields.LocalSpacesPolishHelpers
import NlsGge.InfiniteVolume.Fields.LocalObservables
import NlsGge.Final.Moments.MO14

open scoped ContDiff
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff
open scoped ContDiff
open NlsGge.InfiniteVolume

/-!
Part 1: p1-mo14/MO14Root.lean (eb8ea6f2) body verbatim.  Part 2: DEF-LOCAL-POLYNOMIAL-TEST reviewed theorem file
LocalObservables_r2.lean (1c809086, Terra PASS; its definitions block = approved statement.lean b93b94ea = the MO-02

definitions (CP7MO02Probe) verbatim.  Part 4: P1 lemmas.  Part 5: the root, header/type VERBATIM from statement_r2.lean
(301f1c21). -/




set_option autoImplicit false
noncomputable section
namespace NlsGge.Signed.Periodic.CP7MO02Probe
open NlsGge.InfiniteVolume
open scoped ENNReal

/-- `‖u‖_{C^m(I)} = max_{k ≤ m} sup_{x ∈ I} |u^{(k)}(x)|` on `I = [s,t]`, as an extended sup (source :237-238). -/
def cmNorm (m : ℕ) (s t : ℝ) (u : SmoothLocal) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (_ : k ≤ m) (x : ℝ) (_ : x ∈ Set.Icc s t), (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞)

/-- verbatim copy of the approved MO-01 probe helper (MO-01/statement.lean:25-26). -/
def correctedCoefficients (σ : ℕ → ℝ) (m : ℕ) (a : Fin (m + 1) → ℝ) : ℕ → ℝ :=
  fun j => σ j + if h : j < m + 1 then a ⟨j, h⟩ else 0

end NlsGge.Signed.Periodic.CP7MO02Probe
end

/-!
point on an interval `J ⊇ I` of positive length gives `sup_J ‖g‖^{2r} ≤ (ℓ⁻¹+2r)∫_J ‖g‖^{2r} + 2r∫_J ‖g'‖^{2r}` (we apply
FTC to `‖g‖^{2r}` and bound `|(‖g‖^{2r})'| ≤ 2r(‖g‖^{2r}+‖g'‖^{2r})` instead of Hölder on `sup|g|`; same estimate shape);
(ii) MO-14-type fixed-point moments at orders ≤ m+1 (helper `p1mo02_point_moment`, the MO-14 clause-2 proof with an arbitrary
MO-01 charge-mean bound, so that it also covers corrected coefficients via MO-01 clause (2)); (iii) `t^q ≤ 1 + t^{2r}`;
(iv) tests: the reviewed polynomial bound of LocalObservables_r2; (v) weak limits: open superlevel sets + portmanteau +
layer cake + Fatou (Mathlib's argument for continuous functions, here for lower-semicontinuous truncations) + monotone
convergence; (vi) expectation convergence: clamped bounded continuous truncations of Re/Im + the second-moment tail
bound `|x - clamp_R x| ≤ x²/R`. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Moments.P1MO02
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal NNReal ContDiff Interval BoundedContinuousFunction

/-! ### (A) the generalized fixed-point moment -/

theorem p1mo02_point_moment {β : ℕ → ℝ} {L : ℝ} (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    [IsProbabilityMeasure μ] (hcan : CP7FP08Probe.IsFourierCanonicalLimit β L hL μ) (m q : ℕ) (C1 : ℝ) (hC1 : 0 ≤ C1)
    (hdet : ∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
      (∫ x in (0 : ℝ)..L, ‖iteratedDeriv m u x‖ ^ (2 * q)) ≤ C1 * periodCharge (q * (m + 1) - 1) L u)
    (B : ℝ) (hfin : CP7MO01Probe.chargeMeanExt (q * (m + 1) - 1) L μ < ⊤)
    (hB : (CP7MO01Probe.chargeMeanExt (q * (m + 1) - 1) L μ).toReal ≤ B * L) (x : ℝ) :
    ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) ∂μ ≤ ENNReal.ofReal (C1 * B) := by
  set j : ℕ := q * (m + 1) - 1 with hj
  set cm := CP7MO01Probe.chargeMeanExt j L μ with hcm
  have hcont := P1MO14.continuous_deriv_eval L m
  have hgm : ∀ y : ℝ, Measurable (fun u : SmoothPeriodic L =>
      ENNReal.ofReal (‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q))) := fun y =>
    ENNReal.measurable_ofReal.comp
      (((continuous_norm.comp (hcont.comp (Continuous.prodMk continuous_id continuous_const))).pow _).measurable)
  have hjoint : Measurable (Function.uncurry fun (u : SmoothPeriodic L) (y : ℝ) =>
      ENNReal.ofReal (‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q))) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm.comp hcont).pow _).measurable
  have hinv : ∀ y : ℝ, ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q)) ∂μ =
      ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) ∂μ := by
    intro y
    obtain ⟨hTm, hT⟩ := Invariance.canonical_translate_invariant β L hL μ hcan (y - x)
    conv_rhs => rw [← hT]
    rw [lintegral_map (hgm x) hTm]
    refine lintegral_congr fun u => ?_
    have h1 : iteratedDeriv m (fun z => u.val.toFun (z + (y - x))) x = iteratedDeriv m u.val.toFun y := by
      rw [iteratedDeriv_comp_add_const]
      show iteratedDeriv m u.val.toFun (x + (y - x)) = iteratedDeriv m u.val.toFun y
      rw [add_sub_cancel]
    show ENNReal.ofReal (‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q)) =
      ENNReal.ofReal (‖iteratedDeriv m (fun z => u.val.toFun (z + (y - x))) x‖ ^ (2 * q))
    rw [h1]
  set I := ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) ∂μ with hI
  have hper : ∀ u : SmoothPeriodic L,
      ∫⁻ y in Set.Ioc 0 L, ENNReal.ofReal (‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q)) ≤
        ENNReal.ofReal C1 * ENNReal.ofReal (periodCharge j L u.val.toFun) := by
    intro u
    have hcu : Continuous (fun y : ℝ => ‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q)) :=
      (continuous_norm.comp (hcont.comp (Continuous.prodMk continuous_const continuous_id))).pow _
    have hint : IntegrableOn (fun y : ℝ => ‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q)) (Set.Ioc 0 L) :=
      (hcu.integrableOn_Icc (a := 0) (b := L)).mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => by positivity),
      ← intervalIntegral.integral_of_le hL.le, ← ENNReal.ofReal_mul hC1]
    exact ENNReal.ofReal_le_ofReal (hdet L u.val.toFun hL (smoothPeriodic_contDiff L u) u.property)
  have hkey : I * ENNReal.ofReal L ≤ ENNReal.ofReal C1 * cm := by
    have hton := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioc (0 : ℝ) L))
      (f := fun (u : SmoothPeriodic L) (y : ℝ) => ENNReal.ofReal (‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q)))
      hjoint.aemeasurable
    have hR : ∫⁻ y in Set.Ioc (0 : ℝ) L, ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q)) ∂μ =
        I * ENNReal.ofReal L := by
      simp_rw [hinv]
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    rw [← hR, ← hton, hcm]
    unfold CP7MO01Probe.chargeMeanExt
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun u => hper u
  have hL0 : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.2 hL).ne'
  have hIle : I ≤ ENNReal.ofReal C1 * cm / ENNReal.ofReal L :=
    (ENNReal.le_div_iff_mul_le (Or.inl hL0) (Or.inl ENNReal.ofReal_ne_top)).2 hkey
  have hnum : ENNReal.ofReal C1 * cm ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have hItop : I < ⊤ := lt_of_le_of_lt hIle (ENNReal.div_lt_top hnum hL0)
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ B * L := le_trans ENNReal.toReal_nonneg hB
    exact nonneg_of_mul_nonneg_left h1 hL
  have hIreal : I.toReal ≤ C1 * B := by
    have h1 := ENNReal.toReal_mono (ENNReal.div_lt_top hnum hL0).ne hIle
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC1, ENNReal.toReal_ofReal hL.le] at h1
    calc I.toReal ≤ C1 * cm.toReal / L := h1
      _ ≤ C1 * (B * L) / L := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB hC1) hL.le
      _ = C1 * B := by field_simp
  exact (ENNReal.le_ofReal_iff_toReal_le hItop.ne (mul_nonneg hC1 hB0)).2 hIreal

/-- fixed-point moment bound, uniform in `L ≥ 1`, the canonical law and the point. -/
def MomentBound (β : ℕ → ℝ) (k r : ℕ) (D : ℝ) : Prop :=
  ∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
    CP7FP01Probe.IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
    ∀ x : ℝ, ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv k u.val.toFun x‖ ^ (2 * r)) ∂μ ≤ ENNReal.ofReal D

theorem mo01_toReal_le {fw L A t : ℝ} (hfw : 0 < fw) (hL : 0 < L) (h : fw / L * t ≤ A) : t ≤ A / fw * L := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hL] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hfw]
  linarith

theorem factorialWeight_pos {p b : ℝ} (hb : 0 < b) (j : ℕ) : 0 < factorialWeight p b j :=
  div_pos (pow_pos hb _) (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.factorial_pos j)) p)

theorem provider_admissible {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} (hβ : IsAdmissible p b β)
    (k r : ℕ) (hr : 1 ≤ r) : ∃ D : ℝ, 0 ≤ D ∧ MomentBound β k r D := by
  obtain ⟨C1, hC1, hdet⟩ := integral_derivative_even_pow_le_periodCharge k r hr
  obtain ⟨CW, hCW, hMO⟩ := NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds.1 p b hp hb β hβ
  have hfw := factorialWeight_pos (p := p) hb (r * (k + 1) - 1)
  have hc0 : 0 ≤ ((((r * (k + 1) - 1 : ℕ)) : ℝ) + 1) ^ (p / 2 - 1) := Real.rpow_nonneg (by positivity) _
  refine ⟨C1 * (CW * ((((r * (k + 1) - 1 : ℕ)) : ℝ) + 1) ^ (p / 2 - 1) / factorialWeight p b (r * (k + 1) - 1)),
    mul_nonneg hC1 (div_nonneg (mul_nonneg hCW hc0) hfw.le), ?_⟩
  intro L hL1 μ hcan x
  have hL : 0 < L := lt_of_lt_of_le one_pos hL1
  haveI := MO01Root.isProb_of_canonical β L hL μ hcan
  obtain ⟨hfin, hb'⟩ := hMO (r * (k + 1) - 1) L hL1 μ hcan
  exact p1mo02_point_moment hL μ hcan k r C1 hC1 hdet _ hfin (mo01_toReal_le hfw hL hb') x

theorem provider_corrected {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} {BS η : ℝ}
    (hσ : IsConvexReferenceWith p b σ BS η) (m' : ℕ) (K : Set (Fin (m' + 1) → ℝ)) (hK : IsCompact K)
    (k r : ℕ) (hr : 1 ≤ r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ c ∈ K, MomentBound (CP7MO02Probe.correctedCoefficients σ m' c) k r D := by
  obtain ⟨C1, hC1, hdet⟩ := integral_derivative_even_pow_le_periodCharge k r hr
  obtain ⟨CW, hCW, hMO⟩ := NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds.2 p b hp hb σ BS η hσ m' K hK
  have hfw := factorialWeight_pos (p := p) hb (r * (k + 1) - 1)
  have hc0 : 0 ≤ ((((r * (k + 1) - 1 : ℕ)) : ℝ) + 1) ^ (p / 2 - 1) := Real.rpow_nonneg (by positivity) _
  refine ⟨C1 * (CW * ((((r * (k + 1) - 1 : ℕ)) : ℝ) + 1) ^ (p / 2 - 1) / factorialWeight p b (r * (k + 1) - 1)),
    mul_nonneg hC1 (div_nonneg (mul_nonneg hCW hc0) hfw.le), ?_⟩
  intro c hc L hL1 μ hcan x
  have hL : 0 < L := lt_of_lt_of_le one_pos hL1
  haveI := MO01Root.isProb_of_canonical _ L hL μ hcan
  obtain ⟨hfin, hb'⟩ := hMO c hc (r * (k + 1) - 1) L hL1 μ hcan
  exact p1mo02_point_moment hL μ hcan k r C1 hC1 hdet _ hfin (mo01_toReal_le hfw hL hb') x

/-! ### (B) the deterministic window estimate -/

theorem pow_pred_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (hn : 1 ≤ n) :
    a ^ (n - 1) * b ≤ a ^ n + b ^ n := by
  rcases le_total a b with h | h
  · calc a ^ (n - 1) * b ≤ b ^ (n - 1) * b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h _) hb
      _ = b ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
      _ ≤ a ^ n + b ^ n := le_add_of_nonneg_left (pow_nonneg ha _)
  · calc a ^ (n - 1) * b ≤ a ^ (n - 1) * a := mul_le_mul_of_nonneg_left h (pow_nonneg ha _)
      _ = a ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
      _ ≤ a ^ n + b ^ n := le_add_of_nonneg_right (pow_nonneg hb _)

theorem sup_bound_real (g g' : ℝ → ℂ) (hg : ∀ y, HasDerivAt g (g' y) y) (hg'c : Continuous g')
    (r : ℕ) (hr : 1 ≤ r) (a ℓ : ℝ) (hℓ : 0 < ℓ) (x : ℝ) (hx : x ∈ Set.Icc a (a + ℓ)) :
    ‖g x‖ ^ (2 * r) ≤ (ℓ⁻¹ + 2 * r) * (∫ y in Set.Ioc a (a + ℓ), ‖g y‖ ^ (2 * r)) +
      2 * r * ∫ y in Set.Ioc a (a + ℓ), ‖g' y‖ ^ (2 * r) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  set h : ℝ → ℝ := fun y => (‖g y‖ ^ 2) ^ r with hh
  set h' : ℝ → ℝ := fun y => (r : ℝ) * (‖g y‖ ^ 2) ^ (r - 1) * (2 * inner ℝ (g y) (g' y)) with hh'
  have hder : ∀ y, HasDerivAt h (h' y) y := fun y => ((hg y).norm_sq).pow r
  have hh'c : Continuous h' :=
    (continuous_const.mul (((continuous_norm.comp hgc).pow 2).pow _)).mul
      (continuous_const.mul (hgc.inner hg'c))
  have hhc : Continuous h := ((continuous_norm.comp hgc).pow 2).pow r
  have hpow : ∀ y, h y = ‖g y‖ ^ (2 * r) := fun y => by
    show (‖g y‖ ^ 2) ^ r = ‖g y‖ ^ (2 * r)
    rw [← pow_mul]
  have hbd : ∀ y, |h' y| ≤ 2 * r * (‖g y‖ ^ (2 * r) + ‖g' y‖ ^ (2 * r)) := by
    intro y
    have hi : |inner ℝ (g y) (g' y)| ≤ ‖g y‖ * ‖g' y‖ := abs_real_inner_le_norm _ _
    have hn : 0 ≤ ‖g y‖ := norm_nonneg _
    have e1 : (‖g y‖ ^ 2) ^ (r - 1) * ‖g y‖ = ‖g y‖ ^ (2 * r - 1) := by
      rw [← pow_mul, ← pow_succ]
      congr 1
      omega
    have hy := pow_pred_mul_le hn (norm_nonneg (g' y)) (2 * r) (by omega)
    have hr0 : (0 : ℝ) ≤ r := by positivity
    have hp0 : (0 : ℝ) ≤ (‖g y‖ ^ 2) ^ (r - 1) := by positivity
    calc |h' y| = (r : ℝ) * (‖g y‖ ^ 2) ^ (r - 1) * (2 * |inner ℝ (g y) (g' y)|) := by
          show |(r : ℝ) * (‖g y‖ ^ 2) ^ (r - 1) * (2 * inner ℝ (g y) (g' y))| = _
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg hp0, abs_two]
      _ ≤ (r : ℝ) * (‖g y‖ ^ 2) ^ (r - 1) * (2 * (‖g y‖ * ‖g' y‖)) := by gcongr
      _ = 2 * r * (((‖g y‖ ^ 2) ^ (r - 1) * ‖g y‖) * ‖g' y‖) := by ring
      _ = 2 * r * (‖g y‖ ^ (2 * r - 1) * ‖g' y‖) := by rw [e1]
      _ ≤ 2 * r * (‖g y‖ ^ (2 * r) + ‖g' y‖ ^ (2 * r)) := by gcongr
  have hfinI : volume (Set.Ioc a (a + ℓ)) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hiOn : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Set.Ioc a (a + ℓ)) := fun f hf =>
    (hf.integrableOn_Icc (a := a) (b := a + ℓ)).mono_set Set.Ioc_subset_Icc_self
  set A := ∫ z in Set.Ioc a (a + ℓ), |h' z| with hA
  have hstep : ∀ y ∈ Set.Icc a (a + ℓ), h x ≤ h y + A := by
    intro y hy
    have hftc : ∫ z in y..x, h' z = h x - h y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hder z) (hh'c.intervalIntegrable y x)
    have h1 : ‖∫ z in y..x, h' z‖ ≤ ∫ z in Ι y x, ‖h' z‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    simp only [Real.norm_eq_abs] at h1
    have hsub : Ι y x ⊆ Set.Ioc a (a + ℓ) := by
      intro z hz
      rw [Set.mem_uIoc] at hz
      rcases hz with hz | hz
      · exact ⟨by linarith [hy.1, hz.1], by linarith [hx.2, hz.2]⟩
      · exact ⟨by linarith [hx.1, hz.1], by linarith [hy.2, hz.2]⟩
    have h2 : ∫ z in Ι y x, |h' z| ≤ A :=
      setIntegral_mono_set (hiOn _ (continuous_abs.comp hh'c)) (Eventually.of_forall fun z => abs_nonneg _)
        (Eventually.of_forall hsub)
    have h3 := le_abs_self (∫ z in y..x, h' z)
    rw [hftc] at h3 h1
    linarith
  have hvol : volume.real (Set.Ioc a (a + ℓ)) = ℓ := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hcA : IntegrableOn (fun _ : ℝ => A) (Set.Ioc a (a + ℓ)) := integrableOn_const hfinI
  have hcx : IntegrableOn (fun _ : ℝ => h x) (Set.Ioc a (a + ℓ)) := integrableOn_const hfinI
  have hsum : IntegrableOn (fun y => h y + A) (Set.Ioc a (a + ℓ)) := (hiOn _ hhc).add hcA
  have havg : ℓ * h x ≤ (∫ y in Set.Ioc a (a + ℓ), h y) + ℓ * A := by
    have hm := setIntegral_mono_on (f := fun _ : ℝ => h x) (g := fun y => h y + A) hcx hsum
      measurableSet_Ioc (fun y hy => hstep y (Set.Ioc_subset_Icc_self hy))
    rw [setIntegral_const, integral_add (hiOn _ hhc) hcA, setIntegral_const, hvol,
      smul_eq_mul, smul_eq_mul] at hm
    linarith
  have hc1 : Continuous (fun y => ‖g y‖ ^ (2 * r)) := (continuous_norm.comp hgc).pow _
  have hc2 : Continuous (fun y => ‖g' y‖ ^ (2 * r)) := (continuous_norm.comp hg'c).pow _
  have hAle : A ≤ 2 * r * (∫ y in Set.Ioc a (a + ℓ), ‖g y‖ ^ (2 * r)) +
      2 * r * ∫ y in Set.Ioc a (a + ℓ), ‖g' y‖ ^ (2 * r) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hiOn _ hc1).const_mul _) ((hiOn _ hc2).const_mul _)]
    refine setIntegral_mono_on (hiOn _ (continuous_abs.comp hh'c))
      (((hiOn _ hc1).const_mul _).add ((hiOn _ hc2).const_mul _)) measurableSet_Ioc (fun y _ => ?_)
    have := hbd y
    linarith
  have hint_eq : ∫ y in Set.Ioc a (a + ℓ), h y = ∫ y in Set.Ioc a (a + ℓ), ‖g y‖ ^ (2 * r) :=
    integral_congr_ae (Eventually.of_forall fun y => hpow y)
  have hxle : h x ≤ ℓ⁻¹ * (∫ y in Set.Ioc a (a + ℓ), h y) + A := by
    have h1 := mul_le_mul_of_nonneg_left havg (inv_nonneg.2 hℓ.le)
    rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul, one_mul] at h1
    exact h1
  rw [hint_eq] at hxle
  rw [← hpow x]
  nlinarith [hxle, hAle]

theorem sup_bound_jet (u : SmoothLocal) (k r : ℕ) (hr : 1 ≤ r) (a ℓ : ℝ) (hℓ : 0 < ℓ) (x : ℝ)
    (hx : x ∈ Set.Icc a (a + ℓ)) :
    ENNReal.ofReal (‖iteratedDeriv k u.toFun x‖ ^ (2 * r)) ≤
      ENNReal.ofReal (ℓ⁻¹ + 2 * r) *
          (∫⁻ y in Set.Ioc a (a + ℓ), ENNReal.ofReal (‖iteratedDeriv k u.toFun y‖ ^ (2 * r))) +
        ENNReal.ofReal (2 * r) *
          (∫⁻ y in Set.Ioc a (a + ℓ), ENNReal.ofReal (‖iteratedDeriv (k + 1) u.toFun y‖ ^ (2 * r))) := by
  have hu : ContDiff ℝ ∞ u.toFun := contDiffOn_univ.mp (by simpa using u.contDiffOn)
  have hd : Differentiable ℝ (iteratedDeriv k u.toFun) :=
    hu.differentiable_iteratedDeriv k (by exact_mod_cast ENat.coe_lt_top k)
  have hg : ∀ y, HasDerivAt (iteratedDeriv k u.toFun) (iteratedDeriv (k + 1) u.toFun y) y := fun y => by
    rw [iteratedDeriv_succ]
    exact (hd y).hasDerivAt
  have hc' := continuous_toFun_iteratedDeriv u (k + 1)
  have hreal := sup_bound_real _ _ hg hc' r hr a ℓ hℓ x hx
  have hc1 : Continuous (fun y => ‖iteratedDeriv k u.toFun y‖ ^ (2 * r)) :=
    (continuous_norm.comp (continuous_toFun_iteratedDeriv u k)).pow _
  have hc2 : Continuous (fun y => ‖iteratedDeriv (k + 1) u.toFun y‖ ^ (2 * r)) := (continuous_norm.comp hc').pow _
  have hi1 := (hc1.integrableOn_Icc (μ := volume) (a := a) (b := a + ℓ)).mono_set Set.Ioc_subset_Icc_self
  have hi2 := (hc2.integrableOn_Icc (μ := volume) (a := a) (b := a + ℓ)).mono_set Set.Ioc_subset_Icc_self
  have hI1 : 0 ≤ ∫ y in Set.Ioc a (a + ℓ), ‖iteratedDeriv k u.toFun y‖ ^ (2 * r) :=
    setIntegral_nonneg measurableSet_Ioc fun y _ => by positivity
  have hI2 : 0 ≤ ∫ y in Set.Ioc a (a + ℓ), ‖iteratedDeriv (k + 1) u.toFun y‖ ^ (2 * r) :=
    setIntegral_nonneg measurableSet_Ioc fun y _ => by positivity
  have hc0 : (0 : ℝ) ≤ ℓ⁻¹ + 2 * r := by positivity
  have hc0' : (0 : ℝ) ≤ 2 * r := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (Eventually.of_forall fun y => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun y => by positivity),
    ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul hc0',
    ← ENNReal.ofReal_add (mul_nonneg hc0 hI1) (mul_nonneg hc0' hI2)]
  exact ENNReal.ofReal_le_ofReal hreal

/-! ### (C) the `C^m` norm -/

theorem enorm_pow_eq (z : ℂ) (n : ℕ) : (‖z‖₊ : ℝ≥0∞) ^ n = ENNReal.ofReal (‖z‖ ^ n) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

/-- window length -/
def winLen (s t : ℝ) : ℝ := max (t - s) 1

theorem winLen_pos (s t : ℝ) : 0 < winLen s t := lt_of_lt_of_le one_pos (le_max_right _ _)

/-- the pointwise majorant of `cmNorm^q` -/
def cmMaj (s t : ℝ) (m r : ℕ) (u : SmoothLocal) : ℝ≥0∞ :=
  1 + ∑ k ∈ Finset.range (m + 1),
    (ENNReal.ofReal ((winLen s t)⁻¹ + 2 * r) *
        (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv k u.toFun y‖ ^ (2 * r))) +
      ENNReal.ofReal (2 * r) *
        (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv (k + 1) u.toFun y‖ ^ (2 * r))))

theorem cmNorm_rpow_le (u : SmoothLocal) (s t : ℝ) (m : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    CP7MO02Probe.cmNorm m s t u ^ q ≤ cmMaj s t m ⌈q⌉₊ u := by
  set r := ⌈q⌉₊ with hrdef
  have hqr : q ≤ r := Nat.le_ceil q
  have hr : 1 ≤ r := by exact_mod_cast le_trans hq hqr
  have hne : 2 * r ≠ 0 := by omega
  set S := ∑ k ∈ Finset.range (m + 1),
    (ENNReal.ofReal ((winLen s t)⁻¹ + 2 * r) *
        (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv k u.toFun y‖ ^ (2 * r))) +
      ENNReal.ofReal (2 * r) *
        (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv (k + 1) u.toFun y‖ ^ (2 * r)))) with hS
  have hpt : ∀ k ≤ m, ∀ x ∈ Set.Icc s t, (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞) ^ (2 * r) ≤ S := by
    intro k hk x hx
    have hxw : x ∈ Set.Icc s (s + winLen s t) := ⟨hx.1, by unfold winLen; linarith [hx.2, le_max_left (t - s) 1]⟩
    rw [enorm_pow_eq]
    refine (sup_bound_jet u k r hr s (winLen s t) (winLen_pos s t) x hxw).trans ?_
    exact Finset.single_le_sum (f := fun k => ENNReal.ofReal ((winLen s t)⁻¹ + 2 * r) *
        (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv k u.toFun y‖ ^ (2 * r))) +
      ENNReal.ofReal (2 * r) *
        (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv (k + 1) u.toFun y‖ ^ (2 * r))))
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hcm : CP7MO02Probe.cmNorm m s t u ≤ S ^ (((2 * r : ℕ) : ℝ)⁻¹) := by
    unfold CP7MO02Probe.cmNorm
    refine iSup₂_le fun k hk => iSup₂_le fun x hx => ?_
    calc (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞)
        = ((‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞) ^ (2 * r)) ^ (((2 * r : ℕ) : ℝ)⁻¹) :=
          (ENNReal.pow_rpow_inv_natCast hne _).symm
      _ ≤ S ^ (((2 * r : ℕ) : ℝ)⁻¹) := ENNReal.rpow_le_rpow (hpt k hk x hx) (by positivity)
  have h2r : CP7MO02Probe.cmNorm m s t u ^ (2 * r) ≤ S :=
    (pow_le_pow_left₀ zero_le hcm _).trans_eq (ENNReal.rpow_inv_natCast_pow hne S)
  have hq2 : CP7MO02Probe.cmNorm m s t u ^ q ≤ 1 + CP7MO02Probe.cmNorm m s t u ^ (2 * r) := by
    by_cases hle : CP7MO02Probe.cmNorm m s t u ≤ 1
    · exact (ENNReal.rpow_le_one hle (by linarith)).trans le_self_add
    · push_neg at hle
      calc CP7MO02Probe.cmNorm m s t u ^ q ≤ CP7MO02Probe.cmNorm m s t u ^ (((2 * r : ℕ)) : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le hle.le (by push_cast; linarith)
        _ = CP7MO02Probe.cmNorm m s t u ^ (2 * r) := ENNReal.rpow_natCast _ _
        _ ≤ 1 + _ := le_add_self
  unfold cmMaj
  exact hq2.trans (add_le_add_right h2r 1)

/-- the explicit constant -/
def cmConst (s t : ℝ) (m r : ℕ) (D : ℕ → ℝ) : ℝ≥0∞ :=
  1 + ∑ k ∈ Finset.range (m + 1),
    (ENNReal.ofReal ((winLen s t)⁻¹ + 2 * r) * (ENNReal.ofReal (D k) * ENNReal.ofReal (winLen s t)) +
      ENNReal.ofReal (2 * r) * (ENNReal.ofReal (D (k + 1)) * ENNReal.ofReal (winLen s t)))

theorem cmConst_lt_top (s t : ℝ) (m r : ℕ) (D : ℕ → ℝ) : cmConst s t m r D < ⊤ := by
  unfold cmConst
  refine ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, lt_top_iff_ne_top.2 (ENNReal.sum_ne_top.2 fun k _ => ?_)⟩
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)⟩

/-- expectation of a window integral of a fixed-point moment -/
theorem window_moment {β : ℕ → ℝ} {k r : ℕ} {D : ℝ} (hD : MomentBound β k r D) {L : ℝ} (hL : 1 ≤ L)
    (μ : Measure (SmoothPeriodic L)) (hcan : CP7FP01Probe.IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ)
    (a ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∫⁻ u, (∫⁻ y in Set.Ioc a (a + ℓ), ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * r))) ∂μ ≤
      ENNReal.ofReal D * ENNReal.ofReal ℓ := by
  haveI := MO01Root.isProb_of_canonical β L (lt_of_lt_of_le one_pos hL) μ hcan
  have hcont := P1MO14.continuous_deriv_eval L k
  have hjoint : Measurable (Function.uncurry fun (u : SmoothPeriodic L) (y : ℝ) =>
      ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * r))) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm.comp hcont).pow _).measurable
  rw [lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioc a (a + ℓ)))
    (f := fun (u : SmoothPeriodic L) (y : ℝ) => ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * r)))
    hjoint.aemeasurable]
  calc ∫⁻ y in Set.Ioc a (a + ℓ), ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * r)) ∂μ
      ≤ ∫⁻ y in Set.Ioc a (a + ℓ), ENNReal.ofReal D := lintegral_mono fun y => hD L hL μ hcan y
    _ = ENNReal.ofReal D * ENNReal.ofReal ℓ := by
      rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left]

theorem cm_mu_bound {β : ℕ → ℝ} (s t : ℝ) (m : ℕ) (q : ℝ) (hq : 1 ≤ q) (D : ℕ → ℝ)
    (hD : ∀ k, MomentBound β k ⌈q⌉₊ (D k)) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L))
    (hcan : CP7FP01Probe.IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ) :
    ∫⁻ u, CP7MO02Probe.cmNorm m s t u.val ^ q ∂μ ≤ cmConst s t m ⌈q⌉₊ D := by
  haveI := MO01Root.isProb_of_canonical β L (lt_of_lt_of_le one_pos hL) μ hcan
  have hℓ := (winLen_pos s t).le
  have hm : ∀ k, Measurable (fun u : SmoothPeriodic L =>
      (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * ⌈q⌉₊)))) := by
    intro k
    have hcont := P1MO14.continuous_deriv_eval L k
    exact Measurable.lintegral_prod_right'
      (f := fun p : SmoothPeriodic L × ℝ => ENNReal.ofReal (‖iteratedDeriv k p.1.val.toFun p.2‖ ^ (2 * ⌈q⌉₊)))
      (ENNReal.measurable_ofReal.comp ((continuous_norm.comp hcont).pow _).measurable)
  calc ∫⁻ u, CP7MO02Probe.cmNorm m s t u.val ^ q ∂μ ≤ ∫⁻ u, cmMaj s t m ⌈q⌉₊ u.val ∂μ :=
        lintegral_mono fun u => cmNorm_rpow_le u.val s t m q hq
    _ = 1 + ∑ k ∈ Finset.range (m + 1),
        (ENNReal.ofReal ((winLen s t)⁻¹ + 2 * ⌈q⌉₊) *
            ∫⁻ u, (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * ⌈q⌉₊))) ∂μ +
          ENNReal.ofReal (2 * ⌈q⌉₊) *
            ∫⁻ u, (∫⁻ y in Set.Ioc s (s + winLen s t),
              ENNReal.ofReal (‖iteratedDeriv (k + 1) u.val.toFun y‖ ^ (2 * ⌈q⌉₊))) ∂μ) := by
      unfold cmMaj
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
        lintegral_finset_sum _ (f := fun k (u : SmoothPeriodic L) =>
          ENNReal.ofReal ((winLen s t)⁻¹ + 2 * ⌈q⌉₊) *
              (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * ⌈q⌉₊))) +
            ENNReal.ofReal (2 * ⌈q⌉₊) *
              (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv (k + 1) u.val.toFun y‖ ^ (2 * ⌈q⌉₊))))
          (fun k _ => ((hm k).const_mul _).add ((hm (k + 1)).const_mul _))]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lintegral_add_left ((hm k).const_mul _), lintegral_const_mul _ (hm k), lintegral_const_mul _ (hm (k + 1))]
    _ ≤ cmConst s t m ⌈q⌉₊ D := by
      unfold cmConst
      gcongr with k _
      · exact window_moment (hD k) hL μ hcan s (winLen s t) hℓ
      · exact window_moment (hD (k + 1)) hL μ hcan s (winLen s t) hℓ

/-! ### (D) moment bounds pass to weak limits (open superlevel sets) -/

theorem weak_lintegral_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hlim : Tendsto νs atTop (𝓝 ν)) (F : X → ℝ≥0∞) (hF : ∀ c : ℝ≥0∞, IsOpen {x | c < F x})
    {M : ℝ≥0∞} (hM : ∀ k, ∫⁻ x, F x ∂(νs k : Measure X) ≤ M) : ∫⁻ x, F x ∂(ν : Measure X) ≤ M := by
  have hFm : Measurable F := measurable_of_Ioi fun c => (hF c).measurableSet
  have htr : ∀ n : ℕ, ∫⁻ x, min (F x) n ∂(ν : Measure X) ≤ M := by
    intro n
    set g : X → ℝ := fun x => (min (F x) n).toReal with hg
    have hgn : ∀ x, 0 ≤ g x := fun x => ENNReal.toReal_nonneg
    have hofg : ∀ x, ENNReal.ofReal (g x) = min (F x) n := fun x =>
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))
    have hgm : Measurable g := (hFm.min measurable_const).ennreal_toReal
    have hopen : ∀ t : ℝ, IsOpen {x | t < g x} := by
      intro t
      by_cases ht : t < 0
      · convert isOpen_univ
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        exact lt_of_lt_of_le ht (hgn x)
      · push_neg at ht
        by_cases htn : t < n
        · convert hF (ENNReal.ofReal t) using 1
          ext x
          simp only [Set.mem_setOf_eq]
          constructor
          · intro h
            have h1 : ENNReal.ofReal t < min (F x) n := by
              rw [← hofg x]
              exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).2 h
            exact lt_of_lt_of_le h1 (min_le_left _ _)
          · intro h
            have h2 : ENNReal.ofReal t < n := by
              rw [← ENNReal.ofReal_natCast]
              exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).2 htn
            have h3 : ENNReal.ofReal t < min (F x) n := lt_min h h2
            rw [← hofg x] at h3
            exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).1 h3
        · convert isOpen_empty
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          push_neg at htn
          have h1 : g x ≤ n := ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg n)
            (by rw [ENNReal.ofReal_natCast]; exact min_le_right _ _)
          linarith
    have hlay : ∀ μ' : Measure X, ∫⁻ x, ENNReal.ofReal (g x) ∂μ' = ∫⁻ t in Set.Ioi 0, μ' {x | t < g x} :=
      fun μ' => lintegral_eq_lintegral_meas_lt μ' (Eventually.of_forall hgn) hgm.aemeasurable
    have h1 : ∫⁻ x, ENNReal.ofReal (g x) ∂(ν : Measure X) ≤
        atTop.liminf (fun k => ∫⁻ x, ENNReal.ofReal (g x) ∂(νs k : Measure X)) := by
      rw [hlay]
      simp_rw [hlay]
      calc ∫⁻ t in Set.Ioi 0, (ν : Measure X) {x | t < g x}
          ≤ ∫⁻ t in Set.Ioi 0, atTop.liminf (fun k => (νs k : Measure X) {x | t < g x}) :=
            lintegral_mono fun t => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (hopen t)
        _ ≤ atTop.liminf (fun k => ∫⁻ t in Set.Ioi 0, (νs k : Measure X) {x | t < g x}) :=
            lintegral_liminf_le (fun k => Antitone.measurable (fun s t hst =>
              measure_mono (fun x (hx : t < g x) => (lt_of_le_of_lt hst hx : s < g x))))
    have h2 : atTop.liminf (fun k => ∫⁻ x, ENNReal.ofReal (g x) ∂(νs k : Measure X)) ≤ M :=
      liminf_le_of_frequently_le' (Frequently.of_forall fun k =>
        (lintegral_mono fun x => by rw [hofg x]; exact min_le_left _ _).trans (hM k))
    calc ∫⁻ x, min (F x) n ∂(ν : Measure X) = ∫⁻ x, ENNReal.ofReal (g x) ∂(ν : Measure X) :=
          lintegral_congr fun x => (hofg x).symm
      _ ≤ M := h1.trans h2
  have hsup : ∀ x, F x = ⨆ n : ℕ, min (F x) n := fun x => by
    show F x = ⨆ n : ℕ, F x ⊓ (n : ℝ≥0∞)
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc ∫⁻ x, F x ∂(ν : Measure X) = ∫⁻ x, ⨆ n : ℕ, min (F x) n ∂(ν : Measure X) := lintegral_congr hsup
    _ = ⨆ n : ℕ, ∫⁻ x, min (F x) n ∂(ν : Measure X) :=
        lintegral_iSup (fun n => hFm.min measurable_const)
          (fun a b hab x => min_le_min_left (F x) (by exact_mod_cast hab))
    _ ≤ M := iSup_le htr

theorem cmNorm_rpow_open (m : ℕ) (s t q : ℝ) (hq : 0 < q) (c : ℝ≥0∞) :
    IsOpen {u : SmoothLocal | c < CP7MO02Probe.cmNorm m s t u ^ q} := by
  have he : {u : SmoothLocal | c < CP7MO02Probe.cmNorm m s t u ^ q} =
      ⋃ k, ⋃ (_ : k ≤ m), ⋃ x, ⋃ (_ : x ∈ Set.Icc s t),
        {u : SmoothLocal | c ^ q⁻¹ < (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞)} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    rw [← ENNReal.rpow_inv_lt_iff hq]
    unfold CP7MO02Probe.cmNorm
    simp only [lt_iSup_iff]
  rw [he]
  exact isOpen_iUnion fun k => isOpen_iUnion fun _ => isOpen_iUnion fun x => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (ENNReal.continuous_coe.comp (continuous_nnnorm.comp (continuous_jetEval k x)))

theorem measurable_of_open_superlevel {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (F : X → ℝ≥0∞) (hF : ∀ c : ℝ≥0∞, IsOpen {x | c < F x}) : Measurable F :=
  measurable_of_Ioi fun c => (hF c).measurableSet

/-- the periodic-extension bound for the weak limit, from a uniform bound for the canonical laws. -/
theorem limit_bound {β : ℕ → ℝ} (F : SmoothLocal → ℝ≥0∞) (hF : ∀ c : ℝ≥0∞, IsOpen {x | c < F x}) {M : ℝ≥0∞}
    (hμ : ∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
      CP7FP01Probe.IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ → ∫⁻ u, F u.val ∂μ ≤ M) :
    ∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
      ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
        (∀ k, CP7FP01Probe.IsFourierCanonicalLimit β (L k) (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
      ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
        (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
      ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
      ∫⁻ u, F u ∂(ν : Measure SmoothLocal) ≤ M := by
  intro L hL _ μ hcan νk hνk ν hν
  have hFm := measurable_of_open_superlevel F hF
  refine weak_lintegral_le hν F hF fun k => ?_
  rw [hνk k, lintegral_map hFm measurable_subtype_coe]
  exact hμ (L k) (hL k) (μ k) (hcan k)

/-! ### (E) expectation convergence -/

theorem clamp_sub_le {R : ℝ} (hR : 0 < R) (x : ℝ) : |x - max (-R) (min R x)| ≤ x ^ 2 / R := by
  rcases le_or_gt |x| R with h | h
  · have hc : max (-R) (min R x) = x := by
      rw [abs_le] at h
      rw [min_eq_right h.2, max_eq_right h.1]
    rw [hc, sub_self, abs_zero]
    positivity
  · have h1 : |x - max (-R) (min R x)| ≤ |x| := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx] at h
        rw [min_eq_left h.le, max_eq_right (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg hx]
        linarith
      · rw [abs_of_neg hx] at h
        rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith), abs_of_neg hx]
        linarith
    have h2 : |x| ≤ x ^ 2 / R := by
      rw [le_div_iff₀ hR, ← sq_abs]
      nlinarith [abs_nonneg x]
    linarith

theorem integral_clamp_err {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (g : X → ℝ) (hg : Continuous g)
    (hsq : Integrable (fun x => g x ^ 2) μ) {M : ℝ} (hM : ∫ x, g x ^ 2 ∂μ ≤ M) {R : ℝ} (hR : 0 < R) :
    |∫ x, g x ∂μ - ∫ x, max (-R) (min R (g x)) ∂μ| ≤ M / R := by
  have hgI : Integrable g μ := (hsq.add (integrable_const 1)).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      show |g x| ≤ g x ^ 2 + 1
      nlinarith [sq_nonneg (|g x| - 1), sq_abs (g x), abs_nonneg (g x)])
  have hcc : Continuous (fun x => max (-R) (min R (g x))) := continuous_const.max (continuous_const.min hg)
  have hφI : Integrable (fun x => max (-R) (min R (g x))) μ :=
    (integrable_const R).mono' hcc.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by linarith) (min_le_left _ _))
  rw [← integral_sub hgI hφI]
  calc |∫ x, (g x - max (-R) (min R (g x))) ∂μ| ≤ ∫ x, |g x - max (-R) (min R (g x))| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, g x ^ 2 / R ∂μ :=
        integral_mono (hgI.sub hφI).abs (hsq.div_const R) fun x => clamp_sub_le hR (g x)
    _ = (∫ x, g x ^ 2 ∂μ) / R := integral_div R _
    _ ≤ M / R := div_le_div_of_nonneg_right hM hR.le

theorem tendsto_integral_of_sq {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hlim : Tendsto νs atTop (𝓝 ν)) (g : X → ℝ) (hg : Continuous g) {M : ℝ} (hM0 : 0 ≤ M)
    (hik : ∀ k, Integrable (fun x => g x ^ 2) (νs k : Measure X)) (hMk : ∀ k, ∫ x, g x ^ 2 ∂(νs k : Measure X) ≤ M)
    (hiν : Integrable (fun x => g x ^ 2) (ν : Measure X)) (hMν : ∫ x, g x ^ 2 ∂(ν : Measure X) ≤ M) :
    Tendsto (fun k => ∫ x, g x ∂(νs k : Measure X)) atTop (𝓝 (∫ x, g x ∂(ν : Measure X))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := 4 * (M + 1) / ε with hR
  have hR0 : 0 < R := by positivity
  have hMR : M / R < ε / 4 := by
    rw [hR, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcc : Continuous (fun x => max (-R) (min R (g x))) := continuous_const.max (continuous_const.min hg)
  let φ : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨fun x => max (-R) (min R (g x)), hcc⟩ (2 * R)
    (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      constructor
      · linarith [le_max_left (-R) (min R (g x)), max_le (show -R ≤ R by linarith) (min_le_left R (g y))]
      · linarith [le_max_left (-R) (min R (g y)), max_le (show -R ≤ R by linarith) (min_le_left R (g x))])
  have hφ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) φ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hφ (ε / 2) (by linarith)
  refine ⟨N, fun k hk => ?_⟩
  have e1 := integral_clamp_err (νs k : Measure X) g hg (hik k) (hMk k) hR0
  have e2 := integral_clamp_err (ν : Measure X) g hg hiν hMν hR0
  have e3 := hN k hk
  simp only [φ, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, Real.dist_eq] at e3
  rw [Real.dist_eq]
  have := abs_sub_lt_iff.1 e3
  rw [abs_le] at e1 e2
  rw [abs_lt]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, this.1, this.2]

theorem sq_bounds_of_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) (hf : Measurable f)
    {M : ℝ≥0∞} (hMt : M < ⊤) (hb : ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ ≤ M) :
    Integrable (fun x => ‖f x‖ ^ 2) μ ∧ ∫ x, ‖f x‖ ^ 2 ∂μ ≤ M.toReal := by
  have he : ∀ x, ENNReal.ofReal (‖f x‖ ^ 2) = (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := fun x => by
    rw [ENNReal.rpow_two, enorm_pow_eq]
  have hm : Measurable (fun x => ‖f x‖ ^ 2) := (continuous_norm.measurable.comp hf).pow_const 2
  have hl : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ ≤ M := by simp_rw [he]; exact hb
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
    exact lt_of_le_of_lt hl hMt
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity) hm.aestronglyMeasurable]
    exact ENNReal.toReal_mono hMt.ne hl

theorem expect_conv {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hlim : Tendsto νs atTop (𝓝 ν)) (f : X → ℂ) (hf : Continuous f) {M : ℝ≥0∞} (hMt : M < ⊤)
    (hk : ∀ k, ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂(νs k : Measure X) ≤ M)
    (hν : ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂(ν : Measure X) ≤ M) :
    Integrable f (ν : Measure X) ∧ (∀ k, Integrable f (νs k : Measure X)) ∧
      Tendsto (fun k => ∫ x, f x ∂(νs k : Measure X)) atTop (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  have hfm := hf.measurable
  have hint : ∀ μ : Measure X, IsProbabilityMeasure μ → Integrable (fun x => ‖f x‖ ^ 2) μ → Integrable f μ :=
    fun μ _ h2 => (h2.add (integrable_const 1)).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        show ‖f x‖ ≤ ‖f x‖ ^ 2 + 1
        nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)])
  obtain ⟨hνI, hνM⟩ := sq_bounds_of_lintegral _ f hfm hMt hν
  have hkI := fun k => (sq_bounds_of_lintegral _ f hfm hMt (hk k))
  have hfν := hint _ inferInstance hνI
  have hfk := fun k => hint _ inferInstance (hkI k).1
  refine ⟨hfν, hfk, ?_⟩
  -- real and imaginary parts
  have hpart : ∀ (P : ℂ → ℝ), Continuous P → (∀ z, P z ^ 2 ≤ ‖z‖ ^ 2) →
      Tendsto (fun k => ∫ x, P (f x) ∂(νs k : Measure X)) atTop (𝓝 (∫ x, P (f x) ∂(ν : Measure X))) := by
    intro P hP hPle
    have hb : ∀ μ : Measure X, Integrable (fun x => ‖f x‖ ^ 2) μ → Integrable (fun x => P (f x) ^ 2) μ :=
      fun μ h => h.mono' ((hP.comp hf).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hPle _)
    have hle : ∀ μ : Measure X, Integrable (fun x => ‖f x‖ ^ 2) μ →
        ∫ x, P (f x) ^ 2 ∂μ ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := fun μ h => integral_mono (hb μ h) h fun x => hPle _
    exact tendsto_integral_of_sq hlim (fun x => P (f x)) (hP.comp hf) ENNReal.toReal_nonneg
      (fun k => hb _ (hkI k).1) (fun k => (hle _ (hkI k).1).trans (hkI k).2) (hb _ hνI) ((hle _ hνI).trans hνM)
  have hre := hpart Complex.re Complex.continuous_re (fun z => by
    have := Complex.abs_re_le_norm z
    nlinarith [abs_nonneg z.re, sq_abs z.re])
  have him := hpart Complex.im Complex.continuous_im (fun z => by
    have := Complex.abs_im_le_norm z
    nlinarith [abs_nonneg z.im, sq_abs z.im])
  have hdec : ∀ μ : Measure X, Integrable f μ →
      ∫ x, f x ∂μ = ((∫ x, (f x).re ∂μ : ℝ) : ℂ) + ((∫ x, (f x).im ∂μ : ℝ) : ℂ) * Complex.I := by
    intro μ h
    have h1 : Integrable (fun x => ((f x).re : ℂ)) μ := h.re.ofReal
    have h2 : Integrable (fun x => ((f x).im : ℂ) * Complex.I) μ := h.im.ofReal.mul_const _
    calc ∫ x, f x ∂μ = ∫ x, (((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun x => (Complex.re_add_im (f x)).symm)
      _ = _ := by rw [integral_add h1 h2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  rw [hdec _ hfν, show (fun k => ∫ x, f x ∂(νs k : Measure X)) = fun k =>
      ((∫ x, (f x).re ∂(νs k : Measure X) : ℝ) : ℂ) + ((∫ x, (f x).im ∂(νs k : Measure X) : ℝ) : ℂ) * Complex.I
    from funext fun k => hdec _ (hfk k)]
  exact ((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const _)

/-! ### (F) local polynomial tests -/

theorem ofReal_localJetSup_le (m : ℕ) (R : ℝ) (u : SmoothLocal) :
    ENNReal.ofReal (localJetSup m R u) ≤ CP7MO02Probe.cmNorm m (-R) R u := by
  by_cases htop : CP7MO02Probe.cmNorm m (-R) R u = ⊤
  · rw [htop]
    exact le_top
  · rw [← ENNReal.ofReal_toReal htop]
    apply ENNReal.ofReal_le_ofReal
    unfold localJetSup
    apply Real.sSup_le _ ENNReal.toReal_nonneg
    rintro _ ⟨⟨k, y⟩, ⟨hk, hy⟩, rfl⟩
    have h1 : (‖iteratedDeriv k u.toFun y‖₊ : ℝ≥0∞) ≤ CP7MO02Probe.cmNorm m (-R) R u := by
      unfold CP7MO02Probe.cmNorm
      exact le_iSup₂_of_le k hk (le_iSup₂_of_le y (abs_le.1 hy) le_rfl)
    have h2 := ENNReal.toReal_mono htop h1
    simpa using h2

theorem rpow_one_add_le (c : ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) : (1 + c) ^ p ≤ 2 ^ p * (1 + c ^ p) := by
  have h1 : 1 + c ≤ 2 * max 1 c := by
    rcases le_total 1 c with h | h
    · rw [max_eq_right h, two_mul]
      exact add_le_add_left h c
    · rw [max_eq_left h, two_mul]
      exact add_le_add_right h 1
  calc (1 + c) ^ p ≤ (2 * max 1 c) ^ p := ENNReal.rpow_le_rpow h1 hp
    _ = 2 ^ p * (max 1 c) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ 2 ^ p * (1 + c ^ p) := by
      gcongr
      rcases le_total 1 c with h | h
      · rw [max_eq_right h]
        exact le_add_self
      · rw [max_eq_left h, ENNReal.one_rpow]
        exact le_self_add

/-- the exponent used for a test of degree `d` -/
def obsExp (d : ℕ) (q : ℝ) : ℝ := max ((d : ℝ) * q) 1

theorem obs_pointwise (O : LocalPolynomialObservable) {m : ℕ} {R : ℝ} {d : ℕ} {C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hb : ∀ u : SmoothLocal, ‖O.eval u‖ ≤ C * (1 + localJetSup m R u) ^ d) (q : ℝ) (hq : 1 ≤ q) (u : SmoothLocal) :
    (‖O.eval u‖₊ : ℝ≥0∞) ^ q ≤
      ENNReal.ofReal C ^ q * 2 ^ obsExp d q * (1 + CP7MO02Probe.cmNorm m (-R) R u ^ obsExp d q) := by
  have hq0 : 0 ≤ q := by linarith
  have hl0 := localJetSup_nonneg m R hR u
  set c := CP7MO02Probe.cmNorm m (-R) R u with hc
  have h0 : (‖O.eval u‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal C * (1 + c) ^ d := by
    have h1 := ENNReal.ofReal_le_ofReal (hb u)
    rw [ofReal_norm, ENNReal.ofReal_mul hC, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add zero_le_one hl0, ENNReal.ofReal_one] at h1
    refine h1.trans ?_
    gcongr
    exact ofReal_localJetSup_le m R u
  have hexp : (d : ℝ) * q ≤ obsExp d q := le_max_left _ _
  have hexp0 : 0 ≤ obsExp d q := le_trans zero_le_one (le_max_right _ _)
  calc (‖O.eval u‖₊ : ℝ≥0∞) ^ q ≤ (ENNReal.ofReal C * (1 + c) ^ d) ^ q := ENNReal.rpow_le_rpow h0 hq0
    _ = ENNReal.ofReal C ^ q * (1 + c) ^ ((d : ℝ) * q) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    _ ≤ ENNReal.ofReal C ^ q * (1 + c) ^ obsExp d q :=
      mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow_of_exponent_le le_self_add hexp) zero_le
    _ ≤ ENNReal.ofReal C ^ q * (2 ^ obsExp d q * (1 + c ^ obsExp d q)) :=
      mul_le_mul_of_nonneg_left (rpow_one_add_le c hexp0) zero_le
    _ = _ := (mul_assoc _ _ _).symm

/-- the explicit test constant -/
def obsConst (C : ℝ) (q : ℝ) (R : ℝ) (m d : ℕ) (D : ℕ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal C ^ q * 2 ^ obsExp d q * (1 + cmConst (-R) R m ⌈obsExp d q⌉₊ D)

theorem obsConst_lt_top (C q R : ℝ) (hq : 0 ≤ q) (m d : ℕ) (D : ℕ → ℝ) : obsConst C q R m d D < ⊤ := by
  unfold obsConst
  have h1 := cmConst_lt_top (-R) R m ⌈obsExp d q⌉₊ D
  have h2 : ENNReal.ofReal C ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top
  have h3 : (2 : ℝ≥0∞) ^ obsExp d q ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (le_trans zero_le_one (le_max_right _ _)) (by norm_num)
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top h2.lt_top h3.lt_top) (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h1⟩)

theorem obs_mu_bound {β : ℕ → ℝ} (O : LocalPolynomialObservable) {m : ℕ} {R : ℝ} {d : ℕ} {C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hb : ∀ u : SmoothLocal, ‖O.eval u‖ ≤ C * (1 + localJetSup m R u) ^ d)
    (q : ℝ) (hq : 1 ≤ q) (D : ℕ → ℝ) (hD : ∀ k, MomentBound β k ⌈obsExp d q⌉₊ (D k))
    (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L))
    (hcan : CP7FP01Probe.IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ) :
    ∫⁻ u, (‖O.eval u.val‖₊ : ℝ≥0∞) ^ q ∂μ ≤ obsConst C q R m d D := by
  haveI := MO01Root.isProb_of_canonical β L (lt_of_lt_of_le one_pos hL) μ hcan
  have hq0 : 0 ≤ q := by linarith
  have hK : ENNReal.ofReal C ^ q * 2 ^ obsExp d q ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (le_trans zero_le_one (le_max_right _ _)) (by norm_num))
  calc ∫⁻ u, (‖O.eval u.val‖₊ : ℝ≥0∞) ^ q ∂μ
      ≤ ∫⁻ u, ENNReal.ofReal C ^ q * 2 ^ obsExp d q * (1 + CP7MO02Probe.cmNorm m (-R) R u.val ^ obsExp d q) ∂μ :=
        lintegral_mono fun u => obs_pointwise O hR hC hb q hq u.val
    _ = ENNReal.ofReal C ^ q * 2 ^ obsExp d q * (1 + ∫⁻ u, CP7MO02Probe.cmNorm m (-R) R u.val ^ obsExp d q ∂μ) := by
        rw [lintegral_const_mul' _ _ hK, lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
    _ ≤ obsConst C q R m d D := by
        unfold obsConst
        gcongr
        exact cm_mu_bound (-R) R m (obsExp d q) (le_max_right _ _) D hD L hL μ hcan

theorem obs_open (O : LocalPolynomialObservable) (q : ℝ) (hq : 0 ≤ q) (c : ℝ≥0∞) :
    IsOpen {u : SmoothLocal | c < (‖O.eval u‖₊ : ℝ≥0∞) ^ q} :=
  isOpen_lt continuous_const
    (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_coe.comp (continuous_nnnorm.comp O.continuous_eval)))

theorem one_le_ceil_of {q : ℝ} (hq : 1 ≤ q) : 1 ≤ ⌈q⌉₊ := by
  have := Nat.le_ceil q
  exact_mod_cast le_trans hq this

end NlsGge.InfiniteVolume.Moments.P1MO02
end

set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Moments
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe NlsGge.Signed.Periodic.CP7MO02Probe
open scoped ENNReal

/-- Formal statement. -/
theorem local_polynomial_moments :
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      -- (1) `sup_{L≥1} 𝔼 ‖u‖_{C^m(I)}^q < ∞` for every bounded compact `I = [s,t]`, `m ≥ 0`, real `q ≥ 1`; the same bound under `ν`
      (∀ (s t : ℝ), s ≤ t → ∀ (m : ℕ) (q : ℝ), 1 ≤ q → ∃ M : ℝ≥0∞, M < ⊤ ∧
        (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          ∫⁻ u, cmNorm m s t u.val ^ q ∂μ ≤ M) ∧
        (∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
          ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
            (∀ k, IsFourierCanonicalLimit β (L k) (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
          ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
            (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
          ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
          ∫⁻ u, cmNorm m s t u ^ q ∂(ν : Measure SmoothLocal) ≤ M)) ∧
      -- (2) every fixed test `O` (quantified FIRST) has all finite moments uniformly in `L ≥ 1`; the same bound under `ν`
      (∀ O : LocalPolynomialObservable, ∀ q : ℝ, 1 ≤ q → ∃ M : ℝ≥0∞, M < ⊤ ∧
        (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          ∫⁻ u, (‖O.eval u.val‖₊ : ℝ≥0∞) ^ q ∂μ ≤ M) ∧
        (∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
          ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
            (∀ k, IsFourierCanonicalLimit β (L k) (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
          ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
            (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
          ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
          ∫⁻ u, (‖O.eval u‖₊ : ℝ≥0∞) ^ q ∂(ν : Measure SmoothLocal) ≤ M)) ∧
      -- (3) expectation convergence of every fixed test along the weak limit
      (∀ O : LocalPolynomialObservable,
        ∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
          ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
            (∀ k, IsFourierCanonicalLimit β (L k) (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
          ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
            (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
          ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
          Integrable O.eval (ν : Measure SmoothLocal) ∧ (∀ k, Integrable O.eval (νk k : Measure SmoothLocal)) ∧
          Tendsto (fun k => ∫ u, O.eval u ∂(νk k : Measure SmoothLocal)) atTop
            (𝓝 (∫ u, O.eval u ∂(ν : Measure SmoothLocal))))) ∧
    -- (4) fixed reference, finite correction support: all (periodic) bounds uniform on compact coefficient sets
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ), IsConvexReferenceWith p b σ BS η →
      ∀ (m' : ℕ) (Kc : Set (Fin (m' + 1) → ℝ)), IsCompact Kc →
      (∀ (s t : ℝ), s ≤ t → ∀ (m : ℕ) (q : ℝ), 1 ≤ q → ∃ M : ℝ≥0∞, M < ⊤ ∧
        ∀ c ∈ Kc,
          (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            IsFourierCanonicalLimit (correctedCoefficients σ m' c) L (lt_of_lt_of_le one_pos hL) μ →
            ∫⁻ u, cmNorm m s t u.val ^ q ∂μ ≤ M) ∧
          -- r2 (review c8612a0d): the ν-limit bound, same `M` (06:283-285)
          (∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
            ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
              (∀ k, IsFourierCanonicalLimit (correctedCoefficients σ m' c) (L k)
                (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
            ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
              (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
            ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
            ∫⁻ u, cmNorm m s t u ^ q ∂(ν : Measure SmoothLocal) ≤ M)) ∧
      (∀ O : LocalPolynomialObservable, ∀ q : ℝ, 1 ≤ q → ∃ M : ℝ≥0∞, M < ⊤ ∧
        ∀ c ∈ Kc,
          (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            IsFourierCanonicalLimit (correctedCoefficients σ m' c) L (lt_of_lt_of_le one_pos hL) μ →
            ∫⁻ u, (‖O.eval u.val‖₊ : ℝ≥0∞) ^ q ∂μ ≤ M) ∧
          -- r2 (review c8612a0d): the ν-limit bound, same `M` (06:283-285)
          (∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
            ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
              (∀ k, IsFourierCanonicalLimit (correctedCoefficients σ m' c) (L k)
                (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
            ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
              (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
            ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
            ∫⁻ u, (‖O.eval u‖₊ : ℝ≥0∞) ^ q ∂(ν : Measure SmoothLocal) ≤ M)))  := by
  refine ⟨fun p b hp hb β hβ => ⟨?_, ?_, ?_⟩, fun p b hp hb σ BS η hσ m' Kc hKc => ⟨?_, ?_⟩⟩
  · -- (1)
    intro s t _ m q hq
    choose D _ hD using fun k => P1MO02.provider_admissible hp hb hβ k ⌈q⌉₊ (P1MO02.one_le_ceil_of hq)
    exact ⟨P1MO02.cmConst s t m ⌈q⌉₊ D, P1MO02.cmConst_lt_top _ _ _ _ _,
      fun L hL μ hcan => P1MO02.cm_mu_bound s t m q hq D hD L hL μ hcan,
      P1MO02.limit_bound _ (P1MO02.cmNorm_rpow_open m s t q (by linarith))
        (fun L hL μ hcan => P1MO02.cm_mu_bound s t m q hq D hD L hL μ hcan)⟩
  · -- (2)
    intro O q hq
    obtain ⟨m, R, d, C, hR, hC, hbd⟩ := O.polynomial_bound_seminorm
    choose D _ hD using fun k => P1MO02.provider_admissible hp hb hβ k ⌈P1MO02.obsExp d q⌉₊
      (P1MO02.one_le_ceil_of (le_max_right _ _))
    exact ⟨P1MO02.obsConst C q R m d D, P1MO02.obsConst_lt_top C q R (by linarith) m d D,
      fun L hL μ hcan => P1MO02.obs_mu_bound O hR hC hbd q hq D hD L hL μ hcan,
      P1MO02.limit_bound _ (P1MO02.obs_open O q (by linarith))
        (fun L hL μ hcan => P1MO02.obs_mu_bound O hR hC hbd q hq D hD L hL μ hcan)⟩
  · -- (3)
    intro O L hL hLt μ hcan νk hνk ν hν
    obtain ⟨m, R, d, C, hR, hC, hbd⟩ := O.polynomial_bound_seminorm
    choose D _ hD using fun k => P1MO02.provider_admissible hp hb hβ k ⌈P1MO02.obsExp d 2⌉₊
      (P1MO02.one_le_ceil_of (le_max_right _ _))
    have hμb := fun L hL μ hcan => P1MO02.obs_mu_bound (β := β) O hR hC hbd 2 one_le_two D hD L hL μ hcan
    have hFm : Measurable (fun u : SmoothLocal => (‖O.eval u‖₊ : ℝ≥0∞) ^ (2 : ℝ)) :=
      P1MO02.measurable_of_open_superlevel _ (P1MO02.obs_open O 2 (by norm_num))
    refine P1MO02.expect_conv hν O.eval O.continuous_eval (P1MO02.obsConst_lt_top C 2 R (by norm_num) m d D)
      (fun k => ?_) (P1MO02.limit_bound _ (P1MO02.obs_open O 2 (by norm_num)) hμb L hL hLt μ hcan νk hνk ν hν)
    rw [hνk k, lintegral_map hFm measurable_subtype_coe]
    exact hμb (L k) (hL k) (μ k) (hcan k)
  · -- (4)(i)
    intro s t _ m q hq
    choose D _ hD using fun k => P1MO02.provider_corrected hp hb hσ m' Kc hKc k ⌈q⌉₊ (P1MO02.one_le_ceil_of hq)
    exact ⟨P1MO02.cmConst s t m ⌈q⌉₊ D, P1MO02.cmConst_lt_top _ _ _ _ _, fun c hc =>
      ⟨fun L hL μ hcan => P1MO02.cm_mu_bound s t m q hq D (fun k => hD k c hc) L hL μ hcan,
        P1MO02.limit_bound _ (P1MO02.cmNorm_rpow_open m s t q (by linarith))
          (fun L hL μ hcan => P1MO02.cm_mu_bound s t m q hq D (fun k => hD k c hc) L hL μ hcan)⟩⟩
  · -- (4)(ii)
    intro O q hq
    obtain ⟨m, R, d, C, hR, hC, hbd⟩ := O.polynomial_bound_seminorm
    choose D _ hD using fun k => P1MO02.provider_corrected hp hb hσ m' Kc hKc k ⌈P1MO02.obsExp d q⌉₊
      (P1MO02.one_le_ceil_of (le_max_right _ _))
    exact ⟨P1MO02.obsConst C q R m d D, P1MO02.obsConst_lt_top C q R (by linarith) m d D, fun c hc =>
      ⟨fun L hL μ hcan => P1MO02.obs_mu_bound O hR hC hbd q hq D (fun k => hD k c hc) L hL μ hcan,
        P1MO02.limit_bound _ (P1MO02.obs_open O q (by linarith))
          (fun L hL μ hcan => P1MO02.obs_mu_bound O hR hC hbd q hq D (fun k => hD k c hc) L hL μ hcan)⟩⟩

end NlsGge.InfiniteVolume.Moments
end
