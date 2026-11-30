import NlsGge.Signed.PeriodicInvarianceLimit
import NlsGge.Signed.FP06Chain
import NlsGge.Hierarchy.Positive.Coercivity
import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.SymbolDefinitions
import NlsGge.InfiniteVolume.Fields.Weighted


/-!
wt/q2/NlsGge/InfiniteVolume/Moments/DerivativeMomentsCoercivity.lean (e35d42ff; HELPER_PROOF_REVIEW_PASS; clause 1).

and the namespace block), over the frozen CP7FP08Probe constants (PeriodicInvarianceDefinitions.lean, same names and
bodies as the approved file; checked by the probe). -/

/-! Deterministic specialization of certified fixed-charge coercivity.
This supporting result is the first displayed estimate of CP7 MO-14;
it asserts no canonical-law moment or invariance result. -/
set_option autoImplicit false
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Moments

/-- The charge order used for the fixed even derivative moment is at least the derivative order. -/
theorem derivative_moment_order_le (m q : ℕ) (hq : 1 ≤ q) :
    m ≤ q * (m + 1) - 1 := by
  have h := Nat.mul_le_mul_right (m + 1) hq
  omega

/-- The real coercivity exponent at the chosen charge order is exactly `2q`. -/
theorem derivative_moment_exponent (m q : ℕ) (hq : 1 ≤ q) :
    2 * (((q * (m + 1) - 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) = (2 * q : ℕ) := by
  have hpos : 1 ≤ q * (m + 1) := by
    have h := Nat.mul_le_mul_right (m + 1) hq
    omega
  have hn : q * (m + 1) - 1 + 1 = q * (m + 1) := Nat.sub_add_cancel hpos
  have hr : (((q * (m + 1) - 1 : ℕ) : ℝ) + 1) = (q : ℝ) * ((m : ℝ) + 1) := by
    exact_mod_cast hn
  rw [hr]
  push_cast
  field_simp

/-- Every fixed even derivative moment on a period is controlled by one fixed charge,
with a constant chosen before the positive period and the smooth periodic field. -/
theorem integral_derivative_even_pow_le_periodCharge (m q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (u : ℝ → ℂ),
      0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
      (∫ x in (0 : ℝ)..L, ‖iteratedDeriv m u x‖ ^ (2 * q)) ≤
        C * NlsGge.Hierarchy.Positive.periodCharge (q * (m + 1) - 1) L u := by
  obtain ⟨C, hC, _⟩ := NlsGge.Hierarchy.Positive.fixed_charge_coercivity (q * (m + 1) - 1)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro L u hL hu hp
  have h := hC L u hL hu hp m (derivative_moment_order_le m q hq)
  rw [derivative_moment_exponent m q hq] at h
  simp only [Real.rpow_natCast] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (NlsGge.Hierarchy.Positive.periodCharge_nonneg _ L hL.le u))
end NlsGge.InfiniteVolume.Moments

/-! ===== P1 (2026-11-24): MO-14 clause 2 and root.  Source proof 06:225-232: translation invariance (FP-08 spatial
clause, `Invariance.canonical_translate_invariant`), Tonelli over one period, the deterministic clause 1 at
`j = q(m+1)-1`, and the MO-01 fixed-index charge mean (`FP06ChainD1.mo01_holds`, clause (1)); division by `L ≥ 1`.
Expectations stay in `ℝ≥0∞` until finiteness is proved; integrability is proved before the real integral. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff

namespace NlsGge.InfiniteVolume.Moments.P1MO14
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe

/-- joint continuity of `(u, y) ↦ ∂^m u(y)` on smooth periodic fields. -/
theorem continuous_deriv_eval (L : ℝ) (m : ℕ) :
    Continuous (fun q : SmoothPeriodic L × ℝ => iteratedDeriv m q.1.val.toFun q.2) := by
  haveI : LocallyCompactSpace (((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
    (⊤ : TopologicalSpace.Opens ℝ).isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hj : Continuous (fun u : SmoothPeriodic L => SmoothField.jet m u.val) :=
    (SmoothField.continuous_jet m).comp continuous_subtype_val
  have hy : Continuous (fun y : ℝ => (⟨y, Set.mem_univ y⟩ : ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))) :=
    continuous_id.subtype_mk _
  exact continuous_eval.comp ((hj.comp continuous_fst).prodMk (hy.comp continuous_snd))

theorem clause2 {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} (hβ : IsAdmissible p b β)
    (μ : (L : ℝ) → 0 < L → Measure (SmoothPeriodic L))
    (hμp : ∀ (L : ℝ) (hL : 0 < L), IsProbabilityMeasure (μ L hL))
    (hμc : ∀ (L : ℝ) (hL : 0 < L), IsFourierCanonicalLimit β L hL (μ L hL))
    (m q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ x : ℝ,
        Integrable (fun u : SmoothPeriodic L => ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) (μ L hL) ∧
        (∫ u : SmoothPeriodic L, ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q) ∂μ L hL) ≤ C := by
  obtain ⟨C1, hC1, hdet⟩ := integral_derivative_even_pow_le_periodCharge m q hq
  obtain ⟨CW, hCW, hMO⟩ := NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds.1 p b hp hb β hβ
  set j : ℕ := q * (m + 1) - 1 with hj
  have hfw : 0 < factorialWeight p b j :=
    div_pos (pow_pos hb _) (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.factorial_pos j)) p)
  have hc0 : 0 ≤ ((j : ℝ) + 1) ^ (p / 2 - 1) := Real.rpow_nonneg (by positivity) _
  set K : ℝ := CW * ((j : ℝ) + 1) ^ (p / 2 - 1) / factorialWeight p b j with hK
  have hK0 : 0 ≤ K := div_nonneg (mul_nonneg hCW hc0) hfw.le
  refine ⟨C1 * K, mul_nonneg hC1 hK0, ?_⟩
  intro L hL hL1 x
  haveI := hμp L hL
  have hcan : IsFourierCanonicalLimit β L hL (μ L hL) := hμc L hL
  obtain ⟨hcmfin, hcmb⟩ := hMO j L hL1 (μ L hL) hcan
  set cm := NlsGge.Signed.Periodic.CP7MO01Probe.chargeMeanExt j L (μ L hL) with hcm
  have hcont := continuous_deriv_eval L m
  have hgm : ∀ y : ℝ, Measurable (fun u : SmoothPeriodic L =>
      ENNReal.ofReal (‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q))) := fun y =>
    ENNReal.measurable_ofReal.comp
      (((continuous_norm.comp (hcont.comp (Continuous.prodMk continuous_id continuous_const))).pow _).measurable)
  have hjoint : Measurable (Function.uncurry fun (u : SmoothPeriodic L) (y : ℝ) =>
      ENNReal.ofReal (‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q))) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm.comp hcont).pow _).measurable
  -- translation invariance: the expected moment does not depend on the point
  have hinv : ∀ y : ℝ, ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q)) ∂(μ L hL) =
      ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) ∂(μ L hL) := by
    intro y
    obtain ⟨hTm, hT⟩ := Invariance.canonical_translate_invariant β L hL (μ L hL) hcan (y - x)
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
  set I := ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) ∂(μ L hL) with hI
  -- one period: Tonelli + clause 1 + MO-01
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
    have hton := lintegral_lintegral_swap (μ := μ L hL) (ν := volume.restrict (Set.Ioc (0 : ℝ) L))
      (f := fun (u : SmoothPeriodic L) (y : ℝ) => ENNReal.ofReal (‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q)))
      hjoint.aemeasurable
    have hR : ∫⁻ y in Set.Ioc (0 : ℝ) L, ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv m u.val.toFun y‖ ^ (2 * q)) ∂(μ L hL) =
        I * ENNReal.ofReal L := by
      simp_rw [hinv]
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    rw [← hR, ← hton, hcm]
    unfold NlsGge.Signed.Periodic.CP7MO01Probe.chargeMeanExt
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun u => hper u
  have hL0 : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.2 hL).ne'
  have hIle : I ≤ ENNReal.ofReal C1 * cm / ENNReal.ofReal L :=
    (ENNReal.le_div_iff_mul_le (Or.inl hL0) (Or.inl ENNReal.ofReal_ne_top)).2 hkey
  have hnum : ENNReal.ofReal C1 * cm ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcmfin.ne
  have hItop : I < ⊤ := lt_of_le_of_lt hIle (ENNReal.div_lt_top hnum hL0)
  -- the real bound
  have hcmK : cm.toReal ≤ K * L := by
    have h1 : factorialWeight p b j * cm.toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1) * L := by
      have h2 := hcmb
      rw [div_mul_eq_mul_div, div_le_iff₀ hL] at h2
      exact h2
    rw [hK, div_mul_eq_mul_div, le_div_iff₀ hfw]
    linarith
  have hIreal : I.toReal ≤ C1 * K := by
    have h1 := ENNReal.toReal_mono (ENNReal.div_lt_top hnum hL0).ne hIle
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC1, ENNReal.toReal_ofReal hL.le] at h1
    calc I.toReal ≤ C1 * cm.toReal / L := h1
      _ ≤ C1 * (K * L) / L := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcmK hC1) hL.le
      _ = C1 * K := by field_simp
  have hfm : Measurable (fun u : SmoothPeriodic L => ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) :=
    ((continuous_norm.comp (hcont.comp (Continuous.prodMk continuous_id continuous_const))).pow _).measurable
  have hInt : Integrable (fun u : SmoothPeriodic L => ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) (μ L hL) := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u => by positivity)]
    exact hItop
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => by positivity) hfm.aestronglyMeasurable]
  exact hIreal

end NlsGge.InfiniteVolume.Moments.P1MO14

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff

namespace NlsGge.InfiniteVolume.Moments
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe

/--
No charge mean, invariance or derivative moment is a hypothesis. -/
theorem period_independent_derivative_moments :
    (∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        (∫ x in (0 : ℝ)..L, ‖iteratedDeriv m u x‖ ^ (2 * q)) ≤
          C * periodCharge (q * (m + 1) - 1) L u) ∧
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∀ μ : (L : ℝ) → 0 < L → Measure (SmoothPeriodic L),
        (∀ (L : ℝ) (hL : 0 < L), IsProbabilityMeasure (μ L hL)) →
        (∀ (L : ℝ) (hL : 0 < L), IsFourierCanonicalLimit β L hL (μ L hL)) →
      ∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ x : ℝ,
          Integrable (fun u : SmoothPeriodic L => ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) (μ L hL) ∧
          (∫ u : SmoothPeriodic L, ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q) ∂μ L hL) ≤ C) := by
  refine ⟨integral_derivative_even_pow_le_periodCharge, ?_⟩
  intro p b hp hb β hβ μ hμp hμc m q hq
  exact P1MO14.clause2 hp hb hβ μ hμp hμc m q hq

end NlsGge.InfiniteVolume.Moments
end
