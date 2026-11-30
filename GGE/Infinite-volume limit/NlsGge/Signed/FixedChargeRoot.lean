import NlsGge.Signed.FixedChargeRoot.Props
import NlsGge.Signed.FixedChargeRoot.Transfer
import NlsGge.Signed.FixedChargeRoot.Common
import NlsGge.Signed.FixedChargeReservesConsequences
import NlsGge.Signed.FixedChargeReservesPartial
import NlsGge.InfiniteVolume.Moments.ReferenceReservesPassage
import NlsGge.InfiniteVolume.Moments.ReferenceReservesFourierBounds
import NlsGge.Signed.FourierPartitionBoundSchurFinal
import NlsGge.Signed.FiniteTiltsFP05FP11Statement

/-! sonnet-a FP-11 root, part D: reserve assembly (limit bound by truncation, Fourier floor, root).
Uses parts Props, B, C. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace NlsGge.Signed.Periodic.FixedChargeRoot
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Limit expectation bound by bounded high-Sobolev tests and monotone truncation. -/
theorem limit_lintegral_lt_top (L : ℝ) (hL : 0 < L) (k : ℕ) (d : ℝ)
    (νF : ℕ → Measure (SmoothPeriodic L)) [∀ N, IsProbabilityMeasure (νF N)]
    (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ]
    (hweak : WeakSob L hL (max 1 k) atTop νF μ) (D : ℝ)
    (hint : ∀ N, Integrable (fun u : SmoothPeriodic L => Real.exp (d * periodCharge k L u.val.toFun)) (νF N))
    (hbound : ∀ N, (∫ u : SmoothPeriodic L, Real.exp (d * periodCharge k L u.val.toFun) ∂νF N) ≤ D) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun)) ∂μ) < ⊤ := by
  set w : SmoothPeriodic L → ℝ := fun u => Real.exp (d * periodCharge k L u.val.toFun) with hwdef
  have hw : Measurable w := Real.measurable_exp.comp
    (((FiniteGap.measurable_periodCharge_smoothLocal L k).comp measurable_subtype_coe).const_mul d)
  have hw0 : ∀ u, 0 ≤ w u := fun u => Real.exp_nonneg _
  have hsum : ∀ u : SmoothPeriodic L, (∑ i : Fin 1, (fun _ : Fin 1 => d) i *
      periodCharge ((fun _ : Fin 1 => k) i) L u.val.toFun) = d * periodCharge k L u.val.toFun := by
    intro u; simp
  have hM : ∀ M : ℕ, (∫ u, min (w u) (M : ℝ) ∂μ) ≤ D := by
    intro M
    have ht := tendsto_charge_truncations L hL (max 1 k) 1 (fun _ => k) (fun _ => d) (le_max_left _ _)
      (fun _ => le_max_right _ _) νF μ hweak (M : ℝ) (Nat.cast_nonneg M)
    simp only [hsum] at ht
    refine le_of_tendsto' ht fun N => ?_
    have hmi : Integrable (fun u => min (w u) (M : ℝ)) (νF N) :=
      (hint N).mono' (hw.min measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hw0 u) (Nat.cast_nonneg M))]
          exact min_le_left _ _)
    exact (integral_mono hmi (hint N) fun u => min_le_left _ _).trans (hbound N)
  have hw' : Measurable (fun u => ENNReal.ofReal (w u)) := ENNReal.measurable_ofReal.comp hw
  have hle := FixedCharge.lintegral_le_of_truncations μ (fun u => ENNReal.ofReal (w u)) hw' (ENNReal.ofReal D) (by
    intro M
    have hmi : Integrable (fun u => min (w u) (M : ℝ)) μ :=
      (integrable_const (M : ℝ)).mono' (hw.min measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hw0 u) (Nat.cast_nonneg M))]
          exact min_le_right _ _)
    have heq : (fun u => min (ENNReal.ofReal (w u)) (M : ℝ≥0∞)) =
        fun u => ENNReal.ofReal (min (w u) (M : ℝ)) := by
      funext u
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_min]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hmi
      (Filter.Eventually.of_forall fun u => le_min (hw0 u) (Nat.cast_nonneg M))]
    exact ENNReal.ofReal_le_ofReal (hM M))
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

end NlsGge.Signed.Periodic.FixedChargeRoot


/-! sonnet-a FP-11 root, part E: the conditional root.  `fixed_charge_reference_reserve_of_FP04_FP06` has the
approved FP-11 type `FP11Statement` as conclusion, under exactly the two named hypotheses `FP04Statement`,
`FP06Statement` (complete approved FP-04 / FP-06 propositions, not proved here).  FP-02 (guards), FP-13
(`fourier_partition_upper_bound`), IN-FINITE-PERTURBATION and the hierarchy helper theorems are used as proved. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace NlsGge.Signed.Periodic.FixedChargeRoot
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume.Moments.ReferenceReserves

theorem fixed_charge_reference_reserve_of_FP04_FP06 (hFP04 : FP04Statement) (hFP06 : FP06Statement) :
    FP11Statement := by
  intro p b hp hb σ B η hσ L hL k
  intro d
  have hσ' : IsConvexReference p b σ := ⟨B, η, hσ⟩
  have hp0 : 0 < p := by linarith
  -- Fourier guards (FP-02) for the reference and its quarter decrement
  choose hEF hEFd hPF hFF hPFd hFFd hrest using fun N : ℕ => FixedCharge.fourier_quarter_reserve hp hb hσ L hL N k
  have hprobF : ∀ N, IsProbabilityMeasure (CP7FP11Probe.fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)) :=
    fun N => (hrest N).1
  -- finite-gap reserve and guards (conditional on FP-04 only)
  obtain ⟨hEG, hPG, hFG, hprobG, hmeasw, D2, hD2, hbG, hsupG⟩ :=
    FixedCharge.fixed_charge_reference_reserve_finiteGap_partial_of_FP04 hFP04 p b hp hb σ B η hσ L hL k
  -- common limit
  obtain ⟨Z, μ, hZ, hμp, hF, hG⟩ := common_limit_data hFP04 hFP06 p b hp hb σ hσ' L hL
  obtain ⟨hrel, hweakF⟩ := hF hEF hPF hFF
  -- Fourier floor from the positive limit of the relative normalizers
  have hpos0 : ∀ N, 0 < (CP7FP11Probe.fourierPartition σ L hL N (hEF N)).toReal /
      ∏ n ∈ CP7FP11Probe.modes N, Real.pi / evenSeries σ (physicalFrequency L n) := by
    intro N
    refine div_pos (ENNReal.toReal_pos (hPF N).ne' (hFF N).ne) (Finset.prod_pos fun n _ => ?_)
    exact div_pos Real.pi_pos (IsConvexReference.evenSeries_pos hp0 hσ' _)
  obtain ⟨c, hc, hden⟩ := FixedCharge.exists_pos_le_of_tendsto hpos0 hZ hrel
  -- uniform FP-13 numerator bound for the decremented reference
  have hdecRef : IsConvexReference p b (decrementSeq p b σ k (η / 4)) :=
    ⟨_, _, uniform_reference_decrement hp hb hσ k⟩
  obtain ⟨C, hC, hnum⟩ := fourier_uniform_relative_partition_upper_partial_of_FP13
    (fun p b hp hb σ hσ L hL => fourier_partition_upper_bound p b hp hb σ hσ L hL)
    p b hp hb (decrementSeq p b σ k (η / 4)) hdecRef L hL
  obtain ⟨DF, hDF, hbF, hsupF⟩ := FixedCharge.fourier_uniform_reserve_of_relative_bounds hp hb hσ L hL k
    hEF hEFd hPF hFF hPFd hFFd c C hc hC hden (fun N => hnum N (hEFd N))
  refine ⟨hEF, hPF, hFF, hEG, hPG, hFG, ?_⟩
  intro νF νG
  have wF : ∀ m : ℕ, WeakSob L hL m atTop νF μ := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact weakSob_zero_of_one L hL _ _ _ (hweakF 1 le_rfl)
    · exact hweakF m hm
  refine ⟨μ, hμp, hprobF, hprobG, fun m H => ⟨wF m H, fun Λs hmono hexh => ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact weakSob_zero_of_one L hL _ _ _ (hG Λs hmono hexh (fun j => hEG (Λs j)) (fun j => hPG (Λs j)) (fun j => hFG (Λs j)) 1 le_rfl) H
    · exact hG Λs hmono hexh (fun j => hEG (Λs j)) (fun j => hPG (Λs j)) (fun j => hFG (Λs j)) m hm H
  · intro w
    refine ⟨?_, ?_⟩
    · exact ENNReal.measurable_ofReal.comp hmeasw
    · have : ∀ N, IsProbabilityMeasure (νF N) := hprobF
      have : IsProbabilityMeasure μ := hμp
      have hlim := limit_lintegral_lt_top L hL k (η * factorialWeight p b k / 4) νF μ
        (hweakF (max 1 k) (le_max_left _ _)) DF (fun N => (hbF N).1) (fun N => (hbF N).2)
      exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hsupF, hsupG⟩, hlim⟩

end NlsGge.Signed.Periodic.FixedChargeRoot


/-!
sha256 a75fa8d9..., verbatim), under the two named hypotheses; plus the type-equality witness with `FP11Statement`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FixedChargeRoot
open CP7FP11Probe

/-- thm:FP-11, approved type, CONDITIONAL on the complete approved FP-04 and FP-06 propositions. -/
theorem fixed_charge_reference_reserve_of_FP04_FP06_explicit (hFP04 : FP04Statement) (hFP06 : FP06Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L) (k : ℕ) :
    let d : ℝ := η * factorialWeight p b k / 4
    ∃ (hEF : ∀ N : ℕ, FourierEnergySummable σ L hL N)
      (hPF : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hEF N))
      (hFF : ∀ N : ℕ, fourierPartition σ L hL N (hEF N) < ⊤)
      (hEG : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hPG : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ))
      (hFG : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ) < ⊤),
    let νF := fun N => fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)
    let νG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)
    ∃ μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧
      (∀ N, IsProbabilityMeasure (νF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νG Λ)) ∧
      (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
          Tendsto (fun j => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νG (Λs j))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
      let w : SmoothPeriodic L → ℝ≥0∞ := fun u =>
        ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun))
      Measurable w ∧
      ((⨆ N : ℕ, ∫⁻ u, w u ∂νF N) +
        (⨆ Λ : Finset ℤ, ∫⁻ u, w u ∂νG Λ) + ∫⁻ u, w u ∂μ < ⊤) :=
  fixed_charge_reference_reserve_of_FP04_FP06 hFP04 hFP06 p b hp hb σ B η hσ L hL k

/-- Type-equality witness: the approved explicit-binder type (with the two hypotheses prefixed) is the
proposition `FP04Statement → FP06Statement → FP11Statement`. -/
theorem fixed_charge_reference_reserve_type_eq_approved :
    (∀ (hFP04 : FP04Statement) (hFP06 : FP06Statement)
      (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
      (hσ : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L) (k : ℕ),
      let d : ℝ := η * factorialWeight p b k / 4
      ∃ (hEF : ∀ N : ℕ, FourierEnergySummable σ L hL N)
        (hPF : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hEF N))
        (hFF : ∀ N : ℕ, fourierPartition σ L hL N (hEF N) < ⊤)
        (hEG : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
        (hPG : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ))
        (hFG : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ) < ⊤),
      let νF := fun N => fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)
      let νG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)
      ∃ μ : Measure (SmoothPeriodic L),
        IsProbabilityMeasure μ ∧
        (∀ N, IsProbabilityMeasure (νF N)) ∧
        (∀ Λ, IsProbabilityMeasure (νG Λ)) ∧
        (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
          Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νF N)
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ)) ∧
          ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
            Tendsto (fun j => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νG (Λs j))
              atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
        let w : SmoothPeriodic L → ℝ≥0∞ := fun u =>
          ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun))
        Measurable w ∧
        ((⨆ N : ℕ, ∫⁻ u, w u ∂νF N) +
          (⨆ Λ : Finset ℤ, ∫⁻ u, w u ∂νG Λ) + ∫⁻ u, w u ∂μ < ⊤)) =
    (FP04Statement → FP06Statement → FP11Statement) := rfl


end NlsGge.Signed.Periodic.FixedChargeRoot

