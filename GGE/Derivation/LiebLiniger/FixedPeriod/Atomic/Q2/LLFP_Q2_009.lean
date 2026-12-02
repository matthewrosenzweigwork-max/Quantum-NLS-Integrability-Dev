import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_009Tail
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_008

/-! LLFP-Q2-009: uniform integrability of polynomials along the extracted Husimi laws, their
convergence to the weak-limit integral, and the radial moment bound of the limit.

Setting (the accepted LLFP-Q2-008 data): `ε_l > 0`, `ε_l → 0`, `ε_l N_l → M`, unit `ψ_l` in the
`N_l`-particle sector, one orthonormal `d`-mode frame `e`, and a strictly increasing `φ` along
which the `d`-mode Husimi laws `η_l` of `ψ_{φ(l)}` converge weakly to `ν` on `ℂ^d`.

Polynomial `b` on `ℂ^d`: `llfpQ2009Eval P z = P(z, z̄)` for `P ∈ ℂ[z_1..z_d, z̄_1..z̄_d]`
(see `LLFP_Q2_009Growth`). The radial variable is `s(z) = ∑ j, ‖z j‖²` and `‖z‖^(2r) = s^r`.

Weak convergence alone does not give convergence of polynomial integrals. The proof uses the
radial power `s^(D+1)`, which exceeds the total degree `D`, and the uniform bound from LLFP-Q2-007.
That bound gives uniform tails `∫_{s ≥ t} |b| dη_l ≤ C 2^D B / t`. The bounded continuous cutoff
`b·χ_t` is tested by weak convergence and the cutoff is removed by these tails. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.Quantum

/-- The continuous cutoff `χ_t(z) = clamp(2 - s(z)/t, 0, 1)`: `1` on `{s ≤ t}`, `0` on `{2t ≤ s}`. -/
def llfpQ2009Cutoff {d : ℕ} (t : ℝ) (z : Fin d → ℂ) : ℝ :=
  max 0 (min 1 (2 - (∑ j, ‖z j‖ ^ 2) / t))

/-- The cut-off polynomial `b·χ_t`, a continuous function on `ℂ^d` with bounded support. -/
def llfpQ2009Cut {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) (t : ℝ) (z : Fin d → ℂ) : ℂ :=
  llfpQ2009Eval P z * ((llfpQ2009Cutoff t z : ℝ) : ℂ)

theorem llfpQ2009Cutoff_nonneg {d : ℕ} (t : ℝ) (z : Fin d → ℂ) : 0 ≤ llfpQ2009Cutoff t z :=
  le_max_left _ _

theorem llfpQ2009Cutoff_le_one {d : ℕ} (t : ℝ) (z : Fin d → ℂ) : llfpQ2009Cutoff t z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem llfpQ2009Cutoff_eq_one {d : ℕ} {t : ℝ} (ht : 0 < t) {z : Fin d → ℂ}
    (hs : ∑ j, ‖z j‖ ^ 2 ≤ t) : llfpQ2009Cutoff t z = 1 := by
  have h1 : (∑ j, ‖z j‖ ^ 2) / t ≤ 1 := (div_le_one ht).2 hs
  unfold llfpQ2009Cutoff
  rw [min_eq_left (by linarith)]
  norm_num

theorem llfpQ2009Cutoff_eq_zero {d : ℕ} {t : ℝ} (ht : 0 < t) {z : Fin d → ℂ}
    (hs : 2 * t ≤ ∑ j, ‖z j‖ ^ 2) : llfpQ2009Cutoff t z = 0 := by
  have h2 : 2 ≤ (∑ j, ‖z j‖ ^ 2) / t := (le_div_iff₀ ht).2 hs
  unfold llfpQ2009Cutoff
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

theorem llfpQ2009_continuous_cutoff {d : ℕ} (t : ℝ) :
    Continuous (llfpQ2009Cutoff (d := d) t) := by
  unfold llfpQ2009Cutoff
  fun_prop

theorem llfpQ2009_continuous_cut {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) (t : ℝ) :
    Continuous (llfpQ2009Cut P t) := by
  unfold llfpQ2009Cut
  exact (llfpQ2009_continuous_eval P).mul
    (Complex.continuous_ofReal.comp (llfpQ2009_continuous_cutoff t))

/-- The cut-off polynomial is bounded by `C (1 + 2t)^D`, uniformly in `z`. -/
theorem llfpQ2009_cut_norm_le {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) {t : ℝ} (ht : 0 < t)
    (z : Fin d → ℂ) :
    ‖llfpQ2009Cut P t z‖ ≤ llfpQ2009Coeff P * (1 + 2 * t) ^ P.totalDegree := by
  have hC := llfpQ2009Coeff_nonneg P
  unfold llfpQ2009Cut
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (llfpQ2009Cutoff_nonneg t z)]
  by_cases hs : 2 * t ≤ ∑ j, ‖z j‖ ^ 2
  · rw [llfpQ2009Cutoff_eq_zero ht hs, mul_zero]
    exact mul_nonneg hC (pow_nonneg (by linarith) _)
  · push_neg at hs
    calc ‖llfpQ2009Eval P z‖ * llfpQ2009Cutoff t z ≤ ‖llfpQ2009Eval P z‖ :=
          mul_le_of_le_one_right (norm_nonneg _) (llfpQ2009Cutoff_le_one t z)
      _ ≤ llfpQ2009Coeff P * (1 + ∑ j, ‖z j‖ ^ 2) ^ P.totalDegree :=
          llfpQ2009_norm_eval_le P z
      _ ≤ llfpQ2009Coeff P * (1 + 2 * t) ^ P.totalDegree :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) _) hC

/-- The tail-controlled difference between the polynomial and its cutoff:
`‖∫ b dμ − ∫ b χ_t dμ‖ ≤ (C 2^D / t) ∫ s^(D+1) dμ`. -/
theorem llfpQ2009_integral_diff_le {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]
    (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) {t : ℝ} (ht : 1 ≤ t)
    (hint : Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1)) μ)
    (B : ℝ) (hB : ∫ z, (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1) ∂μ ≤ B) :
    ‖(∫ z, llfpQ2009Eval P z ∂μ) - ∫ z, llfpQ2009Cut P t z ∂μ‖ ≤
      llfpQ2009Coeff P * 2 ^ P.totalDegree / t * B := by
  have htpos : 0 < t := by linarith
  have hbi : Integrable (llfpQ2009Eval P) μ := llfpQ2009_integrable_eval P hint
  have hcut : Integrable (llfpQ2009Cut P t) μ :=
    Integrable.mono' hbi.norm (llfpQ2009_continuous_cut P t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        unfold llfpQ2009Cut
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (llfpQ2009Cutoff_nonneg t z)]
        exact mul_le_of_le_one_right (norm_nonneg _) (llfpQ2009Cutoff_le_one t z))
  have hmeas : MeasurableSet {z : Fin d → ℂ | t ≤ ∑ j, ‖z j‖ ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  have hpt : ∀ z, ‖llfpQ2009Eval P z - llfpQ2009Cut P t z‖ ≤
      Set.indicator {z : Fin d → ℂ | t ≤ ∑ j, ‖z j‖ ^ 2}
        (fun z => ‖llfpQ2009Eval P z‖) z := by
    intro z
    by_cases hz : t ≤ ∑ j, ‖z j‖ ^ 2
    · simp only [Set.indicator_apply, Set.mem_setOf_eq, if_pos hz]
      unfold llfpQ2009Cut
      have hc0 := llfpQ2009Cutoff_nonneg t z
      have hc1 := llfpQ2009Cutoff_le_one t z
      have hrw : llfpQ2009Eval P z - llfpQ2009Eval P z * ((llfpQ2009Cutoff t z : ℝ) : ℂ) =
          llfpQ2009Eval P z * (((1 - llfpQ2009Cutoff t z : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hrw, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - llfpQ2009Cutoff t z)]
      exact mul_le_of_le_one_right (norm_nonneg _) (by linarith)
    · simp only [Set.indicator_apply, Set.mem_setOf_eq, if_neg hz]
      have hs : ∑ j, ‖z j‖ ^ 2 ≤ t := le_of_lt (lt_of_not_ge hz)
      unfold llfpQ2009Cut
      rw [llfpQ2009Cutoff_eq_one htpos hs]
      simp
  have hind : Integrable (Set.indicator {z : Fin d → ℂ | t ≤ ∑ j, ‖z j‖ ^ 2}
      (fun z => ‖llfpQ2009Eval P z‖)) μ := hbi.norm.indicator hmeas
  rw [← integral_sub hbi hcut]
  refine (norm_integral_le_of_norm_le hind (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · exact hpt z
  rw [integral_indicator hmeas]
  have htail := llfpQ2009_setIntegral_tail_le (μ := μ) P t ht hint
  have hK : 0 ≤ llfpQ2009Coeff P * 2 ^ P.totalDegree / t :=
    div_nonneg (mul_nonneg (llfpQ2009Coeff_nonneg P) (by positivity)) htpos.le
  exact htail.trans (mul_le_mul_of_nonneg_left hB hK)

/-- Limit radial moment by lower semicontinuity: a weakly convergent sequence of laws whose
radial powers `∫ s^r` are bounded by `u_l → U` has a limit law with `s^r` integrable and
`∫ s^r dν ≤ U`. The proof truncates `s^r` by `min · n`, uses weak convergence for the bounded
continuous truncations, and passes to the limit by monotone convergence. -/
theorem llfpQ2009_limit_radial_moment {d : ℕ} (η : ℕ → ProbabilityMeasure (Fin d → ℂ))
    (ν : ProbabilityMeasure (Fin d → ℂ)) (hη : Tendsto η atTop (𝓝 ν)) (r : ℕ)
    (hint : ∀ l, Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r) (η l : Measure (Fin d → ℂ)))
    (u : ℕ → ℝ) (U : ℝ)
    (hu : ∀ l, ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(η l : Measure (Fin d → ℂ)) ≤ u l)
    (hU : Tendsto u atTop (𝓝 U)) :
    Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r) (ν : Measure (Fin d → ℂ)) ∧
      ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(ν : Measure (Fin d → ℂ)) ≤ U := by
  set x : (Fin d → ℂ) → ℝ := fun z => (∑ j, ‖z j‖ ^ 2) ^ r with hx
  have hxc : Continuous x := by
    rw [hx]; fun_prop
  have hx0 : ∀ z, 0 ≤ x z := fun z => pow_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) _
  -- truncations as bounded continuous functions
  let g : ℕ → (Fin d → ℂ) → ℝ := fun n z => min (x z) (n : ℝ)
  have hgc : ∀ n, Continuous (g n) := fun n => hxc.min continuous_const
  have hgb : ∀ n z, ‖g n z‖ ≤ (n : ℝ) := by
    intro n z
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hx0 z) (Nat.cast_nonneg n))]
    exact min_le_right _ _
  let F : ℕ → BoundedContinuousFunction (Fin d → ℂ) ℝ := fun n =>
    BoundedContinuousFunction.ofNormedAddCommGroup (g n) (hgc n) (n : ℝ) (hgb n)
  have hweak : ∀ n, Tendsto (fun l => ∫ z, g n z ∂(η l : Measure (Fin d → ℂ))) atTop
      (𝓝 (∫ z, g n z ∂(ν : Measure (Fin d → ℂ)))) := fun n =>
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hη) (F n)
  have hgint : ∀ n (μ : ProbabilityMeasure (Fin d → ℂ)), Integrable (g n) (μ : Measure (Fin d → ℂ)) :=
    fun n μ => Integrable.mono' (integrable_const (n : ℝ)) (hgc n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hgb n z)
  have hle : ∀ n l, ∫ z, g n z ∂(η l : Measure (Fin d → ℂ)) ≤ u l := fun n l =>
    (integral_mono (hgint n (η l)) (hint l) (fun z => min_le_left _ _)).trans (hu l)
  have hgn : ∀ n, ∫ z, g n z ∂(ν : Measure (Fin d → ℂ)) ≤ U := fun n =>
    le_of_tendsto_of_tendsto (hweak n) hU (Filter.Eventually.of_forall fun l => hle n l)
  -- monotone convergence in the lower-integral form
  have hlin : ∀ n, ∫⁻ z, ENNReal.ofReal (g n z) ∂(ν : Measure (Fin d → ℂ)) ≤ ENNReal.ofReal U := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hgint n ν)
      (Filter.Eventually.of_forall fun z => le_min (hx0 z) (Nat.cast_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hgn n)
  have hmono : Tendsto (fun n : ℕ => ∫⁻ z, ENNReal.ofReal (g n z) ∂(ν : Measure (Fin d → ℂ))) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal (x z) ∂(ν : Measure (Fin d → ℂ)))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) (Filter.Eventually.of_forall
      fun z => ?_) (Filter.Eventually.of_forall fun z => ?_)
    · exact ((hgc n).measurable.ennreal_ofReal).aemeasurable
    · intro n m hnm
      exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hnm))
    · apply ENNReal.tendsto_ofReal
      have hev : (fun _ : ℕ => x z) =ᶠ[atTop] (fun n : ℕ => min (x z) (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop ⌈x z⌉₊] with n hn
        exact (min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))).symm
      exact tendsto_const_nhds.congr' hev
  have hlim : ∫⁻ z, ENNReal.ofReal (x z) ∂(ν : Measure (Fin d → ℂ)) ≤ ENNReal.ofReal U :=
    le_of_tendsto hmono (Filter.Eventually.of_forall hlin)
  have hU0 : 0 ≤ U := ge_of_tendsto hU (Filter.Eventually.of_forall fun l =>
    (integral_nonneg fun z => hx0 z).trans (hu l))
  have hfin : Integrable x (ν : Measure (Fin d → ℂ)) := by
    refine ⟨hxc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hx0)]
    exact lt_of_le_of_lt hlim ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hx0)
    hxc.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hU0 hlim

/-- Convergence of polynomial integrals: if the laws converge weakly and the radial powers
`s^(D+1)` have a common bound `B` (along the sequence and for the limit), then
`∫ b dη_l → ∫ b dν`. The cutoff `b χ_t` is tested by weak convergence; the tails
`(C 2^D/t) B` are small for large `t`. -/
theorem llfpQ2009_tendsto_integral_eval {d : ℕ} (η : ℕ → ProbabilityMeasure (Fin d → ℂ))
    (ν : ProbabilityMeasure (Fin d → ℂ)) (hη : Tendsto η atTop (𝓝 ν))
    (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) (B : ℝ)
    (hint : ∀ l, Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1))
      (η l : Measure (Fin d → ℂ)))
    (hB : ∀ l, ∫ z, (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1) ∂(η l : Measure (Fin d → ℂ)) ≤ B)
    (hintν : Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1))
      (ν : Measure (Fin d → ℂ)))
    (hBν : ∫ z, (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1) ∂(ν : Measure (Fin d → ℂ)) ≤ B) :
    Tendsto (fun l => ∫ z, llfpQ2009Eval P z ∂(η l : Measure (Fin d → ℂ))) atTop
      (𝓝 (∫ z, llfpQ2009Eval P z ∂(ν : Measure (Fin d → ℂ)))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := llfpQ2009Coeff P * 2 ^ P.totalDegree with hKdef
  have hK0 : 0 ≤ K := mul_nonneg (llfpQ2009Coeff_nonneg P) (by positivity)
  set t : ℝ := max 1 (4 * (K * max B 0) / ε) with ht
  have ht1 : 1 ≤ t := le_max_left _ _
  have htpos : 0 < t := by linarith
  have ht2 : 4 * (K * max B 0) / ε ≤ t := le_max_right _ _
  have hsmall : K * max B 0 / t ≤ ε / 4 := by
    rw [div_le_iff₀ htpos]
    have := (div_le_iff₀ hε).1 ht2
    linarith
  -- the tail bound is uniformly small on both the sequence and the limit
  have htail : ∀ μ : ProbabilityMeasure (Fin d → ℂ),
      ∀ hμ : Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1))
        (μ : Measure (Fin d → ℂ)), ∀ hBμ : ∫ z, (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1)
        ∂(μ : Measure (Fin d → ℂ)) ≤ B,
      ‖(∫ z, llfpQ2009Eval P z ∂(μ : Measure (Fin d → ℂ))) - ∫ z, llfpQ2009Cut P t z ∂(μ : Measure (Fin d → ℂ))‖
        ≤ ε / 4 := by
    intro μ hμ hBμ
    refine (llfpQ2009_integral_diff_le P ht1 hμ B hBμ).trans ?_
    have hKB : K / t * B ≤ K / t * max B 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hK0 htpos.le)
    have hKeq : K / t * max B 0 = K * max B 0 / t := by ring
    have hKeq' : llfpQ2009Coeff P * 2 ^ P.totalDegree / t * B = K / t * B := rfl
    rw [hKeq']
    linarith [hKB, hKeq, hsmall]
  -- weak convergence of the bounded continuous cutoff
  have hbd : ∀ z, ‖llfpQ2009Cut P t z‖ ≤ llfpQ2009Coeff P * (1 + 2 * t) ^ P.totalDegree :=
    fun z => llfpQ2009_cut_norm_le P htpos z
  have hcut_conv : Tendsto (fun l => ∫ z, llfpQ2009Cut P t z ∂(η l : Measure (Fin d → ℂ))) atTop
      (𝓝 (∫ z, llfpQ2009Cut P t z ∂(ν : Measure (Fin d → ℂ)))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hη
      (BoundedContinuousFunction.ofNormedAddCommGroup (llfpQ2009Cut P t)
        (llfpQ2009_continuous_cut P t) _ hbd)
  filter_upwards [Metric.tendsto_nhds.1 hcut_conv (ε / 2) (by positivity)] with l hl
  rw [dist_eq_norm] at hl ⊢
  have hη' := htail (η l) (hint l) (hB l)
  have hν' := htail ν hintν hBν
  set A := (∫ z, llfpQ2009Eval P z ∂(η l : Measure (Fin d → ℂ))) -
    ∫ z, llfpQ2009Cut P t z ∂(η l : Measure (Fin d → ℂ)) with hAdef
  set Bc := (∫ z, llfpQ2009Cut P t z ∂(η l : Measure (Fin d → ℂ))) -
    ∫ z, llfpQ2009Cut P t z ∂(ν : Measure (Fin d → ℂ)) with hBdef
  set Cc := (∫ z, llfpQ2009Eval P z ∂(ν : Measure (Fin d → ℂ))) -
    ∫ z, llfpQ2009Cut P t z ∂(ν : Measure (Fin d → ℂ)) with hCdef
  have key : (∫ z, llfpQ2009Eval P z ∂(η l : Measure (Fin d → ℂ))) -
      ∫ z, llfpQ2009Eval P z ∂(ν : Measure (Fin d → ℂ)) = A + Bc - Cc := by
    rw [hAdef, hBdef, hCdef]
    ring
  rw [key]
  have h4 := norm_sub_le (A + Bc) Cc
  have h3 := norm_add_le A Bc
  linarith

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Every radial power is integrable for the Husimi law of a normalized fixed-`N` state. -/
theorem llfpQ2009_husimi_radial_integrable {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N) (r : ℕ) :
    Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r)
      (intrinsicPositiveHusimiMeasure μ e ε (intrinsicFixedNReducedOperator μ e he N ψ)) := by
  rw [intrinsicFixedNReducedOperator_eq_occupationOperator, occupationOperator_husimi_eq μ ε hε e he]
  exact fixedNStateHusimiMeasure_radial_integrable μ e he ε hε N r ψ

/-- **LLFP-Q2-009 (main).** Along the accepted LLFP-Q2-008 subsequence `φ`, with the `d`-mode
Husimi laws `η l` of `ψ_{φ l}` converging weakly to `ν`:
1. the polynomial `b = llfpQ2009Eval P` is uniformly integrable for the laws, and so are its real
   and imaginary parts;
2. `∫ b dη_l → ∫ b dν`;
3. every limit radial moment satisfies `∫ ‖z‖^(2r) dν ≤ M^r` (with `‖z‖² = ∑ j, ‖z j‖²`),
   and `‖z‖^(2r)` is `ν`-integrable. -/
theorem llfpQ2009_polynomial_husimi_limit {d : ℕ} (hd : 1 ≤ d)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (𝓝 0))
    (N : ℕ → ℕ) (M : ℝ) (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (ψ : ∀ l, SymmetricSector μ (N l)) (hψ : ∀ l, ‖ψ l‖ = 1)
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (η : ℕ → ProbabilityMeasure (Fin d → ℂ))
    (hη_def : ∀ l, η l = llfpQ2008HusimiProb μ e he (ε (φ l)) (hε (φ l)) (N (φ l))
      (ψ (φ l)) (hψ (φ l)))
    (ν : ProbabilityMeasure (Fin d → ℂ)) (hν : Tendsto η atTop (𝓝 ν))
    (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) :
    LLFPQ2009UniformIntegrable (fun l => (η l : Measure (Fin d → ℂ))) (llfpQ2009Eval P) ∧
    LLFPQ2009UniformIntegrable (fun l => (η l : Measure (Fin d → ℂ)))
      (fun z => (llfpQ2009Eval P z).re) ∧
    LLFPQ2009UniformIntegrable (fun l => (η l : Measure (Fin d → ℂ)))
      (fun z => (llfpQ2009Eval P z).im) ∧
    Tendsto (fun l => ∫ z, llfpQ2009Eval P z ∂(η l : Measure (Fin d → ℂ))) atTop
      (𝓝 (∫ z, llfpQ2009Eval P z ∂(ν : Measure (Fin d → ℂ)))) ∧
    ∀ r : ℕ, Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r) (ν : Measure (Fin d → ℂ)) ∧
      ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(ν : Measure (Fin d → ℂ)) ≤ M ^ r := by
  -- the subsequence inherits the hypotheses of LLFP-Q2-008
  have hεφ : Tendsto (fun l => ε (φ l)) atTop (𝓝 0) := hε0.comp hφ.tendsto_atTop
  have hMφ : Tendsto (fun l => ε (φ l) * (N (φ l) : ℝ)) atTop (𝓝 M) :=
    hM.comp hφ.tendsto_atTop
  -- the radial sequence `ε_l (N_l + d + r) → M` along `φ`
  have hA : ∀ r : ℕ, Tendsto (fun l => ε (φ l) * ((N (φ l) + d + r : ℕ) : ℝ)) atTop (𝓝 M) := by
    intro r
    have h0 : Tendsto (fun l => ε (φ l) * ((d + r : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa using hεφ.mul_const ((d + r : ℕ) : ℝ)
    have heq : (fun l => ε (φ l) * ((N (φ l) + d + r : ℕ) : ℝ)) =
        fun l => ε (φ l) * (N (φ l) : ℝ) + ε (φ l) * ((d + r : ℕ) : ℝ) := by
      funext l
      push_cast
      ring
    rw [heq]
    simpa using hMφ.add h0
  -- the LLFP-Q2-007 radial bound along the sequence
  have hrad : ∀ r : ℕ, ∀ l, ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(η l : Measure (Fin d → ℂ)) ≤
      (ε (φ l) * ((N (φ l) + d + r : ℕ) : ℝ)) ^ r := by
    intro r l
    rw [hη_def l]
    have h := llfpQ2007_husimi_radial_bound μ (ε (φ l)) (hε (φ l)) e he (N (φ l)) (ψ (φ l))
      (hψ (φ l)) hd r
    refine h.trans (pow_le_pow_left₀ (mul_nonneg (hε (φ l)).le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega)) (hε (φ l)).le) r)
  have hint : ∀ r l, Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r)
      (η l : Measure (Fin d → ℂ)) := by
    intro r l
    rw [hη_def l]
    exact llfpQ2009_husimi_radial_integrable μ e he _ (hε (φ l)) _ _ r
  -- limit radial moments (LLFP-Q2-009 radial bound by lower semicontinuity)
  have hlimit : ∀ r : ℕ, Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r)
      (ν : Measure (Fin d → ℂ)) ∧ ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(ν : Measure (Fin d → ℂ)) ≤ M ^ r :=
    fun r => llfpQ2009_limit_radial_moment η ν hν r (hint r)
      (fun l => (ε (φ l) * ((N (φ l) + d + r : ℕ) : ℝ)) ^ r) (M ^ r) (hrad r) ((hA r).pow r)
  -- one uniform bound on the radial power `D + 1` of the total degree `D`
  set D := MvPolynomial.totalDegree P with hD
  obtain ⟨B0, hB0⟩ := ((hA (D + 1)).pow (D + 1)).bddAbove_range
  have hBu : ∀ l, ∫ z, (∑ j, ‖z j‖ ^ 2) ^ (D + 1) ∂(η l : Measure (Fin d → ℂ)) ≤ B0 :=
    fun l => (hrad (D + 1) l).trans (hB0 (Set.mem_range_self l))
  have hMB : M ^ (D + 1) ≤ B0 :=
    le_of_tendsto ((hA (D + 1)).pow (D + 1)) (Filter.Eventually.of_forall fun l =>
      hB0 (Set.mem_range_self l))
  have hBν : ∫ z, (∑ j, ‖z j‖ ^ 2) ^ (D + 1) ∂(ν : Measure (Fin d → ℂ)) ≤ B0 :=
    (hlimit (D + 1)).2.trans hMB
  have hUI := llfpQ2009_uniformIntegrable_eval (fun l => (η l : Measure (Fin d → ℂ))) P B0
    (fun l => hint (D + 1) l) hBu
  refine ⟨hUI, ?_, ?_, ?_, hlimit⟩
  · refine llfpQ2009_uniformIntegrable_of_norm_le _ hUI (fun z => ?_) (fun l => ?_)
    · rw [Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    · exact (llfpQ2009_integrable_eval P (hint (D + 1) l)).re
  · refine llfpQ2009_uniformIntegrable_of_norm_le _ hUI (fun z => ?_) (fun l => ?_)
    · rw [Real.norm_eq_abs]
      exact Complex.abs_im_le_norm _
    · exact (llfpQ2009_integrable_eval P (hint (D + 1) l)).im
  · exact llfpQ2009_tendsto_integral_eval η ν hν P B0 (fun l => hint (D + 1) l) hBu
      (hlimit (D + 1)).1 hBν

end LiebLiniger.FixedPeriod.Quantum
end
