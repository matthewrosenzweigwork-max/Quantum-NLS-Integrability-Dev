import NlsGge.InfiniteVolume.Moments.ReferenceReservesPassage
import NlsGge.InfiniteVolume.Moments.ReferenceReservesTilts

/-!
# Compact physical tilts controlled by a single reference reserve

The deterministic absorption and probability steps of proof:MO-04, combined
on the actual smooth-field carrier. These are implications for arbitrary
probability measures, with no canonical-law or convergence assertion.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed.Periodic
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Convert a finite nonnegative moment bound only after proving integrability. -/
theorem integrable_of_lintegral_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (B : ℝ≥0∞) (hB : B < ⊤) (hbound : (∫⁻ x, ENNReal.ofReal (w x) ∂μ) ≤ B) :
    Integrable w μ ∧ (∫ x, w x ∂μ) ≤ B.toReal := by
  have hi : Integrable w μ := ⟨hw.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all μ hw0)).mpr (hbound.trans_lt hB)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ hw0) hw.aestronglyMeasurable]
  exact ENNReal.toReal_mono hB.ne hbound

/-- A uniform square bound controls the nonnegative first moment as well. -/
theorem first_moment_le_one_add_square {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (w : X → ℝ) (hw : Measurable w)
    (hsq : Integrable (fun x => w x ^ 2) μ) (C : ℝ)
    (hC : (∫ x, w x ^ 2 ∂μ) ≤ C) :
    Integrable w μ ∧ (∫ x, w x ∂μ) ≤ 1 + C := by
  have hi := integrable_of_integrable_square μ w hw hsq
  refine ⟨hi, ?_⟩
  calc (∫ x, w x ∂μ) ≤ ∫ x, 1 + w x ^ 2 ∂μ :=
      integral_mono hi ((integrable_const 1).add hsq)
        (fun x => by nlinarith only [sq_nonneg (w x - 1)])
    _ = 1 + ∫ x, w x ^ 2 ∂μ := by
      rw [integral_add (integrable_const 1) hsq]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ 1 + C := add_le_add (le_refl 1) hC

/-- For a fixed compact parameter set, absorption gives ONE constant before
L and the probability measure. A single genuine reserve proves the positive
normalizer, probability tilt and uniformly bounded tilted square moments.
There is no assumed approximate denominator bound. -/
theorem compact_tilted_square_bound (m r : ℕ) (J : Fin r → ℕ)
    (K : Set ((Fin (m + 1) → ℝ) × (Fin r → ℝ))) (hK : IsCompact K)
    (k : ℕ) (hmk : m < k) (hJ : ∀ i, J i < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (_hL : 0 < L)
      (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ],
      Integrable (fun u : SmoothPeriodic L => Real.exp
        (ε * periodCharge k L u.val.toFun)) μ →
      let R : ℝ := Real.exp (C * L) *
        ∫ u : SmoothPeriodic L, Real.exp (ε * periodCharge k L u.val.toFun) ∂μ
      ∀ a ∈ K, (∀ i, 0 ≤ a.2 i) →
        let F := fun u : SmoothPeriodic L =>
          -(∑ i : Fin (m + 1), a.1 i * periodCharge i.val L u.val.toFun)
        let A := fun u : SmoothPeriodic L =>
          ∑ i : Fin r, a.2 i * periodCharge (J i) L u.val.toFun
        Integrable F μ ∧ Integrable (fun u => Real.exp (F u)) μ ∧
        0 < R ∧ 0 < ∫ u, Real.exp (F u) ∂μ ∧
        R⁻¹ ≤ ∫ u, Real.exp (F u) ∂μ ∧
        IsProbabilityMeasure (μ.tilted F) ∧
        Integrable (fun u => Real.exp (A u) ^ 2) (μ.tilted F) ∧
        (∫ u, Real.exp (A u) ^ 2 ∂μ.tilted F) ≤ R ^ 2 ∧
        Integrable (fun u => Real.exp (A u)) (μ.tilted F) ∧
        (∫ u, Real.exp (A u) ∂μ.tilted F) ≤ 1 + R ^ 2 ∧
        (∫⁻ u, ENNReal.ofReal (Real.exp (A u)) ∂μ.tilted F) ≤
          ENNReal.ofReal (1 + R ^ 2) := by
  obtain ⟨C, hC, habs⟩ := compact_tilt_charge_absorption m r J K hK 2
    (by norm_num) k hmk hJ ε hε
  refine ⟨C, hC, fun L hL μ _ hres => ?_⟩
  intro R a ha ht F A
  have hF : Measurable F := (Finset.measurable_sum Finset.univ (fun i _ =>
    ((FiniteGap.measurable_periodCharge_smoothLocal L i.val).comp
      measurable_subtype_coe).const_mul (a.1 i))).neg
  have hA : Measurable A := Finset.measurable_sum Finset.univ (fun i _ =>
    ((FiniteGap.measurable_periodCharge_smoothLocal L (J i)).comp
      measurable_subtype_coe).const_mul (a.2 i))
  have hA0 : ∀ u, 0 ≤ A u := fun u => Finset.sum_nonneg fun i _ =>
    mul_nonneg (ht i) (periodCharge_nonneg (J i) L hL.le _)
  have hG : Integrable (fun u : SmoothPeriodic L =>
      Real.exp (ε * periodCharge k L u.val.toFun + C * L)) μ := by
    simp_rw [Real.exp_add]
    exact hres.mul_const _
  have hR : (∫ u : SmoothPeriodic L,
      Real.exp (ε * periodCharge k L u.val.toFun + C * L) ∂μ) = R := by
    simp_rw [Real.exp_add]
    rw [integral_mul_const, mul_comm]
  have hdom : ∀ u : SmoothPeriodic L, |F u| + 2 * A u ≤
      ε * periodCharge k L u.val.toFun + C * L := by
    intro u
    simpa only [F, A, abs_neg] using habs a ha L hL u
  have h := tilted_square_moment_of_reserve μ F A _ hF hA hA0 hG hdom
  dsimp only at h
  rw [hR] at h
  let := h.2.2.2.2.2.1
  obtain ⟨hi, hfirst⟩ := first_moment_le_one_add_square (μ.tilted F)
    (fun u => Real.exp (A u)) (Real.measurable_exp.comp hA)
    h.2.2.2.2.2.2.1 (R ^ 2) h.2.2.2.2.2.2.2
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, hi, hfirst, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun u => Real.exp_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hfirst

/-- Bounded-test convergence and one exponential majorant give convergence of
expectations under the actual probability tilts. Both numerator and denominator
are proved integrable and convergent before the quotient limit is used. -/
theorem tendsto_exp_moment_tilted_of_bounded_tests {X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace Y]
    (μn : ℕ → Measure X) (μ : Measure X)
    [∀ n, IsProbabilityMeasure (μn n)] [IsProbabilityMeasure μ]
    (e : X → Y)
    (hweak : ∀ H : BoundedContinuousFunction Y ℝ,
      Tendsto (fun n => ∫ x, H (e x) ∂μn n) atTop (𝓝 (∫ x, H (e x) ∂μ)))
    (F A : Y → ℝ) (hF : Continuous F) (hA : Continuous A)
    (hFm : Measurable (fun x => F (e x))) (hAm : Measurable (fun x => A (e x)))
    (hA0 : ∀ x, 0 ≤ A (e x)) (G : X → ℝ)
    (hGn : ∀ n, Integrable (fun x => Real.exp (G x)) (μn n))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, Real.exp (G x) ∂μn n) ≤ C)
    (hdom : ∀ x, 2 * |F (e x)| + 2 * A (e x) ≤ G x) :
    Integrable (fun x => Real.exp (F (e x))) μ ∧
    (∀ n, Integrable (fun x => Real.exp (F (e x))) (μn n)) ∧
    Integrable (fun x => Real.exp (A (e x))) (μ.tilted (fun x => F (e x))) ∧
    (∀ n, Integrable (fun x => Real.exp (A (e x)))
      ((μn n).tilted (fun x => F (e x)))) ∧
    Tendsto (fun n => ∫ x, Real.exp (A (e x))
      ∂(μn n).tilted (fun x => F (e x))) atTop
      (𝓝 (∫ x, Real.exp (A (e x)) ∂μ.tilted (fun x => F (e x)))) := by
  have hi (f : Y → ℝ) (hfc : Continuous f)
      (hfm : Measurable (fun x => f (e x)))
      (hfd : ∀ x, 2 * f (e x) ≤ G x) :
      Integrable (fun x => Real.exp (f (e x))) μ ∧
      (∀ n, Integrable (fun x => Real.exp (f (e x))) (μn n)) ∧
      Tendsto (fun n => ∫ x, Real.exp (f (e x)) ∂μn n) atTop
        (𝓝 (∫ x, Real.exp (f (e x)) ∂μ)) := by
    have hsqi : ∀ n, Integrable (fun x => Real.exp (f (e x)) ^ 2) (μn n) := by
      intro n
      refine (hGn n).mono' ((Real.measurable_exp.comp hfm).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (hfd x)
    have hsqb : ∀ n, (∫ x, Real.exp (f (e x)) ^ 2 ∂μn n) ≤ C := by
      intro n
      refine (integral_mono (hsqi n) (hGn n) (fun x => ?_)).trans (hbound n)
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (hfd x)
    have h := tendsto_moments_of_bounded_tests μn μ e hweak (fun y => Real.exp (f y))
      (Real.continuous_exp.comp hfc) (fun _ => Real.exp_nonneg _) (Real.measurable_exp.comp hfm)
      hsqi C hC hsqb
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hden := hi F hF hFm (fun x => by
    have := hdom x
    have := hA0 x
    have := le_abs_self (F (e x))
    linarith only [‹2 * |F (e x)| + 2 * A (e x) ≤ G x›,
      ‹0 ≤ A (e x)›, ‹F (e x) ≤ |F (e x)|›])
  have hnum := hi (F + A) (hF.add hA) (hFm.add hAm) (fun x => by
    change 2 * (F (e x) + A (e x)) ≤ G x
    have := hdom x
    have := le_abs_self (F (e x))
    linarith only [‹2 * |F (e x)| + 2 * A (e x) ≤ G x›,
      ‹F (e x) ≤ |F (e x)|›])
  have htilt (ρ : Measure X) (hdi : Integrable (fun x => Real.exp (F (e x))) ρ)
      (hni : Integrable (fun x => Real.exp ((F + A) (e x))) ρ) :
      Integrable (fun x => Real.exp (A (e x))) (ρ.tilted (fun x => F (e x))) := by
    apply (integrable_tilted_iff hdi _).mpr
    simpa only [smul_eq_mul, ← Real.exp_add, Pi.add_apply] using hni
  refine ⟨hden.1, hden.2.1, htilt μ hden.1 hnum.1,
    fun n => htilt (μn n) (hden.2.1 n) (hnum.2.1 n), ?_⟩
  simp_rw [integral_exp_tilted]
  exact hnum.2.2.div hden.2.2 (integral_exp_pos hden.1).ne'

/-- The physical finite-charge specialization of the quotient-limit lemma.
The measures are arbitrary probability measures. The reserve is a genuine
integrable exponential with a uniform bound, rather than an assumed limit
moment. A singleton compact absorption handles arbitrary real coefficients. -/
theorem tendsto_physical_tilt_charge_moments_of_reserve
    (L : ℝ) (hL : 0 < L) (m r : ℕ) (J : Fin r → ℕ)
    (a : Fin (m + 1) → ℝ) (t : Fin r → ℝ) (ht : ∀ i, 0 ≤ t i)
    (k : ℕ) (hmk : m < k) (hJ : ∀ i, J i < k) (ε : ℝ) (hε : 0 < ε)
    (μn : ℕ → Measure (SmoothPeriodic L)) (μ : Measure (SmoothPeriodic L))
    [∀ n, IsProbabilityMeasure (μn n)] [IsProbabilityMeasure μ]
    (hweak : ∀ H : BoundedContinuousFunction (PeriodicSobolev L k) ℝ,
      Tendsto (fun n => ∫ u, H (physicalSobolevEmbedding L hL k u) ∂μn n) atTop
        (𝓝 (∫ u, H (physicalSobolevEmbedding L hL k u) ∂μ)))
    (hres : ∀ n, Integrable (fun u : SmoothPeriodic L =>
      Real.exp (ε * periodCharge k L u.val.toFun)) (μn n))
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, (∫ u : SmoothPeriodic L,
      Real.exp (ε * periodCharge k L u.val.toFun) ∂μn n) ≤ B) :
    let F := fun u : SmoothPeriodic L =>
      -(∑ i : Fin (m + 1), a i * periodCharge i.val L u.val.toFun)
    let A := fun u : SmoothPeriodic L =>
      ∑ i : Fin r, t i * periodCharge (J i) L u.val.toFun
    Integrable (fun u => Real.exp (F u)) μ ∧
    (∀ n, Integrable (fun u => Real.exp (F u)) (μn n)) ∧
    Integrable (fun u => Real.exp (A u)) (μ.tilted F) ∧
    (∀ n, Integrable (fun u => Real.exp (A u)) ((μn n).tilted F)) ∧
    Tendsto (fun n => ∫ u, Real.exp (A u) ∂(μn n).tilted F) atTop
      (𝓝 (∫ u, Real.exp (A u) ∂μ.tilted F)) := by
  intro F A
  have hk : 1 ≤ k := by omega
  have hi : ∀ i : Fin (m + 1), i.val ≤ k := fun i => by omega
  let f : PeriodicSobolev L k → ℝ := fun x =>
    -(∑ i : Fin (m + 1), a i * physicalChargeSobolev L hL k i.val hk (hi i) x)
  let g : PeriodicSobolev L k → ℝ := fun x =>
    ∑ i : Fin r, t i * physicalChargeSobolev L hL k (J i) hk (hJ i).le x
  have hf : Continuous f := (continuous_finsetSum _ (fun i _ =>
    (continuous_physicalChargeSobolev L hL k i.val hk (hi i)).const_mul (a i))).neg
  have hg : Continuous g := continuous_finsetSum _ (fun i _ =>
    (continuous_physicalChargeSobolev L hL k (J i) hk (hJ i).le).const_mul (t i))
  have hfe : ∀ u, f (physicalSobolevEmbedding L hL k u) = F u := by
    intro u
    simp only [f, F, physicalChargeSobolev_smooth]
  have hge : ∀ u, g (physicalSobolevEmbedding L hL k u) = A u := by
    intro u
    simp only [g, A, physicalChargeSobolev_smooth]
  have hFm : Measurable F := (Finset.measurable_sum Finset.univ (fun i _ =>
    ((FiniteGap.measurable_periodCharge_smoothLocal L i.val).comp
      measurable_subtype_coe).const_mul (a i))).neg
  have hAm : Measurable A := Finset.measurable_sum Finset.univ (fun i _ =>
    ((FiniteGap.measurable_periodCharge_smoothLocal L (J i)).comp
      measurable_subtype_coe).const_mul (t i))
  have hA0 : ∀ u, 0 ≤ A u := fun u => Finset.sum_nonneg fun i _ =>
    mul_nonneg (ht i) (periodCharge_nonneg (J i) L hL.le _)
  let v : (Fin (m + 1) → ℝ) × (Fin r → ℝ) :=
    (fun i => 2 * a i, fun i => 2 * t i)
  obtain ⟨C, -, hc⟩ := compact_tilt_charge_absorption m r J {v}
    (isCompact_singleton) 1 zero_le_one k hmk hJ ε hε
  have hdom : ∀ u : SmoothPeriodic L, 2 * |F u| + 2 * A u ≤
      ε * periodCharge k L u.val.toFun + C * L := by
    intro u
    have h := hc v (Set.mem_singleton v) L hL u
    have hsum (n : ℕ) (c : Fin n → ℝ) (q : Fin n → ℝ) :
        (∑ i, (2 * c i) * q i) = 2 * ∑ i, c i * q i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)
    dsimp only [v] at h
    rw [hsum, hsum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), one_mul] at h
    simpa only [F, A, abs_neg] using h
  have hGn : ∀ n, Integrable (fun u : SmoothPeriodic L =>
      Real.exp (ε * periodCharge k L u.val.toFun + C * L)) (μn n) := by
    intro n
    simp_rw [Real.exp_add]
    exact (hres n).mul_const _
  have hGb : ∀ n, (∫ u : SmoothPeriodic L,
      Real.exp (ε * periodCharge k L u.val.toFun + C * L) ∂μn n) ≤
      Real.exp (C * L) * B := by
    intro n
    simp_rw [Real.exp_add]
    rw [integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left (hbound n) (Real.exp_nonneg _)
  have hfm : Measurable (fun u => f (physicalSobolevEmbedding L hL k u)) := by
    simpa only [hfe] using hFm
  have hgm : Measurable (fun u => g (physicalSobolevEmbedding L hL k u)) := by
    simpa only [hge] using hAm
  have h := tendsto_exp_moment_tilted_of_bounded_tests μn μ
    (physicalSobolevEmbedding L hL k) hweak f g hf hg hfm hgm
    (fun u => by simpa only [hge] using hA0 u) _ hGn
    (Real.exp (C * L) * B) (mul_nonneg (Real.exp_nonneg _) hB) hGb
    (fun u => by simpa only [hfe, hge] using hdom u)
  simpa only [hfe, hge] using h

/-- Compact physical coefficient sets: the source's one higher-charge reserve
controls exp(2|F|) extensively, and hence the exact finite entropy of the actual
tilt. This implication is about any probability measure; it constructs no
canonical law or canonical reference reserve. -/
theorem compact_physical_entropy_of_reserve (m : ℕ)
    (K : Set (Fin (m + 1) → ℝ)) (hK : IsCompact K)
    (k : ℕ) (hmk : m < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (_hL : 0 < L)
      (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ],
      Integrable (fun u : SmoothPeriodic L => Real.exp
        (ε * periodCharge k L u.val.toFun)) μ →
      ∀ E : ℝ, Real.log (∫ u : SmoothPeriodic L,
        Real.exp (ε * periodCharge k L u.val.toFun) ∂μ) ≤ E * L →
      ∀ a ∈ K,
        let F := fun u : SmoothPeriodic L =>
          -(∑ i : Fin (m + 1), a i * periodCharge i.val L u.val.toFun)
        let M := ∫ u, Real.exp (F u) ∂μ
        Integrable (fun u => Real.exp (2 * |F u|)) μ ∧
        Real.log (∫ u, Real.exp (2 * |F u|) ∂μ) ≤ (C + E) * L ∧
        0 < M ∧ Real.exp (-((C + E) * L) / 2) ≤ M ∧
        M ≤ Real.exp (((C + E) * L) / 2) ∧
        IsProbabilityMeasure (μ.tilted F) ∧
        Integrable F (μ.tilted F) ∧ Integrable (llr (μ.tilted F) μ) (μ.tilted F) ∧
        InformationTheory.klDiv (μ.tilted F) μ < ⊤ ∧
        (InformationTheory.klDiv (μ.tilted F) μ).toReal =
          (∫ u, F u ∂μ.tilted F) - Real.log M ∧
        0 ≤ (∫ u, F u ∂μ.tilted F) - Real.log M ∧
        (∫ u, F u ∂μ.tilted F) - Real.log M ≤ 2 * ((C + E) * L) := by
  obtain ⟨C, hC, hc⟩ := compact_charge_absorption (m + 1) (fun i => i.val)
    K hK 2 (by norm_num) k (fun i => by omega) ε hε
  refine ⟨C, hC, fun L hL μ _ hres E hlog a ha => ?_⟩
  intro F M
  have hFm : Measurable F := (Finset.measurable_sum Finset.univ (fun i _ =>
    ((FiniteGap.measurable_periodCharge_smoothLocal L i.val).comp
      measurable_subtype_coe).const_mul (a i))).neg
  have hdom : ∀ u : SmoothPeriodic L, 2 * |F u| ≤
      ε * periodCharge k L u.val.toFun + C * L := by
    intro u
    simpa only [F, abs_neg] using hc a ha L hL u
  have hG : Integrable (fun u : SmoothPeriodic L =>
      Real.exp (ε * periodCharge k L u.val.toFun + C * L)) μ := by
    simp_rw [Real.exp_add]
    exact hres.mul_const _
  have hi : Integrable (fun u => Real.exp (2 * |F u|)) μ := by
    refine hG.mono' (Real.measurable_exp.comp (hFm.abs.const_mul 2)).aestronglyMeasurable ?_
    filter_upwards [] with u
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (hdom u)
  have hle : (∫ u, Real.exp (2 * |F u|) ∂μ) ≤
      (∫ u : SmoothPeriodic L, Real.exp (ε * periodCharge k L u.val.toFun) ∂μ) *
        Real.exp (C * L) := by
    have h := integral_mono hi hG (fun u => Real.exp_le_exp.mpr (hdom u))
    simp_rw [Real.exp_add] at h
    rwa [integral_mul_const] at h
  have hlog' : Real.log (∫ u, Real.exp (2 * |F u|) ∂μ) ≤ (C + E) * L := by
    have h := Real.log_le_log (integral_exp_pos hi) hle
    rw [Real.log_mul (integral_exp_pos hres).ne' (Real.exp_pos _).ne', Real.log_exp] at h
    linarith only [h, hlog]
  have hn := tilt_normalizer_bounds μ F hFm hi ((C + E) * L) hlog'
  have he := tilt_entropy_bound μ F hFm hi ((C + E) * L) hlog'
  exact ⟨hi, hlog', hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2,
    he.1, he.2.2.2.1, he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.1,
    he.2.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2.2.1,
    he.2.2.2.2.2.2.2.2.2.2.2⟩

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
