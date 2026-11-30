import NlsGge.Probability.GaussianSupportHelpers
import NlsGge.Measure.WeightedGaussianFiniteHeadBoxPositivityAfterRestrictionV5
import NlsGge.Measure.WeightedProjectionFiniteHeadBoxNormBoundV2
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace NlsGge.Probability

/-- Disjoint coordinate restrictions of an arbitrary proper-complex product are independent. -/
theorem countableGaussian_indep_restrictions (q : ℤ → ℝ) (A : Set ℤ) :
    IndepFun (fun z : ℤ → ℂ => fun i : A => z i.1)
      (fun z : ℤ → ℂ => fun i : (Aᶜ : Set ℤ) => z i.1)
      (NlsGge.Measure.countableComplexGaussian q) := by
  have hi : iIndepFun (fun n (z : ℤ → ℂ) => z n)
      (NlsGge.Measure.countableComplexGaussian q) :=
    iIndepFun_infinitePi (X := fun _ z => z) (fun _ => measurable_id)
  have h := indep_iSup_of_disjoint (fun n => (measurable_pi_apply n).comap_le)
    hi (disjoint_compl_right (a := A))
  change Indep _ _ _
  simpa only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def, iSup_subtype] using h

/-- A finite coordinate box is positive for every positive precision sequence. -/
theorem countableGaussian_head_box_pos (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
    (A : Finset ℤ) (x : ℤ → ℂ) (r : ℝ) (hr : 0 < r) :
    0 < NlsGge.Measure.countableComplexGaussian q
      {z | ∀ i : A, ‖z i.1 - x i.1‖ < r} := by
  classical
  let B : Set ((i : A) → ℂ) := Set.pi Set.univ (fun i => Metric.ball (x i.1) r)
  have hB : MeasurableSet B := MeasurableSet.pi Set.countable_univ
    (fun _ _ => Metric.isOpen_ball.measurableSet)
  have he : {z : ℤ → ℂ | ∀ i : A, ‖z i.1 - x i.1‖ < r} = A.restrict ⁻¹' B := by
    ext z
    simp [B, Set.mem_pi, dist_eq_norm]
  rw [he, ← Measure.map_apply (by fun_prop) hB,
    NlsGge.Measure.countableComplexGaussian_map_finiteRestriction, Measure.pi_pi]
  exact NlsGge.Measure.ENNRealFiniteProductStrictPosPrerequisiteV2.finset_prod_pos _ _
    (fun i _ => NlsGge.Measure.WeightedGaussianFiniteHeadBoxPositivityAfterRestrictionV5.complexGaussian_ball_pos
      (q i.1) (hq i.1) (x i.1) r hr)

/-- Omitted-coordinate energy; infinity is retained before integrability is proved. -/
def gaussianTailWeight (w : ℤ → ℝ) (A : Finset ℤ) (n : ℤ) : ℝ :=
  if n ∈ A then 0 else w n

theorem gaussianTailWeight_nonneg (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) (A : Finset ℤ) :
    ∀ n, 0 ≤ gaussianTailWeight w A n := by
  intro n
  dsimp [gaussianTailWeight]
  split_ifs
  · exact le_rfl
  · exact hw n

/-- Summability of the expected energy makes the omitted expected energies tend to zero. -/
theorem gaussianTail_expectation_tendsto (q w : ℤ → ℝ) (hq : ∀ n, 0 < q n)
    (hw : ∀ n, 0 ≤ w n) (hsum : Summable (fun n => w n / q n)) :
    Tendsto (fun N => ∫⁻ z, NlsGge.Measure.sequenceEnergy
      (gaussianTailWeight w (NlsGge.Pilot.symmetricModes N)) z
      ∂NlsGge.Measure.countableComplexGaussian q) atTop (𝓝 0) := by
  have ht := (ENNReal.tendsto_tsum_compl_atTop_zero hsum.tsum_ofReal_ne_top).comp
    NlsGge.Pilot.symmetricModes_tendsto
  convert ht using 1
  funext N
  rw [NlsGge.Measure.lintegral_sequenceEnergy q _ hq (gaussianTailWeight_nonneg w hw _)]
  have hsupport : Function.support (fun n : ℤ => ENNReal.ofReal
      (gaussianTailWeight w (NlsGge.Pilot.symmetricModes N) n / q n)) ⊆
      {n : ℤ | n ∉ NlsGge.Pilot.symmetricModes N} := by
    intro n hn hmem
    exact hn (by simp [gaussianTailWeight, hmem])
  rw [← tsum_subtype_eq_of_support_subset hsupport]
  apply tsum_congr
  intro n
  have hn : (n : ℤ) ∉ NlsGge.Pilot.symmetricModes N := n.property
  simp [gaussianTailWeight, hn]

end NlsGge.Probability

namespace NlsGge.Probability

/-- Residual energy in a genuine weighted Hilbert space, without a real conversion of a
potentially divergent raw series. -/
theorem gaussianTail_energy_residual (w : ℤ → ℝ) [hw : Fact (∀ n, 0 < w n)]
    (A : Finset ℤ) (x : NlsGge.Pilot.WeightedHilbert w) :
    NlsGge.Measure.sequenceEnergy (gaussianTailWeight w A) x =
      ENNReal.ofReal (‖x - NlsGge.Pilot.weightedProjection w A x‖ ^ 2) := by
  rw [NlsGge.Pilot.weightedHilbert_norm_sq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hw.out n).le (sq_nonneg _))
      (NlsGge.Pilot.weightedHilbert_hasSum w _).summable]
  apply tsum_congr
  intro n
  change ENNReal.ofReal _ = ENNReal.ofReal (w n * ‖x n - _‖ ^ 2)
  rw [NlsGge.Pilot.weightedProjection_apply]
  by_cases hn : n ∈ A <;> simp [gaussianTailWeight, hn]

/-- The finite head is independent of the nonnegative omitted energy. -/
theorem countableGaussian_head_tail_indep (q w : ℤ → ℝ) (A : Finset ℤ) :
    IndepFun (fun z : ℤ → ℂ => fun i : A => z i.1)
      (NlsGge.Measure.sequenceEnergy (gaussianTailWeight w A))
      (NlsGge.Measure.countableComplexGaussian q) := by
  classical
  let E (t : ↥((A : Set ℤ)ᶜ) → ℂ) : ℤ → ℂ :=
    fun n => if hn : n ∈ A then 0 else t ⟨n, hn⟩
  have hE : Measurable E := by
    apply measurable_pi_iff.mpr
    intro n
    by_cases hn : n ∈ A <;> simp [E, hn]
    exact measurable_pi_apply _
  have h := (countableGaussian_indep_restrictions q (A : Set ℤ)).comp measurable_id
    ((NlsGge.Measure.measurable_sequenceEnergy (gaussianTailWeight w A)).comp hE)
  have heq : ((NlsGge.Measure.sequenceEnergy (gaussianTailWeight w A) ∘ E) ∘
      (fun z : ℤ → ℂ => fun i : ↥((A : Set ℤ)ᶜ) => z i.1)) =
      NlsGge.Measure.sequenceEnergy (gaussianTailWeight w A) := by
    funext z
    apply tsum_congr
    intro n
    by_cases hn : n ∈ A <;> simp [E, gaussianTailWeight, hn]
  rw [heq] at h
  exact h

/-- A probability has a positive small-energy event whenever the nonnegative expectation
is strictly smaller than the threshold. -/
theorem gaussian_small_energy_pos (q w : ℤ → ℝ) (ε : ℝ≥0∞)
    (hsmall : (∫⁻ z, NlsGge.Measure.sequenceEnergy w z
      ∂NlsGge.Measure.countableComplexGaussian q) < ε) :
    0 < NlsGge.Measure.countableComplexGaussian q {z | NlsGge.Measure.sequenceEnergy w z < ε} := by
  let μ := NlsGge.Measure.countableComplexGaussian q
  let E := {z : ℤ → ℂ | NlsGge.Measure.sequenceEnergy w z < ε}
  have hmeas : MeasurableSet E := measurableSet_lt
    (NlsGge.Measure.measurable_sequenceEnergy w) measurable_const
  by_contra hn
  have hzero : μ E = 0 := le_antisymm (not_lt.mp hn) bot_le
  have hcompl : μ Eᶜ = 1 := by
    simpa [hzero] using measure_add_measure_compl (μ := μ) hmeas
  have hm := mul_meas_ge_le_lintegral (μ := μ)
    (NlsGge.Measure.measurable_sequenceEnergy w) ε
  have he : Eᶜ = {z | ε ≤ NlsGge.Measure.sequenceEnergy w z} := by
    ext z; simp [E]
  rw [← he, hcompl, mul_one] at hm
  exact (not_lt_of_ge hm) hsmall

end NlsGge.Probability

namespace NlsGge.Probability

/-- Full support follows from a positive finite head, independent of a tail whose
expected squared norm tends to zero. The period and every s>1/2 are unrestricted. -/
theorem physicalFourierGaussian_ball_pos
    (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)]
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : (1 : ℝ) / 2 < s)
    (Γ : Measure (CMPhysicalAmbient S L s))
    (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)))
    (x : CMPhysicalAmbient S L s) (ε : ℝ) (hε : 0 < ε) :
    0 < Γ (Metric.ball x ε) := by
  classical
  let w := cmPhysicalAmbientWeight S L s
  let q := fun n => S (cmPhysicalFrequency L n)
  let μ := NlsGge.Measure.countableComplexGaussian q
  have hw : ∀ n, 0 ≤ w n := fun n => (cmPhysicalAmbientWeight_pos S L s).out n |>.le
  have hq : ∀ n, 0 < q n := fun n => hS.out _
  have hsum : Summable (fun n => w n / q n) := by
    apply (summable_cmPhysicalDecay L hL s hs).congr
    intro n
    exact (mul_div_cancel_left₀ _ (hq n).ne').symm
  obtain ⟨V, hV, hmapV, hsample⟩ := physicalFourierGaussian_sameCoordinates S L s Γ hΓ
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hx := (weightedRealProjection_strong x).eventually (Metric.ball_mem_nhds x hδ)
  have ht := (gaussianTail_expectation_tendsto q w hq hw hsum).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hδ)))
  obtain ⟨N, hxN, htN⟩ := (hx.and ht).exists
  let A := NlsGge.Pilot.symmetricModes N
  let P := NlsGge.Pilot.weightedRealProjectionContinuous w A
  have hxTail : ‖x - P x‖ < δ := by
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hxN
  let W := ∑ n ∈ A, w n
  have hW : 0 ≤ W := Finset.sum_nonneg (fun n _ => hw n)
  let r := δ / (1 + W)
  have hr : 0 < r := div_pos hδ (by positivity)
  have hrad : r ^ 2 * W < δ ^ 2 := by
    dsimp [r]
    rw [div_pow, div_mul_eq_mul_div]
    apply (div_lt_iff₀ (sq_pos_of_pos (by positivity : 0 < 1 + W))).2
    nlinarith [sq_nonneg W, mul_pos (sq_pos_of_pos hδ) (by nlinarith [sq_nonneg W] : 0 < (1 + W)^2 - W)]
  let H : Set ((i : A) → ℂ) := Set.pi Set.univ
    (fun i => Metric.ball (cmPhysicalCoefficients S L s x i.1) r)
  let T : Set ℝ≥0∞ := Set.Iio (ENNReal.ofReal (δ^2))
  let f := NlsGge.Measure.sequenceEnergy (gaussianTailWeight w A)
  have hH : MeasurableSet H := MeasurableSet.pi Set.countable_univ
    (fun _ _ => Metric.isOpen_ball.measurableSet)
  have hhead : 0 < μ ((fun z : ℤ → ℂ => fun i : A => z i.1) ⁻¹' H) := by
    have he : ((fun z : ℤ → ℂ => fun i : A => z i.1) ⁻¹' H) =
        {z : ℤ → ℂ | ∀ i : A, ‖z i.1 - cmPhysicalCoefficients S L s x i.1‖ < r} := by
      ext z
      simp [H, Set.mem_pi, Metric.mem_ball, dist_eq_norm]
    rw [he]
    exact countableGaussian_head_box_pos q hq A (cmPhysicalCoefficients S L s x) r hr
  have htail : 0 < μ (f ⁻¹' T) := gaussian_small_energy_pos q _ _ htN
  have hfactor := (countableGaussian_head_tail_indep q w A).measure_inter_preimage_eq_mul
    H T hH isOpen_Iio.measurableSet
  have hpos : 0 < μ (((fun z : ℤ → ℂ => fun i : A => z i.1) ⁻¹' H) ∩ (f ⁻¹' T)) := by
    rw [hfactor]
    exact ENNReal.mul_pos hhead.ne' htail.ne'
  have hsub : (((fun z : ℤ → ℂ => fun i : A => z i.1) ⁻¹' H) ∩ (f ⁻¹' T))
      ≤ᵐ[μ] V ⁻¹' Metric.ball x ε := by
    filter_upwards [hsample] with z hz hevent
    let y := V z
    have hy : cmPhysicalCoefficients S L s y = z := hz.1
    have henergy : f z = ENNReal.ofReal (‖y - P y‖ ^ 2) := by
      rw [← hy]
      exact gaussianTail_energy_residual w A y
    have hyTail : ‖y - P y‖ < δ := by
      have he : ENNReal.ofReal (‖y - P y‖^2) < ENNReal.ofReal (δ^2) := by
        rw [← henergy]; exact hevent.2
      have he' := (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hδ)).mp he
      nlinarith [norm_nonneg (y - P y)]
    have hbox : ∀ n ∈ A, ‖cmPhysicalCoefficients S L s y n - cmPhysicalCoefficients S L s x n‖ < r := by
      intro n hn
      have h := hevent.1 (⟨n, hn⟩ : A) (Set.mem_univ _)
      simpa [Metric.mem_ball, dist_eq_norm, hy] using h
    have hheadSq := NlsGge.Pilot.WeightedProjectionFiniteHeadBoxNormBoundV2.weightedProjection_diff_norm_sq_le
      w A y x r hr hbox
    have hyHead : ‖P y - P x‖ < δ := by
      have he : ‖P y - P x‖ ^ 2 < δ ^ 2 := hheadSq.trans_lt hrad
      nlinarith [norm_nonneg (P y - P x)]
    have hnorm : ‖y - x‖ ≤ ‖y - P y‖ + ‖P y - P x‖ + ‖P x - x‖ := by
      calc
        _ = ‖(y - P y) + (P y - P x) + (P x - x)‖ := by congr 1; abel
        _ ≤ ‖(y - P y) + (P y - P x)‖ + ‖P x - x‖ := norm_add_le _ _
        _ ≤ _ := by
          gcongr
          exact norm_add_le _ _
    change dist y x < ε
    rw [dist_eq_norm]
    rw [norm_sub_rev] at hxTail
    dsimp [δ] at *
    linarith
  rw [← hmapV, Measure.map_apply hV Metric.isOpen_ball.measurableSet]
  exact hpos.trans_le (measure_mono_ae hsub)

end NlsGge.Probability
