import NlsGge.Probability.CameronMartin

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section
namespace NlsGge.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (Γ : Measure E) [IsGaussian Γ]

/-- Centered scores have mean zero even when the Gaussian has nonzero mean. -/
theorem gaussianFirstChaos_integral_eq_zero_noncentered (h : CameronMartinSpace Γ) :
    (∫ x, (h : Lp ℝ 2 Γ) x ∂Γ) = 0 := by
  let one : Lp ℝ 2 Γ := (memLp_const (1 : ℝ)).toLp (fun _ : E => (1 : ℝ))
  have hone : (one : E → ℝ) =ᵐ[Γ] fun _ => 1 := MemLp.coeFn_toLp _
  have hcore : ∀ L : E →L[ℝ] ℝ, inner ℝ (gaussianDualToL2 Γ L) one = 0 := by
    intro L
    rw [L2.inner_def]
    have heq : (fun x => inner ℝ ((gaussianDualToL2 Γ L : Lp ℝ 2 Γ) x) (one x)) =ᵐ[Γ]
        fun x => L x - ∫ y, L y ∂Γ := by
      filter_upwards [gaussianDualToL2_ae Γ L, hone] with x hx h1
      simp only [Real.inner_apply, hx, h1, mul_one]
    rw [integral_congr_ae heq, integral_sub (IsGaussian.integrable_dual Γ L)
      (integrable_const _), integral_const]
    simp
  have hspan : ∀ f ∈ Submodule.span ℝ (Set.range (gaussianDualToL2 Γ)),
      inner ℝ f one = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨L, rfl⟩ := hf; exact hcore L
    | zero => exact inner_zero_left _
    | add f g hf hg hfz hgz => rw [inner_add_left, hfz, hgz, add_zero]
    | smul a f hf hfz => rw [inner_smul_left, hfz, mul_zero]
  have hz := ((Submodule.span ℝ (Set.range (gaussianDualToL2 Γ))).orthogonal_closure'
    one).mp hspan (h : Lp ℝ 2 Γ) h.property
  rw [L2.inner_def] at hz
  convert hz using 1
  apply integral_congr_ae
  filter_upwards [hone] with x hx
  simp only [Real.inner_apply, hx, mul_one]

/-- The existing covariance-integral inclusion reproduces the centered dual
pairing without any centeredness premise on Γ. -/
theorem cameronMartinInclusion_dual_noncentered
    (h : CameronMartinSpace Γ) (L : E →L[ℝ] ℝ) :
    L (cameronMartinInclusion Γ h) =
      inner ℝ (gaussianDualToL2 Γ L) (h : Lp ℝ 2 Γ) := by
  rw [cameronMartinInclusion_eq_integral, ← L.integral_comp_comm
    (cameronMartinInclusion_integrable Γ h), L2.inner_def]
  have heq : (fun x => inner ℝ ((gaussianDualToL2 Γ L : Lp ℝ 2 Γ) x)
      ((h : Lp ℝ 2 Γ) x)) =ᵐ[Γ]
      fun x => (h : Lp ℝ 2 Γ) x * L x - (h : Lp ℝ 2 Γ) x * (∫ y, L y ∂Γ) := by
    filter_upwards [gaussianDualToL2_ae Γ L] with x hx
    simp only [Real.inner_apply, hx]
    ring
  have hi : Integrable (fun x => (h : Lp ℝ 2 Γ) x * L x) Γ :=
    (Lp.memLp (h : Lp ℝ 2 Γ)).integrable_mul
      (IsGaussian.memLp_dual Γ L 2 (by norm_num))
  rw [integral_congr_ae heq, integral_sub hi
    (((Lp.memLp (h : Lp ℝ 2 Γ)).integrable (by norm_num)).mul_const _),
    integral_mul_const, gaussianFirstChaos_integral_eq_zero_noncentered Γ h,
    zero_mul, sub_zero]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [map_smul, smul_eq_mul]

theorem cameronMartinInclusion_injective_noncentered :
    Function.Injective (cameronMartinInclusion Γ) := by
  intro h k heq
  apply sub_eq_zero.mp
  apply gaussianFirstChaos_eq_zero_of_dual_inner_zero Γ (h - k)
  intro L
  rw [← cameronMartinInclusion_dual_noncentered Γ (h - k) L,
    map_sub, heq, sub_self, map_zero]

theorem cameronMartinInclusion_eq_iff_noncentered
    (h : CameronMartinSpace Γ) (x : E) :
    cameronMartinInclusion Γ h = x ↔
      ∀ L : E →L[ℝ] ℝ,
        inner ℝ (gaussianDualToL2 Γ L) (h : Lp ℝ 2 Γ) = L x := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  simp only [cameronMartinInclusion_dual_noncentered Γ]

theorem gaussianCovarianceVector_dual_noncentered (L M : E →L[ℝ] ℝ) :
    M (gaussianCovarianceVector Γ L) =
      ∫ x, (M x - ∫ y, M y ∂Γ) * (L x - ∫ y, L y ∂Γ) ∂Γ := by
  rw [gaussianCovarianceVector, cameronMartinInclusion_dual_noncentered Γ,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gaussianDualToL2_ae Γ M, gaussianDualToL2_ae Γ L] with x hM hL
  simp only [gaussianDualInFirstChaos, hM, hL, Real.inner_apply, mul_comm]

theorem gaussianCovarianceVector_source_core_iff_noncentered (x : E) :
    (∃ L : E →L[ℝ] ℝ, ∀ M : E →L[ℝ] ℝ,
      (∫ y, (M y - ∫ z, M z ∂Γ) * (L y - ∫ z, L z ∂Γ) ∂Γ) = M x) ↔
      x ∈ Set.range (gaussianCovarianceVector Γ) := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun M => ?_⟩
    rw [gaussianCovarianceVector_dual_noncentered Γ, hL M]
  · rintro ⟨L, rfl⟩
    exact ⟨L, fun M => (gaussianCovarianceVector_dual_noncentered Γ L M).symm⟩

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem gaussianCovarianceVector_normSq_noncentered (L : E →L[ℝ] ℝ) :
    cameronMartinNormSq Γ (gaussianDualInFirstChaos Γ L) =
      ∫ x, (L x - ∫ y, L y ∂Γ) ^ 2 ∂Γ := by
  change ‖gaussianDualToL2 Γ L‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gaussianDualToL2_ae Γ L] with x hx
  simp only [Real.inner_apply, hx, pow_two]

theorem cameronMartinScore_unique_noncentered
    (h : CameronMartinSpace Γ) (f : Lp ℝ 2 Γ) (hf : f ∈ gaussianFirstChaos Γ)
    (hrep : ∀ L : E →L[ℝ] ℝ,
      inner ℝ (gaussianDualToL2 Γ L) f = L (cameronMartinInclusion Γ h)) :
    f = (h : Lp ℝ 2 Γ) := by
  have heq : cameronMartinInclusion Γ ⟨f, hf⟩ = cameronMartinInclusion Γ h :=
    (cameronMartinInclusion_eq_iff_noncentered Γ ⟨f, hf⟩ _).mpr hrep
  exact congrArg Subtype.val (cameronMartinInclusion_injective_noncentered Γ heq)

theorem cameronMartinScore_tendsto_of_covariance_tendsto_noncentered
    (h : CameronMartinSpace Γ) (L : ℕ → (E →L[ℝ] ℝ))
    (hc : CauchySeq (fun n => gaussianDualToL2 Γ (L n)))
    (hx : Tendsto (fun n => gaussianCovarianceVector Γ (L n)) atTop
      (𝓝 (cameronMartinInclusion Γ h))) :
    Tendsto (fun n => gaussianDualToL2 Γ (L n)) atTop (𝓝 (h : Lp ℝ 2 Γ)) := by
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hc
  have hfmem : f ∈ gaussianFirstChaos Γ :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hf
      (Eventually.of_forall fun n => (gaussianDualInFirstChaos Γ (L n)).property)
  let k : CameronMartinSpace Γ := ⟨f, hfmem⟩
  have hk : Tendsto (fun n => gaussianCovarianceVector Γ (L n)) atTop
      (𝓝 (cameronMartinInclusion Γ k)) :=
    (cameronMartinInclusion Γ).continuous.tendsto k |>.comp
      (tendsto_subtype_rng.mpr hf : Tendsto
        (fun n => gaussianDualInFirstChaos Γ (L n)) atTop (𝓝 k))
  have heq : k = h :=
    cameronMartinInclusion_injective_noncentered Γ (tendsto_nhds_unique hk hx)
  change Tendsto _ _ (𝓝 (k : Lp ℝ 2 Γ)) at hf
  simpa only [heq] using hf

theorem cameronMartinNormSq_tendsto_of_covariance_tendsto_noncentered
    (h : CameronMartinSpace Γ) (L : ℕ → (E →L[ℝ] ℝ))
    (hc : CauchySeq (fun n => gaussianDualToL2 Γ (L n)))
    (hx : Tendsto (fun n => gaussianCovarianceVector Γ (L n)) atTop
      (𝓝 (cameronMartinInclusion Γ h))) :
    Tendsto (fun n => ∫ x, (L n x - ∫ y, L n y ∂Γ) ^ 2 ∂Γ) atTop
      (𝓝 (cameronMartinNormSq Γ h)) := by
  have hn := (cameronMartinScore_tendsto_of_covariance_tendsto_noncentered
    Γ h L hc hx).norm.pow 2
  have hnorm (n : ℕ) : ‖gaussianDualToL2 Γ (L n)‖ ^ 2 =
      ∫ x, (L n x - ∫ y, L n y ∂Γ) ^ 2 ∂Γ :=
    gaussianCovarianceVector_normSq_noncentered Γ (L n)
  change Tendsto _ _ (𝓝 (cameronMartinNormSq Γ h)) at hn
  simpa only [hnorm] using hn

/-- Same CM space, same inclusion, same intrinsic norm for arbitrary mean.
The range is the source covariance-core completion, and its continuous dual
restriction has the norm used by PB-19. No replacement CM object is introduced. -/
theorem cameronMartin_noncentered_characterization :
    Function.Injective (cameronMartinInclusion Γ) ∧
    (∀ x : E, x ∈ Set.range (cameronMartinInclusion Γ) ↔
      ∃ L : ℕ → (E →L[ℝ] ℝ),
        CauchySeq (fun n => gaussianDualToL2 Γ (L n)) ∧
        Tendsto (fun n => gaussianCovarianceVector Γ (L n)) atTop (𝓝 x)) ∧
    (∀ h : CameronMartinSpace Γ,
      (∫ x, (h : Lp ℝ 2 Γ) x ∂Γ) = 0 ∧
      cameronMartinNormSq Γ h = ∫ x, cameronMartinScore Γ h x ^ 2 ∂Γ) ∧
    (∀ L : E →L[ℝ] ℝ, ∀ h : CameronMartinSpace Γ,
      (L.comp (cameronMartinInclusion Γ)) h =
        inner ℝ (gaussianDualToL2 Γ L) (h : Lp ℝ 2 Γ)) := by
  exact ⟨cameronMartinInclusion_injective_noncentered Γ,
    cameronMartinInclusion_range_iff Γ,
    fun h => ⟨gaussianFirstChaos_integral_eq_zero_noncentered Γ h,
      cameronMartinNormSq_eq_integral_score_sq Γ h⟩,
    fun L h => cameronMartinInclusion_dual_noncentered Γ h L⟩

end NlsGge.Probability

