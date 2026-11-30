import NlsGge.Probability.ConditionalExpectation
import NlsGge.Probability.Disintegration
import NlsGge.Probability.RadonNikodym
import NlsGge.Probability.MeasureUniqueness
import NlsGge.Probability.ForwardMartingale

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace NlsGge.Probability

/-- The source's modulus implies absolute continuity of each collar marginal. -/
theorem absolutelyContinuous_of_real_modulus {Y : Type*} [MeasurableSpace Y]
    (p q : Measure Y) [IsFiniteMeasure q]
    (hmod : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ A : Set Y, MeasurableSet A → p A < ENNReal.ofReal δ → q A < ENNReal.ofReal ε) :
    q ≪ p := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hpA
  by_contra hqA
  obtain ⟨δ, hδ, hδmod⟩ := hmod (q A).toReal
    (ENNReal.toReal_pos hqA (measure_ne_top q A))
  have hlt := hδmod A hA (by rw [hpA]; exact ENNReal.ofReal_pos.mpr hδ)
  rw [ENNReal.ofReal_toReal (measure_ne_top q A)] at hlt
  exact (lt_irrefl _) hlt

/-- Once equivalence has been proved, positive-tail conditioning proves the tail clause.
This is an intermediate proof step; the RN/martingale equivalence step is still separate. -/
theorem completed_tail_trivial_of_conditioning_equivalent {Ω : Type*}
    [mΩ : MeasurableSpace Ω]
    (𝒞 : Set (Measure Ω)) (h𝒞 : ∀ P ∈ 𝒞, IsProbabilityMeasure P)
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ)
    (hac : ∀ P ∈ 𝒞, ∀ Q ∈ 𝒞, P ≪ Q)
    (hcondition : ∀ P ∈ 𝒞, ∀ B : Set Ω, MeasurableSet B →
      (∀ n, ∃ A : Set Ω, MeasurableSet[𝓔 n] A ∧ B =ᵐ[P] A) →
      0 < P B → (P B)⁻¹ • P.restrict B ∈ 𝒞) :
    ∀ P ∈ 𝒞, ∀ B : Set Ω,
      (∀ n, ∃ A : Set Ω, MeasurableSet[𝓔 n] A ∧ B =ᵐ[P] A) →
      P B = 0 ∨ P B = 1 := by
  intro P hP B hB
  let : IsProbabilityMeasure P := h𝒞 P hP
  by_cases hzero : P B = 0
  · exact Or.inl hzero
  · right
    obtain ⟨A, hA, hBA⟩ := hB 0
    have hAm : MeasurableSet A := h𝓔 0 A hA
    have hPA : P A = P B := (measure_congr hBA).symm
    have hAc : ∀ n, ∃ C : Set Ω, MeasurableSet[𝓔 n] C ∧ A =ᵐ[P] C := by
      intro n
      obtain ⟨C, hC, hBC⟩ := hB n
      exact ⟨C, hC, hBA.symm.trans hBC⟩
    have hcond : (P A)⁻¹ • P.restrict A ∈ 𝒞 :=
      hcondition P hP A hAm hAc (by rw [hPA]; exact bot_lt_iff_ne_bot.mpr hzero)
    have hnull : ((P A)⁻¹ • P.restrict A) Aᶜ = 0 := by
      simp only [Measure.smul_apply, Measure.restrict_apply hAm.compl,
        Set.compl_inter_self, measure_empty, smul_zero]
    have hPcompl : P Aᶜ = 0 := hac P hP _ hcond hnull
    have hPAone : P A = 1 := (prob_compl_eq_zero_iff hAm).mp hPcompl
    exact (measure_congr hBA).trans hPAone

/-- In a joint law with a fixed conditional kernel, the collar RN density
is the entire joint RN density, before conversion to a finite real version. -/
theorem joint_likelihood_same_kernel {Y X : Type*}
    [MeasurableSpace Y] [MeasurableSpace X]
    (p q : Measure Y) [IsFiniteMeasure p] [IsFiniteMeasure q]
    (K : Kernel Y X) [IsMarkovKernel K] (hqp : q ≪ p) :
    q ⊗ₘ K = (p ⊗ₘ K).withDensity (fun yx => q.rnDeriv p yx.1) := by
  calc
    q ⊗ₘ K = (p.withDensity (q.rnDeriv p)) ⊗ₘ K := by
      rw [Measure.withDensity_rnDeriv_eq q p hqp]
    _ = _ := Measure.withDensity_compProd (Measure.measurable_rnDeriv q p)

/-- The joint likelihood formula also identifies the actual RN derivative a.e. -/
theorem joint_rnDeriv_same_kernel {Y X : Type*}
    [MeasurableSpace Y] [MeasurableSpace X]
    (p q : Measure Y) [IsFiniteMeasure p] [IsFiniteMeasure q]
    (K : Kernel Y X) [IsMarkovKernel K] :
    (q ⊗ₘ K).rnDeriv (p ⊗ₘ K) =ᵐ[p ⊗ₘ K] fun yx => q.rnDeriv p yx.1 :=
  ProbabilityTheory.rnDeriv_measure_compProd_left q p K

/-- Indicator tests and the conditional expectation integral identity identify
the whole joint law with the common conditional kernel. -/
theorem joint_map_eq_compProd_of_condExp {Ω X Y : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X₀ : Ω → X) (Y₀ : Ω → Y) (hX : Measurable X₀) (hY : Measurable Y₀)
    (𝓔 : ℕ → MeasurableSpace Ω) (n : ℕ) (hE : 𝓔 n ≤ mΩ)
    (hYE : Measurable[𝓔 n] Y₀)
    (K : Kernel Y X) [IsMarkovKernel K]
    (hkernel : ∀ (f : X → ℝ), Measurable f →
      (∃ M : ℝ, ∀ x, |f x| ≤ M) →
      P[(fun ω => f (X₀ ω)) | 𝓔 n] =ᵐ[P]
        (fun ω => ∫ x, f x ∂K (Y₀ ω))) :
    P.map (fun ω => (Y₀ ω, X₀ ω)) = (P.map Y₀) ⊗ₘ K := by
  classical
  apply (kernel_integral_measurable (P.map Y₀) K).2.2.1 _ inferInstance
  intro B A hB hA
  rw [Measure.map_apply (hY.prodMk hX) (hB.prod hA)]
  have hi : Integrable (fun ω => (A.indicator (fun _ : X => (1 : ℝ))) (X₀ ω)) P := by
    change Integrable ((X₀ ⁻¹' A).indicator (fun _ : Ω => (1 : ℝ))) P
    exact (integrable_const (1 : ℝ)).indicator (hX hA)
  have hk := hkernel (A.indicator (fun _ => 1)) (measurable_const.indicator hA)
    ⟨1, fun x => by by_cases hx : x ∈ A <;> simp [hx]⟩
  have hBpre : MeasurableSet[𝓔 n] (Y₀ ⁻¹' B) := hYE hB
  have hreal : (P ((fun ω => (Y₀ ω, X₀ ω)) ⁻¹' (B ×ˢ A))).toReal =
      ∫ y in B, (K y A).toReal ∂P.map Y₀ := by
    calc
      _ = ∫ ω in Y₀ ⁻¹' B, (A.indicator (fun _ : X => (1 : ℝ))) (X₀ ω) ∂P := by
        rw [show (fun ω => (A.indicator (fun _ : X => (1 : ℝ))) (X₀ ω)) =
          (X₀ ⁻¹' A).indicator (fun _ => (1 : ℝ)) from rfl,
          integral_indicator (hX hA), integral_const]
        simp only [smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ,
          Measure.restrict_apply (hX hA)]
        congr 2
        ext ω
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, and_comm]
      _ = ∫ ω in Y₀ ⁻¹' B, P[(fun ω => (A.indicator (fun _ => 1)) (X₀ ω)) | 𝓔 n] ω ∂P :=
        ((conditional_expectation_completion P (𝓔 n) hE
          (fun ω => (A.indicator (fun _ => 1)) (X₀ ω)) hi).2.2.1
            (Y₀ ⁻¹' B) hBpre).symm
      _ = ∫ ω in Y₀ ⁻¹' B, (K (Y₀ ω) A).toReal ∂P := by
        apply setIntegral_congr_ae (hY hB)
        filter_upwards [hk] with ω hω hmem
        exact hω.trans (integral_indicator_one hA)
      _ = _ := (setIntegral_map hB ((K.measurable_coe hA).ennreal_toReal).aestronglyMeasurable
        hY.aemeasurable).symm
  rw [integral_toReal ((K.measurable_coe hA).aemeasurable.restrict)
    (Eventually.of_forall fun y => measure_lt_top (K y) A)] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by
    rw [← Measure.compProd_apply_prod hB hA]
    exact measure_ne_top _ _)).mp hreal

/-- A Borel collar density is also the joint-observation density. This is a
real-valued version, integrable before any real integral is used. -/
theorem local_likelihood_of_joint_map {Ω X Y : Type*}
    [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X₀ : Ω → X) (Y₀ : Ω → Y) (hX : Measurable X₀) (hY : Measurable Y₀)
    (K : Kernel Y X) [IsMarkovKernel K]
    (hP : P.map (fun ω => (Y₀ ω, X₀ ω)) = (P.map Y₀) ⊗ₘ K)
    (hQ : Q.map (fun ω => (Y₀ ω, X₀ ω)) = (Q.map Y₀) ⊗ₘ K)
    (hac : Q.map Y₀ ≪ P.map Y₀) :
    ∃ r : Y → ℝ, Measurable r ∧ (∀ y, 0 ≤ r y) ∧
      Integrable (fun ω => r (Y₀ ω)) P ∧
      (∫ ω, r (Y₀ ω) ∂P) = 1 ∧
      ∀ A : Set Ω,
        MeasurableSet[MeasurableSpace.comap (fun ω => (Y₀ ω, X₀ ω)) (mY.prod mX)] A →
        Q A = ENNReal.ofReal (∫ ω in A, r (Y₀ ω) ∂P) := by
  obtain ⟨r, hr, hrpos, hri, hrset, hrmean, _⟩ :=
    finite_measure_radon_nikodym (P.map Y₀) (Q.map Y₀) hac
  have hriP : Integrable (fun ω => r (Y₀ ω)) P :=
    hri.comp_measurable hY
  refine ⟨r, hr, hrpos, hriP, ?_, ?_⟩
  · rw [← integral_map hY.aemeasurable hr.aestronglyMeasurable, hrmean]
    simp only [measure_univ, ENNReal.toReal_one]
  · have hqd : Q.map Y₀ = (P.map Y₀).withDensity (fun y => ENNReal.ofReal (r y)) := by
      ext A hA
      rw [hrset A hA, withDensity_apply _ hA,
        ← ofReal_integral_eq_lintegral_ofReal hri.integrableOn
          (Eventually.of_forall fun y => hrpos y)]
    have hjoint : Q.map (fun ω => (Y₀ ω, X₀ ω)) =
        (P.map (fun ω => (Y₀ ω, X₀ ω))).withDensity
          (fun yx => ENNReal.ofReal (r yx.1)) := by
      rw [hQ, hqd, hP]
      exact Measure.withDensity_compProd hr.ennreal_ofReal
    rintro A ⟨D, hD, rfl⟩
    rw [← Measure.map_apply (hY.prodMk hX) hD, hjoint, withDensity_apply _ hD]
    calc
      _ = ∫⁻ ω in (fun ω => (Y₀ ω, X₀ ω)) ⁻¹' D,
          ENNReal.ofReal (r (Y₀ ω)) ∂P :=
        setLIntegral_map hD
          (show Measurable (fun yx : Y × X => ENNReal.ofReal (r yx.1)) from
            hr.ennreal_ofReal.comp measurable_fst) (hY.prodMk hX)
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hriP.integrableOn
        (Eventually.of_forall fun ω => hrpos (Y₀ ω))).symm

/-- The uniform absolute-continuity modulus controls the mass in every
likelihood tail, which is the source's uniform-integrability step. -/
theorem uniformIntegrable_likelihoods_of_modulus {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (D : ℕ → Ω → ℝ) (hD : ∀ n, Measurable (D n))
    (hpos : ∀ n x, 0 ≤ D n x) (hint : ∀ n, Integrable (D n) P)
    (hmean : ∀ n, (∫ x, D n x ∂P) = 1)
    (htail : ∀ n C, Q {x | C ≤ D n x} =
      ENNReal.ofReal (∫ x in {x | C ≤ D n x}, D n x ∂P))
    (hmod : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n C,
      P {x | C ≤ D n x} < ENNReal.ofReal δ →
      Q {x | C ≤ D n x} < ENNReal.ofReal ε) :
    UniformIntegrable D 1 P := by
  apply uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hD n).aestronglyMeasurable)
  intro ε hε
  by_cases hεtop : ε = ∞
  · subst ε
    exact ⟨0, fun _ => le_top⟩
  obtain ⟨δ, hδ, hδmod⟩ := hmod ε.toReal (ENNReal.toReal_pos hε.ne' hεtop)
  let C : ℝ≥0 := ⟨2 / δ + 1, by positivity⟩
  have hC : 0 < (C : ℝ) := by change 0 < 2 / δ + 1; positivity
  have hCδ : 1 < (C : ℝ) * δ := by
    change 1 < (2 / δ + 1) * δ
    have hdiv : 2 / δ * δ = 2 := div_mul_cancel₀ _ hδ.ne'
    nlinarith
  refine ⟨C, fun n => ?_⟩
  let A : Set Ω := {x | (C : ℝ) ≤ D n x}
  have hA : MeasurableSet A := measurableSet_le measurable_const (hD n)
  have hsmall : P A < ENNReal.ofReal δ := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall (hpos n)) (hint n) (C : ℝ)
    rw [hmean n] at hmarkov
    have hreal : (P A).toReal < δ := by
      change (C : ℝ) * (P A).toReal ≤ 1 at hmarkov
      nlinarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top P A)]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hreal
  have hbound := (hδmod n (C : ℝ) hsmall).le
  rw [ENNReal.ofReal_toReal hεtop] at hbound
  have hevent : {x | C ≤ ‖D n x‖₊} = A := by
    ext x
    change C ≤ ‖D n x‖₊ ↔ (C : ℝ) ≤ D n x
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (hpos n x)]
  rw [hevent]
  have hiA : Integrable (A.indicator (D n)) P := (hint n).indicator hA
  rw [eLpNorm_one_eq_lintegral_enorm hiA.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hiA]
  have hnorm : (fun x => ‖A.indicator (D n) x‖) = A.indicator (D n) := by
    funext x
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun x _ => hpos n x) x)]
  rw [hnorm, integral_indicator hA, ← htail n (C : ℝ)]
  exact hbound

/-- PB-06 and finite-measure uniqueness extend the local densities to the
ambient field. This is the source's forward-martingale step. -/
theorem global_density_of_ui_local_likelihoods {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ℱ : Filtration ℕ mΩ) (hgen : (⨆ n, ℱ n) = mΩ)
    (D : ℕ → Ω → ℝ) (hD : StronglyAdapted ℱ D)
    (hint : ∀ n, Integrable (D n) P) (hpos : ∀ n x, 0 ≤ D n x)
    (hmean : ∀ n, (∫ x, D n x ∂P) = 1)
    (hlocal : ∀ n A, MeasurableSet[ℱ n] A →
      Q A = ENNReal.ofReal (∫ x in A, D n x ∂P))
    (hUI : UniformIntegrable D 1 P) :
    ∃ g : Ω → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g P ∧
      (∫ x, g x ∂P) = 1 ∧ Q = P.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      (∀ᵐ x ∂P, Tendsto (fun n => D n x) atTop (𝓝 (g x))) := by
  have hlocreal : ∀ n A, MeasurableSet[ℱ n] A →
      (∫ x in A, D n x ∂P) = (Q A).toReal := by
    intro n A hA
    rw [hlocal n A hA, ENNReal.toReal_ofReal
      (setIntegral_nonneg (ℱ.le n A hA) (fun x _ => hpos n x))]
  have hM : Martingale D ℱ P := martingale_of_setIntegral_eq_succ hD hint
    (fun n A hA => (hlocreal n A hA).trans
      (hlocreal (n + 1) A (ℱ.mono (Nat.le_succ n) A hA)).symm)
  obtain ⟨f, hfi, _, hlim, hL1, _, hpositive⟩ :=
    ui_forward_martingale_limit P ℱ D hM hint hUI
  obtain ⟨hfpos, hfmean⟩ := hpositive (fun n => Eventually.of_forall (hpos n)) hmean
  let g : Ω → ℝ := fun x => max 0 (hfi.aestronglyMeasurable.mk f x)
  have hgm : Measurable g := measurable_const.max hfi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgf : g =ᵐ[P] f := by
    filter_upwards [hfi.aestronglyMeasurable.ae_eq_mk, hfpos] with x hx hpx
    exact (congrArg (max 0) hx.symm).trans (max_eq_right hpx)
  have hgi : Integrable g P := hfi.congr hgf.symm
  have hgpos : ∀ x, 0 ≤ g x := fun x => le_max_left _ _
  have hgmean : (∫ x, g x ∂P) = 1 := (integral_congr_ae hgf).trans hfmean
  have hLp : Tendsto (fun n => eLpNorm (D n - g) 1 P) atTop (𝓝 0) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL1
    simp only [ENNReal.ofReal_zero] at ht
    apply ht.congr'
    apply Eventually.of_forall
    intro n
    change ENNReal.ofReal (∫ x, |D n x - f x| ∂P) = eLpNorm (D n - g) 1 P
    have heq : D n - g =ᵐ[P] D n - f := by
      filter_upwards [hgf] with x hx using congrArg (D n x - ·) hx
    rw [eLpNorm_congr_ae heq,
      eLpNorm_one_eq_lintegral_enorm ((hint n).sub hfi).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hint n).sub hfi)]
    rfl
  have hmass : (∫⁻ x, ENNReal.ofReal (g x) ∂P) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hgpos), hgmean]
    exact ENNReal.ofReal_one
  let : IsProbabilityMeasure (P.withDensity (fun x => ENNReal.ofReal (g x))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hmass⟩
  refine ⟨g, hgm, hgpos, hgi, hgmean, ?_, ?_⟩
  · let C : Set (Set Ω) := ⋃ n : ℕ, {A | MeasurableSet[ℱ n] A}
    have hCgen : mΩ = MeasurableSpace.generateFrom C :=
      hgen.symm.trans (MeasurableSpace.generateFrom_iUnion_measurableSet
        (fun n : ℕ => (ℱ n : MeasurableSpace Ω))).symm
    have hCpi : IsPiSystem C := by
      intro A hA B hB hne
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hA
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hB
      refine Set.mem_iUnion.mpr ⟨max n m, ?_⟩
      exact (ℱ.mono (Nat.le_max_left n m) A hn).inter
        (ℱ.mono (Nat.le_max_right n m) B hm)
    apply (finite_measure_determining_algebra.{_, 0}).1 Ω Q
      (P.withDensity (fun x => ENNReal.ofReal (g x))) C hCgen hCpi
        (Set.mem_iUnion.mpr ⟨0, MeasurableSet.univ⟩)
    · intro A hA
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hA
      have hAlim : Tendsto (fun n => ∫ x in A, D n x ∂P) atTop
          (𝓝 (∫ x in A, g x ∂P)) := by
        apply tendsto_integral_of_L1' g (Eventually.of_forall fun n => (hint n).integrableOn)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLp
          (fun n => bot_le) (fun n => eLpNorm_restrict_le (D n - g) 1 P A)
      have hconst : ∀ᶠ n in atTop, (∫ x in A, D n x ∂P) = (Q A).toReal :=
        (eventually_ge_atTop m).mono fun n hn => hlocreal n A (ℱ.mono hn A hm)
      have hgA : (∫ x in A, g x ∂P) = (Q A).toReal :=
        tendsto_nhds_unique hAlim
          (tendsto_const_nhds.congr' (hconst.mono fun n hn => hn.symm))
      rw [withDensity_apply _ (ℱ.le m A hm),
        ← ofReal_integral_eq_lintegral_ofReal hgi.integrableOn
          (Eventually.of_forall hgpos), hgA, ENNReal.ofReal_toReal (measure_ne_top Q A)]
  · filter_upwards [hlim, hgf] with x hx hfx
    rwa [hfx]

/-- An eventual exterior-measurable sequence has a completed-exterior
measurable nonnegative a.e. limit, separately for each exterior. -/
theorem completed_tail_events_of_eventual_measurable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (𝓔 : ℕ → MeasurableSpace Ω) (D : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hgpos : ∀ x, 0 ≤ g x)
    (hlim : ∀ᵐ x ∂P, Tendsto (fun n => D n x) atTop (𝓝 (g x)))
    (hlate : ∀ m, ∀ᶠ n in atTop, Measurable[𝓔 m] (D n)) :
    ∀ B : Set ℝ, MeasurableSet B → ∀ m,
      ∃ A : Set Ω, MeasurableSet[𝓔 m] A ∧ g ⁻¹' B =ᵐ[P] A := by
  intro B hB m
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlate m)
  let f : Ω → ℝ := fun x =>
    (liminf (fun n : ℕ => ENNReal.ofReal (D (n + N) x)) atTop).toReal
  have hfm : Measurable[𝓔 m] f :=
    (Measurable.liminf (fun n => (hN (n + N) (Nat.le_add_left N n)).ennreal_ofReal)).ennreal_toReal
  have hgf : g =ᵐ[P] f := by
    filter_upwards [hlim] with x hx
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hx.comp (tendsto_add_atTop_nat N))
    have heq := ht.liminf_eq
    change liminf (fun n : ℕ => ENNReal.ofReal (D (n + N) x)) atTop =
      ENNReal.ofReal (g x) at heq
    change g x = (liminf (fun n : ℕ => ENNReal.ofReal (D (n + N) x)) atTop).toReal
    rw [heq, ENNReal.toReal_ofReal (hgpos x)]
  exact ⟨f ⁻¹' B, hfm hB, hgf.mono fun x hx => by simp only [Set.mem_preimage, hx]⟩

/-- A probability-trivial completed tail makes a measurable real density
constant; its normalization identifies the constant as one. -/
theorem density_eq_one_of_completed_tail_trivial {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓔 : ℕ → MeasurableSpace Ω)
    (htrivial : ∀ A : Set Ω,
      (∀ n, ∃ B : Set Ω, MeasurableSet[𝓔 n] B ∧ A =ᵐ[P] B) →
      P A = 0 ∨ P A = 1)
    (g : Ω → ℝ) (hgm : Measurable g) (hgmean : (∫ x, g x ∂P) = 1)
    (hgevents : ∀ B : Set ℝ, MeasurableSet B → ∀ m,
      ∃ A : Set Ω, MeasurableSet[𝓔 m] A ∧ g ⁻¹' B =ᵐ[P] A) :
    g =ᵐ[P] fun _ => 1 := by
  let : IsZeroOneMeasure (P.map g) := ⟨fun B hB => by
    rw [Measure.map_apply hgm hB]
    exact htrivial (g ⁻¹' B) (hgevents B hB)⟩
  obtain ⟨c, hc⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := P.map g)
  have hgc : g =ᵐ[P] fun _ => c :=
    ae_of_ae_map (μ := P) (p := fun y : ℝ => y = c) hgm.aemeasurable (by rw [hc]; simp)
  have hc1 : c = 1 := by
    have heq := (integral_congr_ae hgc).symm.trans hgmean
    simpa [integral_const, measureReal_def] using heq
  simpa only [hc1] using hgc


/-- thm:PB-04, with completions expressed by a.e.-equal raw representatives. -/
theorem common_collar_uniqueness {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    (𝒞 : Set (Measure Ω)) (h𝒞 : ∀ P ∈ 𝒞, IsProbabilityMeasure P)
    (𝓧 𝓨 : ℕ → Type*) [mX : ∀ n, MeasurableSpace (𝓧 n)]
    [mY : ∀ n, MeasurableSpace (𝓨 n)]
    [∀ n, StandardBorelSpace (𝓧 n)] [∀ n, StandardBorelSpace (𝓨 n)]
    (X : ∀ n, Ω → 𝓧 n) (Y : ∀ n, Ω → 𝓨 n)
    (hX : ∀ n, @Measurable Ω (𝓧 n) mΩ (mX n) (X n))
    (hY : ∀ n, @Measurable Ω (𝓨 n) mΩ (mY n) (Y n))
    (hobs :
      Monotone (fun n => MeasurableSpace.comap (fun ω => (X n ω, Y n ω))
        ((mX n).prod (mY n))) ∧
      (⨆ n, MeasurableSpace.comap (fun ω => (X n ω, Y n ω))
        ((mX n).prod (mY n))) = mΩ)
    (𝓔 : ℕ → MeasurableSpace Ω)
    (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : Antitone 𝓔)
    (hYE : ∀ n, @Measurable Ω (𝓨 n) (𝓔 n) (mY n) (Y n))
    (hlate : ∀ m, ∀ᶠ n in atTop, @Measurable Ω (𝓨 n) (𝓔 m) (mY n) (Y n))
    (K : ∀ n, Kernel (𝓨 n) (𝓧 n)) [∀ n, IsMarkovKernel (K n)]
    (hkernel : ∀ n P, P ∈ 𝒞 → ∀ (f : 𝓧 n → ℝ),
      @Measurable (𝓧 n) ℝ (mX n) (borel ℝ) f →
      (∃ M : ℝ, ∀ x, |f x| ≤ M) →
      P[(fun ω => f (X n ω)) | 𝓔 n] =ᵐ[P]
        (fun ω => ∫ x, f x ∂K n (Y n ω)))
    (hmodulus : ∀ P ∈ 𝒞, ∀ Q ∈ 𝒞, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ n (A : Set (𝓨 n)),
        @MeasurableSet (𝓨 n) (mY n) A →
        (((P.map (Y n)) A < ENNReal.ofReal δ →
          (Q.map (Y n)) A < ENNReal.ofReal ε) ∧
         ((Q.map (Y n)) A < ENNReal.ofReal δ →
          (P.map (Y n)) A < ENNReal.ofReal ε)))
    (hcondition : ∀ P ∈ 𝒞, ∀ B : Set Ω, @MeasurableSet Ω mΩ B →
      (∀ n, ∃ A : Set Ω, @MeasurableSet Ω (𝓔 n) A ∧ B =ᵐ[P] A) →
      0 < P B → (P B)⁻¹ • P.restrict B ∈ 𝒞) :
    (∀ P ∈ 𝒞, ∀ Q ∈ 𝒞, P ≪ Q ∧ Q ≪ P) ∧
    (∀ P ∈ 𝒞, ∀ B : Set Ω,
      (∀ n, ∃ A : Set Ω, @MeasurableSet Ω (𝓔 n) A ∧ B =ᵐ[P] A) →
      P B = 0 ∨ P B = 1) ∧
    (∀ P ∈ 𝒞, ∀ Q ∈ 𝒞, P = Q) := by
  let F : ℕ → MeasurableSpace Ω := fun n =>
    MeasurableSpace.comap (fun ω => (Y n ω, X n ω)) ((mY n).prod (mX n))
  have hswap (n : ℕ) : F n =
      MeasurableSpace.comap (fun ω => (X n ω, Y n ω)) ((mX n).prod (mY n)) := by
    dsimp only [F]
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.comap_prodMk, sup_comm]
  let ℱ : Filtration ℕ mΩ :=
    ⟨F, (fun n m hnm => by rw [hswap n, hswap m]; exact hobs.1 hnm),
      fun n => ((hY n).prodMk (hX n)).comap_le⟩
  have hgen : (⨆ n, ℱ n) = mΩ := by
    change (⨆ n, F n) = mΩ
    simp only [hswap]
    exact hobs.2
  have hdensity : ∀ P ∈ 𝒞, ∀ Q ∈ 𝒞,
      ∃ g : Ω → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g P ∧
        (∫ x, g x ∂P) = 1 ∧ Q = P.withDensity (fun x => ENNReal.ofReal (g x)) ∧
        (∀ B : Set ℝ, MeasurableSet B → ∀ m,
          ∃ A : Set Ω, MeasurableSet[𝓔 m] A ∧ g ⁻¹' B =ᵐ[P] A) := by
    intro P hP Q hQ
    let : IsProbabilityMeasure P := h𝒞 P hP
    let : IsProbabilityMeasure Q := h𝒞 Q hQ
    have hlocalExists : ∀ n, ∃ r : 𝓨 n → ℝ, Measurable r ∧ (∀ y, 0 ≤ r y) ∧
        Integrable (fun ω => r (Y n ω)) P ∧
        (∫ ω, r (Y n ω) ∂P) = 1 ∧
        ∀ A : Set Ω, MeasurableSet[F n] A →
          Q A = ENNReal.ofReal (∫ ω in A, r (Y n ω) ∂P) := by
      intro n
      have hac : Q.map (Y n) ≪ P.map (Y n) :=
        absolutelyContinuous_of_real_modulus _ _ (fun ε hε => by
          obtain ⟨δ, hδ, hd⟩ := hmodulus P hP Q hQ ε hε
          exact ⟨δ, hδ, fun A hA hsmall => (hd n A hA).1 hsmall⟩)
      exact local_likelihood_of_joint_map P Q (X n) (Y n) (hX n) (hY n) (K n)
        (joint_map_eq_compProd_of_condExp P (X n) (Y n) (hX n) (hY n)
          𝓔 n (h𝓔 n) (hYE n) (K n) (hkernel n P hP))
        (joint_map_eq_compProd_of_condExp Q (X n) (Y n) (hX n) (hY n)
          𝓔 n (h𝓔 n) (hYE n) (K n) (hkernel n Q hQ)) hac
    choose r hr hrpos hri hrmean hrlocal using hlocalExists
    let D : ℕ → Ω → ℝ := fun n ω => r n (Y n ω)
    have hDF : ∀ n, Measurable[F n] (D n) := by
      intro n
      have hp : @Measurable Ω (𝓨 n × 𝓧 n) (F n) ((mY n).prod (mX n))
          (fun ω => (Y n ω, X n ω)) := measurable_iff_comap_le.mpr le_rfl
      exact (hr n).comp (measurable_fst.comp hp)
    have hDm : ∀ n, Measurable (D n) := fun n => (hr n).comp (hY n)
    have hpos : ∀ n x, 0 ≤ D n x := fun n x => hrpos n (Y n x)
    have hUI : UniformIntegrable D 1 P := by
      apply uniformIntegrable_likelihoods_of_modulus P Q D hDm hpos hri hrmean
      · intro n C
        exact hrlocal n {x | C ≤ D n x} (measurableSet_le measurable_const (hDF n))
      · intro ε hε
        obtain ⟨δ, hδ, hd⟩ := hmodulus P hP Q hQ ε hε
        refine ⟨δ, hδ, fun n C hsmall => ?_⟩
        have hA : MeasurableSet {y : 𝓨 n | C ≤ r n y} :=
          measurableSet_le measurable_const (hr n)
        change Q (Y n ⁻¹' {y | C ≤ r n y}) < ENNReal.ofReal ε
        rw [← Measure.map_apply (hY n) hA]
        apply (hd n {y | C ≤ r n y} hA).1
        rw [Measure.map_apply (hY n) hA]
        exact hsmall
    obtain ⟨g, hgm, hgpos, hgi, hgmean, hQg, hlim⟩ :=
      global_density_of_ui_local_likelihoods P Q ℱ hgen D
        (fun n => (hDF n).stronglyMeasurable) hri hpos hrmean hrlocal hUI
    refine ⟨g, hgm, hgpos, hgi, hgmean, hQg,
      completed_tail_events_of_eventual_measurable P 𝓔 D g hgpos hlim ?_⟩
    intro m
    exact (hlate m).mono fun n hn => (hr n).comp hn
  have hac : ∀ P ∈ 𝒞, ∀ Q ∈ 𝒞, P ≪ Q := by
    intro P hP Q hQ
    obtain ⟨g, _, _, _, _, hPg, _⟩ := hdensity Q hQ P hP
    rw [hPg]
    exact withDensity_absolutelyContinuous Q _
  have htrivial := completed_tail_trivial_of_conditioning_equivalent 𝒞 h𝒞 𝓔 h𝓔 hac hcondition
  refine ⟨fun P hP Q hQ => ⟨hac P hP Q hQ, hac Q hQ P hP⟩, htrivial, ?_⟩
  intro P hP Q hQ
  let : IsProbabilityMeasure P := h𝒞 P hP
  obtain ⟨g, hgm, _, _, hgmean, hQg, hgevents⟩ := hdensity P hP Q hQ
  have hg1 := density_eq_one_of_completed_tail_trivial P 𝓔 (htrivial P hP) g hgm hgmean hgevents
  have hd := withDensity_congr_ae (hg1.fun_comp ENNReal.ofReal)
  have heq : P.withDensity (fun x => ENNReal.ofReal (g x)) = P := by
    have hd' : P.withDensity (fun x => ENNReal.ofReal (g x)) =
        P.withDensity (fun _ : Ω => (1 : ℝ≥0∞)) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one] using hd
    exact hd'.trans (by rw [withDensity_const, one_smul])
  exact (hQg.trans heq).symm

end NlsGge.Probability
