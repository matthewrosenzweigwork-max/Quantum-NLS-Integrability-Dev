import NlsGge.InfiniteVolume.Specification.GaussianShiftMixtureBounds

/-! Finite products of the certified PB-18 densities. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
open NlsGge.Probability

noncomputable section
namespace NlsGge.Specification

/-- Finite products commute with genuine integrable nonnegative densities. -/
theorem pi_withDensity_ofReal {ι : Type*} [Fintype ι] (H : ι → Type*)
    [∀ i, MeasurableSpace (H i)] (G : ∀ i, Measure (H i)) [∀ i, SigmaFinite (G i)]
    (ρ : ∀ i, H i → ℝ)
    (hρ0 : ∀ i x, 0 ≤ ρ i x) (hi : ∀ i, Integrable (ρ i) (G i)) :
    Measure.pi (fun i => (G i).withDensity (fun x => ENNReal.ofReal (ρ i x))) =
      (Measure.pi G).withDensity (fun x => ENNReal.ofReal (∏ i, ρ i (x i))) := by
  classical
  have hfin (i : ι) : IsFiniteMeasure ((G i).withDensity (fun x => ENNReal.ofReal (ρ i x))) := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hρ0 i))]
    exact ENNReal.ofReal_ne_top
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod_dep hi).integrableOn
      (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hρ0 i (x i)),
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hρ0 i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i),
    ← ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn
      (Eventually.of_forall (hρ0 i))]

variable {ι : Type*} [Fintype ι] (H : ι → Type*)
  [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)] [∀ i, SecondCountableTopology (H i)]
  [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
  (G : ∀ i, Measure (H i)) [∀ i, IsGaussian (G i)]

/-- The finite product shift density uses the sum of the component squared CM norms. -/
theorem cameronMartin_product_density
    (hcenter : ∀ i (L : H i →L[ℝ] ℝ), (∫ x, L x ∂G i) = 0)
    (h : ∀ i, CameronMartinSpace (G i)) :
    (Measure.pi G).map (fun x i => x i + cameronMartinInclusion (G i) (h i)) =
      (Measure.pi G).withDensity (fun x => ENNReal.ofReal
        (∏ i, Real.exp (cameronMartinScore (G i) (h i) (x i) -
          cameronMartinNormSq (G i) (h i) / 2))) := by
  rw [Measure.pi_map_pi (f := fun i (x : H i) => x + cameronMartinInclusion (G i) (h i))
    (fun i => (measurable_id.add_const _).aemeasurable)]
  simp_rw [cameronMartin_map_add_eq_withDensity _ (hcenter _) (h _)]
  exact pi_withDensity_ofReal H G _
    (fun _ _ => (Real.exp_pos _).le)
    (fun i => (cameronMartin_expScore_moments (G i) (hcenter i) (h i)).1)

/-- Product PB-18 forward inequality, before observation or mixing. -/
theorem cameronMartin_product_forward_event_bound
    (hcenter : ∀ i (L : H i →L[ℝ] ℝ), (∫ x, L x ∂G i) = 0)
    (h : ∀ i, CameronMartinSpace (G i)) (A : Set (∀ i, H i)) (hA : MeasurableSet A) :
    ((Measure.pi G).map (fun x i => x i + cameronMartinInclusion (G i) (h i))).real A ≤
      Real.exp ((∑ i, cameronMartinNormSq (G i) (h i)) / 2) *
        Real.sqrt ((Measure.pi G).real A) := by
  let ρi : ∀ i, H i → ℝ := fun i x => Real.exp
    (cameronMartinScore (G i) (h i) x - cameronMartinNormSq (G i) (h i) / 2)
  let ρ : (∀ i, H i) → ℝ := fun x => ∏ i, ρi i (x i)
  have hm : ∀ i, Measurable (ρi i) := fun i => by dsimp only [ρi]; fun_prop
  have hmi : Measurable ρ := by dsimp only [ρ]; fun_prop
  have hpos : ∀ x, 0 ≤ ρ x := fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  have hi := Integrable.fintype_prod_dep
    (fun i => (cameronMartin_expScore_moments (G i) (hcenter i) (h i)).1)
  have hi2 : Integrable (fun x => ρ x ^ 2) (Measure.pi G) := by
    dsimp only [ρ]
    simp_rw [← Finset.prod_pow]
    exact Integrable.fintype_prod_dep fun i =>
      (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mp
        (cameronMartin_expScore_moments (G i) (hcenter i) (h i)).2.2.1
  have he2 : (∫ x, ρ x ^ 2 ∂Measure.pi G) =
      Real.exp (∑ i, cameronMartinNormSq (G i) (h i)) := by
    dsimp only [ρ]
    simp_rw [← Finset.prod_pow]
    have heint : (∫ x : ∀ i, H i, ∏ i, ρi i (x i) ^ 2 ∂Measure.pi G) =
        ∏ i, ∫ x, ρi i x ^ 2 ∂G i := by
      convert! (integral_fintype_prod_eq_prod (μ := G) (fun i (x : H i) => ρi i x ^ 2)) using 1
    rw [heint]
    simp_rw [show ∀ i, (∫ x, ρi i x ^ 2 ∂G i) = Real.exp (cameronMartinNormSq (G i) (h i))
      from fun i => (cameronMartin_expScore_moments (G i) (hcenter i) (h i)).2.2.2]
    exact (Real.exp_sum _ _).symm
  let g : (∀ i, H i) → ℝ := A.indicator (fun _ => 1)
  have hg : MemLp g 2 (Measure.pi G) := (memLp_const (1 : ℝ)).indicator hA
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hpos)
    (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    (by simpa using (memLp_two_iff_integrable_sq hmi.aestronglyMeasurable).mpr hi2)
    (by simpa using hg)
  have hg2 : (∫ x, g x ^ 2 ∂Measure.pi G) = (Measure.pi G).real A := by
    have heq : (fun x => g x ^ 2) = A.indicator (1 : (∀ i, H i) → ℝ) := by
      funext x
      by_cases hx : x ∈ A <;> simp [g, hx]
    rw [heq, integral_indicator_one hA]
  have hprod : (fun x => ρ x * g x) = A.indicator ρ := by
    funext x
    by_cases hx : x ∈ A <;> simp [g, hx]
  simp only [Real.rpow_two] at hcs
  rw [hprod, integral_indicator hA, he2, hg2,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.exp_half] at hcs
  simp only [Measure.real]
  rw [cameronMartin_product_density H G hcenter h, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall hpos),
    ENNReal.toReal_ofReal (integral_nonneg hpos)]
  exact hcs

end NlsGge.Specification

namespace NlsGge.Specification

variable {ι : Type*} [Fintype ι] (H : ι → Type*)
  [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)] [∀ i, SecondCountableTopology (H i)]
  [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
  (G : ∀ i, Measure (H i)) [∀ i, IsGaussian (G i)]

theorem cameronMartin_product_reverse_event_bound
    (hcenter : ∀ i (L : H i →L[ℝ] ℝ), (∫ x, L x ∂G i) = 0)
    (h : ∀ i, CameronMartinSpace (G i)) (A : Set (∀ i, H i)) (hA : MeasurableSet A) :
    (Measure.pi G).real A ≤
      Real.exp ((∑ i, cameronMartinNormSq (G i) (h i)) / 2) *
        Real.sqrt (((Measure.pi G).map
          (fun x i => x i + cameronMartinInclusion (G i) (h i))).real A) := by
  let B := (fun (x : ∀ i, H i) i => x i + cameronMartinInclusion (G i) (h i)) ⁻¹' A
  have hm : Measurable (fun (x : ∀ i, H i) i => x i + cameronMartinInclusion (G i) (h i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).add_const _
  have hB : MeasurableSet B := hA.preimage hm
  have hb := cameronMartin_product_forward_event_bound H G hcenter (fun i => -h i) B hB
  have he : (Measure.pi G).map (fun x i => x i + cameronMartinInclusion (G i) (-h i)) B =
      Measure.pi G A := by
    rw [Measure.map_apply (Measurable.of_eval fun i => (measurable_pi_apply i).add_const _) hB]
    congr 1
    ext x
    simp [B, map_neg]
  have he' : Measure.pi G B = (Measure.pi G).map
      (fun x i => x i + cameronMartinInclusion (G i) (h i)) A :=
    (Measure.map_apply hm hA).symm
  simp only [Measure.real, he, he', cameronMartinNormSq, norm_neg] at hb ⊢
  exact hb

/-- Both observed product event bounds on a ball for the exact sum-of-squares norm. -/
theorem cameronMartin_product_observed_bounded {B : Type*} [MeasurableSpace B]
    (hcenter : ∀ i (L : H i →L[ℝ] ℝ), (∫ x, L x ∂G i) = 0)
    (h : ∀ i, CameronMartinSpace (G i)) (T : (∀ i, H i) → B) (hT : Measurable T)
    {M : ℝ} (hM : 0 ≤ M)
    (hh : Real.sqrt (∑ i, cameronMartinNormSq (G i) (h i)) ≤ M)
    (D : Set B) (hD : MeasurableSet D) :
    ((Measure.pi G).map (fun x => T (fun i => x i + cameronMartinInclusion (G i) (h i)))).real D ≤
        Real.exp (M ^ 2 / 2) * Real.sqrt (((Measure.pi G).map T).real D) ∧
    ((Measure.pi G).map T).real D ≤ Real.exp (M ^ 2 / 2) *
      Real.sqrt (((Measure.pi G).map
        (fun x => T (fun i => x i + cameronMartinInclusion (G i) (h i)))).real D) := by
  have hs : 0 ≤ ∑ i, cameronMartinNormSq (G i) (h i) :=
    Finset.sum_nonneg fun i _ => sq_nonneg ‖h i‖
  have he : Real.exp ((∑ i, cameronMartinNormSq (G i) (h i)) / 2) ≤
      Real.exp (M ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg (∑ i, cameronMartinNormSq (G i) (h i))]
  have hm : Measurable (fun (x : ∀ i, H i) i => x i + cameronMartinInclusion (G i) (h i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).add_const _
  have hf := cameronMartin_product_forward_event_bound H G hcenter h (T ⁻¹' D) (hD.preimage hT)
  have hr := cameronMartin_product_reverse_event_bound H G hcenter h (T ⁻¹' D) (hD.preimage hT)
  simp only [Measure.real] at hf hr ⊢
  rw [Measure.map_apply hT hD, Measure.map_apply (show Measurable
    (fun x : ∀ i, H i => T (fun i => x i + cameronMartinInclusion (G i) (h i))) from hT.comp hm) hD]
  rw [Measure.map_apply hm (hD.preimage hT)] at hf hr
  exact ⟨hf.trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)),
    hr.trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩

end NlsGge.Specification
