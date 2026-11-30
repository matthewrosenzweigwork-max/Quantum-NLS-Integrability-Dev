import NlsGge.Probability.RamerJacobiLocalization
import NlsGge.Probability.RamerJacobiDensity
import NlsGge.Probability.RamerJacobiReciprocal
import NlsGge.Probability.RamerJacobiInverse
import NlsGge.Probability.RamerJacobiLocalLimit
import NlsGge.Ramer.RamerStep10
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
local instance cmCompleteRamerGlobal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ] :
    CompleteSpace (NlsGge.Probability.CameronMartinSpace γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (NlsGge.Probability.gaussianDualToL2 γ))).topologicalClosure
  infer_instance


namespace NlsGge.Probability
open NlsGge.Analysis.RegularizedDeterminant
/--
H is the admitted canonical Cameron–Martin realization of γ. -/
theorem ramer_global_jacobi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (γ : Measure E) [IsGaussian γ] [γ.IsOpenPosMeasure]
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)
    (T : E ≃ₜ E) (K : E → CameronMartinSpace γ)
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hK : Continuous K)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (hDc : Continuous D)
    (hinv : ∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))) :
    ∃ d : E → ℝ, RamerJacobiProbe.LocalGaussianDivergence γ K D Set.univ d ∧
      let J : E → ℝ := fun x =>
        |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)
      Measure.map T.symm γ = γ.withDensity (fun x => ENNReal.ofReal (J x)) ∧
      (∀ᵐ x ∂γ, 0 < J x) ∧ Integrable J γ ∧ (∫ x, J x ∂γ) = 1 := by
  obtain ⟨d, hdm, hd⟩ := RamerJacobiLocalization.exists_localGaussianDivergence γ hcenter hK hD hDc
  let G := RamerJacobiInverse.inverseDisplacement γ T K
  let B := RamerJacobiInverse.inverseDerivative γ T D
  have hG : Continuous G := RamerJacobiInverse.continuous_inverseDisplacement γ T hK
  have hBc : Continuous B := RamerJacobiInverse.continuous_inverseDerivative γ T hDc hinv
  have hB : ∀ y, HasFDerivAt
      (fun h : CameronMartinSpace γ => G (y + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (B y)) 0 :=
    RamerJacobiInverse.hasFDerivAt_inverseDisplacement γ T hT hD hDc hinv
  have hBinv : ∀ y, IsUnit (1 + HilbertSchmidt.toCLM (B y)) :=
    RamerJacobiInverse.isUnit_inverseDerivative γ T hinv
  have hTs : ∀ y, T.symm y = y + cameronMartinInclusion γ (G y) :=
    RamerJacobiInverse.inverse_transform γ T hT
  have hGT : ∀ x, G (T x) = -K x := by
    intro x
    simp only [G, RamerJacobiInverse.inverseDisplacement, T.symm_apply_apply]
  obtain ⟨e, hem, he⟩ := RamerJacobiLocalization.exists_localGaussianDivergence γ hcenter hG hB hBc
  let J : E → ℝ := fun x =>
    |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)
  let JG : E → ℝ := fun y =>
    |det2 (B y)| * Real.exp (-e y - cameronMartinNormSq γ (G y) / 2)
  have hJm : Measurable J :=
    ((continuous_det2.comp hDc).abs.measurable.mul
      (Real.measurable_exp.comp (hdm.neg.sub ((hK.norm.pow 2).div_const 2).measurable)))
  have hJGm : Measurable JG :=
    ((continuous_det2.comp hBc).abs.measurable.mul
      (Real.measurable_exp.comp (hem.neg.sub ((hG.norm.pow 2).div_const 2).measurable)))
  have hJp : ∀ x, 0 < J x := RamerJacobiProbe.ramer_jacobian_pos γ K D d hinv
  have hmap : Measure.map T.symm γ = γ.withDensity (fun x => ENNReal.ofReal (J x)) := by
    apply NlsGge.Ramer.map_symm_eq_withDensity_of_local γ T
      (fun x => ENNReal.ofReal (J x)) hJm.ennreal_ofReal
    intro x₀
    obtain ⟨V₁, hV₁, hx₁, hge₁, hn₁⟩ := RamerJacobiLocalLimit.exists_local_lower_bound γ hcenter
      T hT hK hD hDc hinv hdm hd x₀
    obtain ⟨V₂, hV₂, hx₂, hge₂, hn₂⟩ := RamerJacobiLocalLimit.exists_local_lower_bound γ hcenter
      T.symm hTs hG hB hBc hBinv hem he (T x₀)
    let U := V₁ ∩ T ⁻¹' V₂
    have hU : IsOpen U := hV₁.inter (hV₂.preimage T.continuous)
    have hUV₁ : U ⊆ V₁ := inter_subset_left
    have hUV₂ : T '' U ⊆ V₂ := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
    have hnull : ∀ N : Set E, γ N = 0 → γ (U ∩ T ⁻¹' N) = 0 :=
      fun N hN => measure_mono_null (inter_subset_inter_left _ hUV₁) (hn₁ N hN)
    have hprod := RamerJacobiProbe.ramer_jacobian_inverse_mul γ hcenter hT hD hB hU
      (fun x _ => hGT x) hd he hnull
    have hTU : IsOpen (T '' U) := T.isOpenMap U hU
    have hnullInv : ∀ N : Set E, γ N = 0 → γ (T '' U ∩ T.symm ⁻¹' N) = 0 :=
      fun N hN => measure_mono_null (inter_subset_inter_left _ hUV₂) (hn₂ N hN)
    have htrans := RamerJacobiProbe.ae_restrict_comp_of_preimage_null γ hTU.measurableSet hnullInv
      ((ae_restrict_iff' hU.measurableSet).mp hprod)
    have hprod' : ∀ᵐ y ∂γ, y ∈ T '' U →
        ENNReal.ofReal (J (T.symm y)) * ENNReal.ofReal (JG y) = 1 := by
      apply (ae_restrict_iff' hTU.measurableSet).mp
      filter_upwards [htrans, ae_restrict_mem hTU.measurableSet] with y hy hyU
      have hys : T.symm y ∈ U := by
        obtain ⟨x, hx, rfl⟩ := hyU
        simpa only [T.symm_apply_apply] using hx
      have hp : JG y * J (T.symm y) = 1 := by
        simpa only [T.apply_symm_apply] using hy hys
      rw [← ENNReal.ofReal_mul (le_of_lt (hJp _)), mul_comm (J _) (JG _), hp]
      exact ENNReal.ofReal_one
    have himg : ∀ A : Set E, T.symm ⁻¹' A = T '' A := by
      intro A
      ext y
      constructor
      · intro hy
        exact ⟨T.symm y, hy, T.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        change T.symm (T x) ∈ A
        rwa [T.symm_apply_apply]
    have hlocal := NlsGge.Ramer.localJacobiUC_of_two_sided γ T U hU
      (fun x => ENNReal.ofReal (J x)) (fun y => ENNReal.ofReal (JG y))
      hJm.ennreal_ofReal hJGm.ennreal_ofReal
      (fun A hA => by
        have hpre : T ⁻¹' A ⊆ V₁ := by
          intro x hx
          obtain ⟨z, hz, hzx⟩ := hA hx
          have hxz := T.injective hzx
          exact hUV₁ (hxz ▸ hz)
        simpa only [inter_eq_right.mpr hpre] using hge₁ A)
      (fun A hA => by
        have hpre : T '' A ⊆ V₂ := (image_mono hA).trans hUV₂
        have hh := hge₂ A
        rw [himg, inter_eq_right.mpr hpre] at hh
        exact hh) hprod'
    exact ⟨U, hU, ⟨hx₁, hx₂⟩, hlocal⟩
  have hm : AEStronglyMeasurable J γ := hJm.aestronglyMeasurable
  have hnn : ∀ᵐ x ∂γ, 0 ≤ J x := Eventually.of_forall fun x => (hJp x).le
  obtain ⟨hI, hmass⟩ := RamerJacobiProbe.integrable_integral_one_of_map_symm_eq_withDensity
    γ T J hm hnn hmap
  exact ⟨d, hd, hmap, Eventually.of_forall hJp, hI, hmass⟩

end NlsGge.Probability
