import LiebLiniger.FixedPeriod.Conditional.Nls004G21aA
import NlsGge.Ramer.General.RamerGeneral
import LiebLiniger.FixedPeriod.Conditional.Nls004G13a

/-!
NLS-004 G21a(B), geometric Gaussian realization and cylindrical Ramer limit.
This is an intermediate result: the cylindrical determinant density below is not
`geomFourierDensity`. The physical finite-energy/tail/determinant comparison must
still be established before claiming the frozen G21a probability limit.
The measurable real representative is chosen explicitly modulo gamma-null sets.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Ramer NlsGge.Ramer.General
open NlsGge.Analysis.RegularizedDeterminant
variable {lo up : ℝ}

/-- The generic law is exactly the accepted geometric product-law realization
transported by the coordinate-preserving isometry. -/
theorem geomRamer_gaussian (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) :
    MeasurePreserving (geomRamerEquiv b d s hs) (gamma b d s)
      (geomRamerSetting b d s hs).γE := by
  let S := geomRamerSetting b d s hs
  let e := geomRamerEquiv b d s hs
  refine ⟨e.continuous.measurable, ?_⟩
  have he : ∀ᵐ z ∂S.γ, e (geomSequenceRealization b d s z) = S.R z := by
    filter_upwards [ae_geomSequenceRealization_coordinates b d s hs,
      S.coord_R_ae] with z hz hr
    apply S.E_ext
    intro n
    rw [geomRamerEquiv_coord, hz, hr n]
  change ((NlsGge.Measure.countableComplexGaussian (rate b d.val)).map
    (geomSequenceRealization b d s)).map e = S.γ.map S.R
  rw [Measure.map_map e.continuous.measurable (measurable_geomSequenceRealization b d s)]
  exact Measure.map_congr he

/-- Concrete inverse-map Radon--Nikodym density, normalized and positive almost
surely, with the generic finite-section Ramer density converging in measure.
This conclusion deliberately keeps that finite density visible. -/
theorem geomRamer_density_cylindrical (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1) :
    let S := geomRamerSetting b d s hs
    let K := geomRamerK b hb d s hs hs1
    ∃ J : GeomE b d s → ℝ, Measurable J ∧
      (∀ᵐ x ∂gamma b d s, 0 < J x) ∧
      (gamma b d s).map (geomWeightedHomeo b hb d s).symm =
        (gamma b d s).withDensity (fun x => ENNReal.ofReal (J x)) ∧
      Integrable J (gamma b d s) ∧ (∫ x, J x ∂gamma b d s) = 1 ∧
      TendstoInMeasure (gamma b d s)
        (fun N x => finiteRamerDensity (fun v => v + S.truncField K N v)
          (S.headPt N (geomCoordinates b d s x))) atTop J := by
  let S := geomRamerSetting b d s hs
  let e := geomRamerEquiv b d s hs
  let T := geomRamerHomeo b hb d s hs
  let K := geomRamerK b hb d s hs hs1
  let Ki := geomRamerKinv b hb d s hs hs1
  obtain ⟨hT, hTi, hK, hKi⟩ := geomRamer_core_hypotheses b hb d s hs hs1
  obtain ⟨δ, hlocal, hunique, hmap, hpos, hint, hone, hconv⟩ :=
    S.ramer_general_analytic T K Ki hT hTi hK hKi
  let JG : S.E → ℝ := fun y => |det2 (S.hsDerivH K y)| *
    Real.exp (-δ (S.coordE y) - ‖K y‖ ^ 2 / 2)
  let J0 : GeomE b d s → ℝ := fun x => JG (e x)
  have hmp := geomRamer_gaussian b d s hs
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hJint : Integrable J0 (gamma b d s) :=
    (hmp.integrable_comp_emb hemb (g := JG)).2 hint
  have hJone : (∫ x, J0 x ∂gamma b d s) = 1 :=
    (hmp.integral_comp hemb JG).trans hone
  have hJmap : (gamma b d s).map (geomWeightedHomeo b hb d s).symm =
      (gamma b d s).withDensity (fun x => ENNReal.ofReal (J0 x)) := by
    apply Measure.ext
    intro A hA
    have hB : MeasurableSet (e.symm ⁻¹' A) := e.symm.continuous.measurable hA
    have hAB : A = e ⁻¹' (e.symm ⁻¹' A) := by ext x; simp
    generalize e.symm ⁻¹' A = B at hB hAB
    subst hAB
    have hpre : e ⁻¹' (T.symm ⁻¹' B) =
        (geomWeightedHomeo b hb d s).symm ⁻¹' (e ⁻¹' B) := by
      ext x
      change (e ((geomWeightedHomeo b hb d s).symm (e.symm (e x))) ∈ B) ↔ _
      rw [LinearIsometryEquiv.symm_apply_apply]
      rfl
    have hL : ((gamma b d s).map (geomWeightedHomeo b hb d s).symm) (e ⁻¹' B) =
        (S.γE.map T.symm) B := by
      rw [Measure.map_apply (geomWeightedHomeo b hb d s).symm.continuous.measurable hA,
        Measure.map_apply T.symm.continuous.measurable hB,
        ← hpre, hmp.measure_preimage_emb hemb]
    rw [hL, hmap, withDensity_apply _ hA, withDensity_apply _ hB]
    exact (hmp.setLIntegral_comp_preimage_emb hemb
      (fun y => ENNReal.ofReal (JG y)) B).symm
  have hcoord (x : GeomE b d s) : S.coordE (e x) = geomCoordinates b d s x := by
    funext n
    exact geomRamerEquiv_coord b d s hs x n
  have hreal (x : GeomE b d s) : S.R (geomCoordinates b d s x) = e x := by
    rw [← hcoord, S.realization_coordE]
  have hc : TendstoInMeasure (gamma b d s)
      (fun N x => finiteRamerDensity (fun v => v + S.truncField K N v)
        (S.headPt N (geomCoordinates b d s x))) atTop J0 := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv ε hε)
      (fun _ => zero_le) (fun N => ?_)
    have hle := Measure.le_map_apply (measurable_geomCoordinates b d s).aemeasurable
      (μ := gamma b d s) {z | ε ≤ edist
        (finiteRamerDensity (fun v => v + S.truncField K N v) (S.headPt N z)) (JG (S.R z))}
    rw [gamma_coordinates b d s hs] at hle
    simp only [Set.preimage_ofPred_eq, hreal] at hle
    simpa only [J0, JG, S, geomRamerSetting,
      RamerSetting.γ, RamerSetting.ofWeights] using hle
  let J := hJint.aestronglyMeasurable.mk J0
  have hm : Measurable J := hJint.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : J0 =ᵐ[gamma b d s] J := hJint.aestronglyMeasurable.ae_eq_mk
  refine ⟨J, hm, ?_, ?_, hJint.congr hae, ?_, ?_⟩
  · filter_upwards [hae] with x hx
    rw [← hx]
    exact hpos (e x)
  · rw [hJmap]
    exact withDensity_congr_ae (hae.fun_comp ENNReal.ofReal)
  · exact (integral_congr_ae hae).symm.trans hJone
  · exact TendstoInMeasure.congr (fun _ => ae_eq_refl _) hae hc

/-- The omitted CM energy of the actual nonlinear difference tends to zero.
This is the second scalar factor in the physical finite-density decomposition. -/
theorem geomRamer_tail_energy (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1)
    (x : GeomE b d s) :
    let S := geomRamerSetting b d s hs
    let y : ℕ → S.H := fun N => geomKCM b hb d s hs1 (geomProjection b d s N x)
    Tendsto (fun N : ℕ => ‖y N - ((S.cmTrunc N (y N) : S.head N) : S.H)‖ ^ 2 / 2)
      atTop (𝓝 0) := by
  let S := geomRamerSetting b d s hs
  let e := geomRamerEquiv b d s hs
  let K := geomRamerK b hb d s hs hs1
  have hK : Continuous K := (geomRamer_core_hypotheses b hb d s hs hs1).2.2.1.continuous
  have hx : Tendsto (fun N => e (geomProjection b d s N x)) atTop (𝓝 (e x)) :=
    (e.continuous.tendsto x).comp (geomProjection_tendsto b d s x)
  have h1 := (hK.tendsto (e x)).comp hx
  have h2 := S.tendsto_cmTrunc_comp K hK (fun N => e (geomProjection b d s N x)) (e x) hx
  have h3 := h1.sub h2
  rw [sub_self] at h3
  have h4 := (h3.norm.pow 2).div_const 2
  simpa only [Function.comp_apply, K, geomRamerK, e, LinearIsometryEquiv.symm_apply_apply,
    norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div] using h4

/-- G13 continuity and the genuine orthogonal cutoff give the first scalar
factor of the physical finite-density decomposition. -/
theorem geomRamer_remainder_factor (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : s < 3 / 4) (x : GeomE b d s) :
    Tendsto (fun N : ℕ => Real.exp (-geomRemainder b d.val
      (geomPhys b hb d s (geomProjection b d s N x)))) atTop
      (𝓝 (Real.exp (-geomRemainder b d.val (geomPhys b hb d s x)))) := by
  have h := ((continuous_geomRemainder_geomPhys b hb d s hs).tendsto x).comp
    (geomProjection_tendsto b d s x)
  exact (Real.continuous_exp.tendsto _).comp h.neg

end LiebLiniger.FixedPeriod.Conditional.Nls004
