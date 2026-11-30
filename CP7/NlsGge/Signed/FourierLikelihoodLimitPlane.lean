import NlsGge.Signed.FiniteGapLimit
import NlsGge.Signed.FP12PartitionBare
import NlsGge.Signed.FourierPartialChargeSummability
import NlsGge.Signed.EnsembleTransportMain

/-! ===== FP-06 (hard-chain2), part B: the finite Fourier ensembles of FP-06 against the common Gaussian `Γ`.

All objects are the FP-06 rev3 literals as copied verbatim into `FixedChargeRoot.CP7FP06Probe`
(`FourierEnergySummable`, `fourierPartition`, `fourierCoordinateMeasure`, `fourierRelNorm`, `fourierLikelihood`).

* `fourier_energy_summable`, `fourier_guard`: the domain witness and `0 < Z^F_{S,L,N} < ⊤`, from the proved FP-02
  `full_energy_partitions` (clause (c), `P = 0`) by the measure-preserving relabelling `Fin (2N+1) ≃ [-N,N]`.
* `likelihood_coords`: the lifted likelihood `f_{S;S,L,N}(coeff x)` depends only on the coordinates `|n| ≤ N`.
* `relNorm_eq_integral`: `f_{S;S,L,N}∘coeff ∈ L¹(Γ)` and `Z^F_{S;S,L,N} = ∫ f_{S;S,L,N}∘coeff dΓ`
  (source DEF-RELATIVE-NORMALIZERS: "Thus Z^F = ∫ f dγ^F"); this is proved here, not assumed.
* `coordMeasure_integral`: `∫ h dν_N = (Z^F_{S;S,L,N})⁻¹ ∫ h(x_{≤N}) f_{S;S,L,N}(x) dΓ(x)`.
* `law_integral`: the same through any coefficient-characterized embedding `e_N`, in the form
  `∫ G d(e_N)_#ν_N = (Z^F_{S;S,L,N})⁻¹ ∫ G(P_N x) f_{S;S,L,N}(coeff x) dΓ(x)`.
The finite-plane laws `ν_N` and the lifted likelihoods are kept distinct: only integrals of functions of the
first `2N+1` coordinates are identified. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FP06HC
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.Probability NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FiniteGap NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe

section Plane
variable {p b : ℝ} {σ : ℕ → ℝ}

theorem fourier_energy_summable (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (N : ℕ) : FourierEnergySummable σ L N := fun _ =>
  charge_series_summable p b hp hb σ hσ L hL N _

/-- `Z^F_{S,L,N}` equals FP-02's raw canonical integral (relabelling `Fin (2N+1) ≃ [-N,N]`). -/
theorem fourierPartition_eq_raw (L : ℝ) (N : ℕ) (hE : FourierEnergySummable σ L N) (β : ℕ → ℝ)
    (hβ : ∀ j, β j = σ j) (hE0 : CP7PhysicalPeriodProbe.EnergySummable β L N) :
    fourierPartition σ L N hE = CP7PhysicalPeriodProbe.rawCanonical β L N hE0 := by
  have h := (CP7FP01Probe.measurePreserving_planeToCoords N).lintegral_comp_emb
    (CP7FP01Probe.planeToCoords N).measurableEmbedding
    (fun w : CP7FP01Probe.FourierCoordinates N => ENNReal.ofReal (Real.exp
      (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
        (fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w))))))
  unfold fourierPartition CP7PhysicalPeriodProbe.rawCanonical
  refine Eq.trans h.symm ?_
  refine lintegral_congr fun z => ?_
  simp only [NlsGge.Signed.chargeEnergy, fourierPartial_extZero_planeToCoords, hβ]

/-- `0 < Z^F_{S,L,N} < ⊤` (FP-02 clause (c) with `P = 0`, relabelled). -/
theorem fourier_guard (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    ∃ hE : FourierEnergySummable σ L N, 0 < fourierPartition σ L N hE ∧ fourierPartition σ L N hE < ⊤ := by
  have h := full_energy_partitions p b hp hb σ hσ 0 L hL
  dsimp only at h
  obtain ⟨-, -, -, -, hc, -, -⟩ := h
  obtain ⟨hE0, h1, h2⟩ := hc N
  have hβ : ∀ j, (fun j => σ j + (0 : ℕ →₀ ℝ) j) j = σ j := fun j => by simp
  have hE := fourier_energy_summable hp hb hσ L hL N
  refine ⟨hE, ?_, ?_⟩
  · rw [fourierPartition_eq_raw L N hE _ hβ hE0]; exact h1
  · rw [fourierPartition_eq_raw L N hE _ hβ hE0]; exact h2

end Plane

section Gauss
variable {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

/-- the likelihood as a function of the first `2N+1` coordinates -/
def planeLik (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (ζ : (symmetricModes N) → ℂ) : ℝ :=
  fourierLikelihood σ L N (extZeroFun (symmetricModes N) ζ)

theorem likelihood_coords (L s : ℝ) (N : ℕ) (x : GaussianHilbert (evenSeries σ) L s) :
    fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x) =
      planeLik σ L N (activeCoords L s (symmetricModes N) x) := by
  unfold planeLik fourierLikelihood
  have h1 : extZeroFun (symmetricModes N) (activeCoords L s (symmetricModes N) x) =
      extZeroFun (symmetricModes N) ((symmetricModes N).restrict (cmPhysicalCoefficients (evenSeries σ) L s x)) :=
    rfl
  rw [h1, fourierPartial_extZero_restrict]
  congr 2
  refine Finset.sum_congr rfl fun n hn => ?_
  unfold extZeroFun
  rw [dite_cond_eq_true (eq_true hn)]
  rfl

theorem measurable_extZero_apply (Λ : Finset ℤ) (n : ℤ) : Measurable (fun ζ : Λ → ℂ => extZeroFun Λ ζ n) := by
  unfold extZeroFun
  split_ifs with h
  · exact measurable_pi_apply _
  · exact measurable_const

theorem measurable_planeEnergy_coords (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Measurable (fun ζ : (symmetricModes N) → ℂ => NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
      (fourierPartial L N (extZeroFun (symmetricModes N) ζ)))) :=
  measurable_energy_coords σ L hL N

theorem measurable_planeLik (L : ℝ) (hL : 0 < L) (N : ℕ) : Measurable (planeLik σ L N) := by
  unfold planeLik fourierLikelihood
  refine Real.measurable_exp.comp ((measurable_planeEnergy_coords L hL N).neg.add ?_)
  exact Finset.measurable_sum _ fun n _ => measurable_const.mul
    ((measurable_extZero_apply _ n).norm.pow_const 2)

/-- quadratic part in coordinates -/
theorem quad_coords (L : ℝ) (N : ℕ) (ζ : (symmetricModes N) → ℂ) :
    ∑ n ∈ symmetricModes N, evenSeries σ (2 * Real.pi * n / L) * ‖extZeroFun (symmetricModes N) ζ n‖ ^ 2 =
      ∑ i : (symmetricModes N), evenSeries σ (2 * Real.pi * (i : ℤ) / L) * ‖ζ i‖ ^ 2 := by
  rw [← Finset.sum_coe_sort (symmetricModes N)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold extZeroFun
  rw [dite_cond_eq_true (eq_true i.2)]

/-- the Gaussian density times the likelihood is `C e^{-E}` -/
theorem pdf_mul_planeLik (L : ℝ) (N : ℕ) (ζ : (symmetricModes N) → ℂ) :
    (∏ i : (symmetricModes N), (evenSeries σ (2 * Real.pi * (i : ℤ) / L) / Real.pi) *
        Real.exp (-evenSeries σ (2 * Real.pi * (i : ℤ) / L) * ‖ζ i‖ ^ 2)) * planeLik σ L N ζ =
      (∏ i : (symmetricModes N), evenSeries σ (2 * Real.pi * (i : ℤ) / L) / Real.pi) *
        Real.exp (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
          (fourierPartial L N (extZeroFun (symmetricModes N) ζ)))) := by
  unfold planeLik fourierLikelihood
  rw [quad_coords, Finset.prod_mul_distrib, ← Real.exp_sum, mul_assoc, ← Real.exp_add]
  congr 2
  have : ∑ i : (symmetricModes N), -evenSeries σ (2 * Real.pi * (i : ℤ) / L) * ‖ζ i‖ ^ 2 =
      -∑ i : (symmetricModes N), evenSeries σ (2 * Real.pi * (i : ℤ) / L) * ‖ζ i‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  ring

/-- `Z^F_{S;S,L,N} = Z^F_{S,L,N}.toReal * ∏ (S(ξ_n)/π)` -/
theorem relNorm_eq_mul (L : ℝ) (N : ℕ) (hE : FourierEnergySummable σ L N) :
    fourierRelNorm σ L N hE = (fourierPartition σ L N hE).toReal *
      ∏ i : (symmetricModes N), evenSeries σ (2 * Real.pi * (i : ℤ) / L) / Real.pi := by
  unfold fourierRelNorm
  have hP : ∏ n ∈ symmetricModes N, (Real.pi / evenSeries σ (2 * Real.pi * n / L)) =
      ∏ i : (symmetricModes N), Real.pi / evenSeries σ (2 * Real.pi * (i : ℤ) / L) :=
    (Finset.prod_coe_sort (symmetricModes N) (fun n => Real.pi / evenSeries σ (2 * Real.pi * n / L))).symm
  have hC : ∏ i : (symmetricModes N), evenSeries σ (2 * Real.pi * (i : ℤ) / L) / Real.pi =
      (∏ i : (symmetricModes N), Real.pi / evenSeries σ (2 * Real.pi * (i : ℤ) / L))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => (inv_div _ _).symm
  rw [hP, hC, div_eq_mul_inv]

/-- Change of variables to the plane: for every measurable `h` on the plane,
`∫ h(x_{≤N}) f_N(coeff x) dΓ = C ∫ e^{-E(ζ)} h(ζ) dζ` with `C = ∏ S(ξ_n)/π`. -/
theorem integral_coords (L : ℝ) (hL : 0 < L) (s : ℝ) (N : ℕ)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (h : (symmetricModes N → ℂ) → ℝ) (hhm : Measurable h) :
    ∫ x, h (activeCoords L s (symmetricModes N) x) *
        fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x) ∂Γ =
      (∏ i : (symmetricModes N), evenSeries σ (2 * Real.pi * (i : ℤ) / L) / Real.pi) *
        ∫ ζ, Real.exp (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
          (fourierPartial L N (extZeroFun (symmetricModes N) ζ)))) * h ζ := by
  set a : (symmetricModes N) → ℝ := fun i => evenSeries σ (2 * Real.pi * (i : ℤ) / L) with ha
  have hapos : ∀ i, 0 < a i := fun i => (Fact.out : ∀ ξ : ℝ, 0 < evenSeries σ ξ) _
  have hmap := activeCoords_map (σ := σ) L s (symmetricModes N) Γ hΓm
  have hmeasA := measurable_activeCoords (σ := σ) L s (symmetricModes N)
  set pdf : ((symmetricModes N) → ℂ) → ℝ := fun ζ => ∏ i : (symmetricModes N), (a i / Real.pi) * Real.exp (-a i * ‖ζ i‖ ^ 2) with hpdf
  have hden : NlsGge.Measure.finiteComplexGaussian a =
      (volume : Measure ((symmetricModes N) → ℂ)).withDensity (fun ζ => ENNReal.ofReal (pdf ζ)) :=
    NlsGge.Measure.finiteComplexGaussian_density a hapos
  have hpdfm : Measurable pdf := NlsGge.Measure.measurable_finiteGaussianPDF a
  have hpdfnn : ∀ ζ, 0 ≤ pdf ζ := fun ζ => Finset.prod_nonneg fun i _ =>
    mul_nonneg (div_nonneg (hapos i).le Real.pi_pos.le) (Real.exp_pos _).le
  have hdens : Measurable (fun ζ : (symmetricModes N) → ℂ => ENNReal.ofReal (pdf ζ)) :=
    ENNReal.measurable_ofReal.comp hpdfm
  have hsm : ∀ ζ, (ENNReal.ofReal (pdf ζ)).toReal = pdf ζ := fun ζ => ENNReal.toReal_ofReal (hpdfnn ζ)
  have hgm := measurable_planeLik (σ := σ) L hL N
  have hcong : (fun x => h (activeCoords L s (symmetricModes N) x) *
      fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x)) =
      (fun ζ => h ζ * planeLik σ L N ζ) ∘ activeCoords L s (symmetricModes N) := by
    funext x; simp only [Function.comp, likelihood_coords]
  rw [hcong]
  show ∫ x, (fun ζ => h ζ * planeLik σ L N ζ) (activeCoords (σ := σ) L s (symmetricModes N) x) ∂Γ = _
  have hm : AEStronglyMeasurable (fun ζ => h ζ * planeLik σ L N ζ) (Measure.map (activeCoords (σ := σ) L s (symmetricModes N)) Γ) :=
    (hhm.mul hgm).aestronglyMeasurable
  rw [← integral_map (f := fun ζ => h ζ * planeLik σ L N ζ) hmeasA.aemeasurable hm, hmap, hden,
    integral_withDensity_eq_integral_toReal_smul hdens (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [hsm, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext ζ
  have := pdf_mul_planeLik (σ := σ) L N ζ
  simp only [hpdf, ha] at this ⊢
  linear_combination (h ζ) * this

theorem measurable_expE (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Measurable (fun ζ : (symmetricModes N) → ℂ => Real.exp (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
      (fourierPartial L N (extZeroFun (symmetricModes N) ζ))))) :=
  Real.measurable_exp.comp (measurable_planeEnergy_coords L hL N).neg

theorem integrable_expE (L : ℝ) (hL : 0 < L) (N : ℕ) (hE : FourierEnergySummable σ L N)
    (hfin : fourierPartition σ L N hE < ⊤) :
    Integrable (fun ζ : (symmetricModes N) → ℂ => Real.exp (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
      (fourierPartial L N (extZeroFun (symmetricModes N) ζ))))) := by
  refine ⟨(measurable_expE L hL N).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ζ => (Real.exp_pos _).le)]
  exact hfin

/-- `f_N∘coeff ∈ L¹(Γ)` and `Z^F_{S;S,L,N} = ∫ f_N∘coeff dΓ` (integrability established first). -/
theorem relNorm_eq_integral (L : ℝ) (hL : 0 < L) (s : ℝ) (N : ℕ)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (hE : FourierEnergySummable σ L N) (hfin : fourierPartition σ L N hE < ⊤) :
    Integrable (fun x => fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x)) Γ ∧
      fourierRelNorm σ L N hE = ∫ x, fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x) ∂Γ := by
  set a : (symmetricModes N) → ℝ := fun i => evenSeries σ (2 * Real.pi * (i : ℤ) / L) with ha
  have hapos : ∀ i, 0 < a i := fun i => (Fact.out : ∀ ξ : ℝ, 0 < evenSeries σ ξ) _
  have hmap := activeCoords_map (σ := σ) L s (symmetricModes N) Γ hΓm
  have hmeasA := measurable_activeCoords (σ := σ) L s (symmetricModes N)
  set pdf : ((symmetricModes N) → ℂ) → ℝ := fun ζ => ∏ i : (symmetricModes N), (a i / Real.pi) * Real.exp (-a i * ‖ζ i‖ ^ 2) with hpdf
  have hden : NlsGge.Measure.finiteComplexGaussian a =
      (volume : Measure ((symmetricModes N) → ℂ)).withDensity (fun ζ => ENNReal.ofReal (pdf ζ)) :=
    NlsGge.Measure.finiteComplexGaussian_density a hapos
  have hpdfm : Measurable pdf := NlsGge.Measure.measurable_finiteGaussianPDF a
  have hpdfnn : ∀ ζ, 0 ≤ pdf ζ := fun ζ => Finset.prod_nonneg fun i _ =>
    mul_nonneg (div_nonneg (hapos i).le Real.pi_pos.le) (Real.exp_pos _).le
  have hdens : Measurable (fun ζ : (symmetricModes N) → ℂ => ENNReal.ofReal (pdf ζ)) :=
    ENNReal.measurable_ofReal.comp hpdfm
  have hsm : ∀ ζ, (ENNReal.ofReal (pdf ζ)).toReal = pdf ζ := fun ζ => ENNReal.toReal_ofReal (hpdfnn ζ)
  have hgm := measurable_planeLik (σ := σ) L hL N
  have hcong : (fun x => fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x)) =
      planeLik σ L N ∘ activeCoords L s (symmetricModes N) := by
    funext x; simp only [Function.comp, likelihood_coords]
  have hint1 : Integrable (planeLik σ L N) (Measure.map (activeCoords (σ := σ) L s (symmetricModes N)) Γ) := by
    rw [hmap, hden, integrable_withDensity_iff hdens (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [hsm]
    have heq : (fun ζ => planeLik σ L N ζ * pdf ζ) = fun ζ => (∏ i : (symmetricModes N), a i / Real.pi) *
        Real.exp (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
          (fourierPartial L N (extZeroFun (symmetricModes N) ζ)))) := by
      funext ζ
      rw [mul_comm]
      exact pdf_mul_planeLik (σ := σ) L N ζ
    rw [heq]
    exact (integrable_expE L hL N hE hfin).const_mul _
  refine ⟨?_, ?_⟩
  · rw [hcong]
    exact (integrable_map_measure hgm.aestronglyMeasurable hmeasA.aemeasurable).mp hint1
  · have hI := integral_coords (σ := σ) L hL s N Γ hΓm (fun _ => (1 : ℝ)) measurable_const
    simp only [one_mul, mul_one] at hI
    rw [hI, relNorm_eq_mul, mul_comm]
    congr 1
    unfold fourierPartition
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ζ => (Real.exp_pos _).le)
      (measurable_expE L hL N).aestronglyMeasurable]

/-- `∫ h dν_N = (Z^F_{S;S,L,N})⁻¹ ∫ h(x_{≤N}) f_N(coeff x) dΓ` for every measurable `h`. -/
theorem coordMeasure_integral (L : ℝ) (hL : 0 < L) (s : ℝ) (N : ℕ)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (hE : FourierEnergySummable σ L N) (hpos : 0 < fourierPartition σ L N hE)
    (hfin : fourierPartition σ L N hE < ⊤)
    (h : (symmetricModes N → ℂ) → ℝ) (hhm : Measurable h) :
    ∫ ζ, h ζ ∂(fourierCoordinateMeasure σ L N hE hpos hfin) =
      (fourierRelNorm σ L N hE)⁻¹ * ∫ x, h (activeCoords L s (symmetricModes N) x) *
        fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x) ∂Γ := by
  have hapos : ∀ i : (symmetricModes N), 0 < evenSeries σ (2 * Real.pi * (i : ℤ) / L) / Real.pi :=
    fun i => div_pos ((Fact.out : ∀ ξ : ℝ, 0 < evenSeries σ ξ) _) Real.pi_pos
  have hCpos : 0 < ∏ i : (symmetricModes N), evenSeries σ (2 * Real.pi * (i : ℤ) / L) / Real.pi :=
    Finset.prod_pos fun i _ => hapos i
  have hdm : Measurable (fun ζ : (symmetricModes N) → ℂ => ENNReal.ofReal (Real.exp
      (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
        (fourierPartial L N (extZeroFun (symmetricModes N) ζ)))))) :=
    ENNReal.measurable_ofReal.comp (measurable_expE L hL N)
  have hL1 : ∫ ζ, h ζ ∂(fourierCoordinateMeasure σ L N hE hpos hfin) =
      ((fourierPartition σ L N hE)⁻¹).toReal * ∫ ζ, Real.exp (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
          (fourierPartial L N (extZeroFun (symmetricModes N) ζ)))) * h ζ := by
    unfold fourierCoordinateMeasure
    rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hdm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), smul_eq_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hZr : 0 < (fourierPartition σ L N hE).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [hL1, integral_coords L hL s N Γ hΓm h hhm, relNorm_eq_mul, ENNReal.toReal_inv]
  field_simp

/-- the Fourier law through a coefficient-characterized embedding, against a measurable test on `H` -/
theorem law_integral (L : ℝ) (hL : 0 < L) (s : ℝ) (N : ℕ)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (hE : FourierEnergySummable σ L N) (hpos : 0 < fourierPartition σ L N hE)
    (hfin : fourierPartition σ L N hE < ⊤)
    (e : ((symmetricModes N) → ℂ) → GaussianHilbert (evenSeries σ) L s)
    (he : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (e z) n = extZeroFun (symmetricModes N) z n)
    (G : GaussianHilbert (evenSeries σ) L s → ℝ) (hGm : Measurable G) :
    ∫ x, G x ∂(Measure.map e (fourierCoordinateMeasure σ L N hE hpos hfin)) =
      (fourierRelNorm σ L N hE)⁻¹ * ∫ x, G (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x) *
        fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x) ∂Γ := by
  have hem := FP04HC.measurable_embed (σ := σ) L s (symmetricModes N) e he
  rw [integral_map hem.aemeasurable hGm.aestronglyMeasurable,
    coordMeasure_integral L hL s N Γ hΓm hE hpos hfin (fun ζ => G (e ζ)) (hGm.comp hem)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [FP04HC.embed_activeCoords (σ := σ) L s (symmetricModes N) e he x]

end Gauss

end NlsGge.Signed.Periodic.FP06HC

