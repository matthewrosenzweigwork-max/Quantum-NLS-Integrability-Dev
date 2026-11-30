import NlsGge.Measure.ComplexGaussian
import NlsGge.Measure.CountableGaussian
import NlsGge.Probability.FourierCameronMartin
import NlsGge.Sobolev.SourceEmbeddings
import NlsGge.Sobolev.PhysicalProjection
import NlsGge.Signed.GaussianJacobian
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! FP-06 item (a): exact physical-period transport machinery for the Gaussian Jacobian bridge (static2).
Gaussian scaling of `countableComplexGaussian` (reused from the unbuilt `Ramer/General/CameronMartinScaling.lean`, commit 5de1721e),
the carrier equivalence `x ↦ c x` between weighted real Hilbert spaces with weight comparison, and the abstract conjugation
transport of density / convergence in measure / `compressionAt` / `finiteDensity` along a linear homeomorphism.
`compressionAt`, `finiteDensity` are imported from `NlsGge.Signed.GaussianJacobian` (byte-identical to the probe). -/
set_option autoImplicit false
noncomputable section

section PTGauss
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace NlsGge.Signed.Periodic.PeriodTransport
open NlsGge.Measure

theorem componentVariance_div_sq (a l : ℝ) (ha : 0 < a) (hl : l ≠ 0) :
    componentVariance (a / l ^ 2) = NNReal.mk (l ^ 2) (sq_nonneg _) * componentVariance a := by
  have hl2 : 0 < l ^ 2 := by positivity
  apply NNReal.eq
  rw [componentVariance_coe _ (div_pos ha hl2), NNReal.coe_mul, componentVariance_coe a ha]
  simp only [NNReal.coe_mk]
  field_simp

theorem map_real_smul_complexGaussian (a : ℝ) (ha : 0 < a) (l : ℝ) (hl : l ≠ 0) :
    (complexGaussian a).map (fun z : ℂ => (l : ℂ) * z) = complexGaussian (a / l ^ 2) := by
  have hm : Measurable (fun x : ℝ => l * x) := by fun_prop
  have hmc : Measurable (fun z : ℂ => (l : ℂ) * z) := by fun_prop
  unfold complexGaussian
  rw [Measure.map_map hmc Complex.measurableEquivRealProd.symm.measurable]
  have hcomp : ((fun z : ℂ => (l : ℂ) * z) ∘ Complex.measurableEquivRealProd.symm) =
      Complex.measurableEquivRealProd.symm ∘ Prod.map (fun x : ℝ => l * x) (fun x : ℝ => l * x) := by
    funext p
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  rw [hcomp, ← Measure.map_map Complex.measurableEquivRealProd.symm.measurable (hm.prodMap hm),
    ← Measure.map_prod_map _ _ hm hm, gaussianReal_map_const_mul, mul_zero,
    ← componentVariance_div_sq a l ha hl]

/-- Diagonal real scaling of sequences. -/
def scaleSeq (l : ℤ → ℝ) (z : ℤ → ℂ) : ℤ → ℂ := fun n => (l n : ℂ) * z n

theorem measurable_scaleSeq (l : ℤ → ℝ) : Measurable (scaleSeq l) := by
  unfold scaleSeq; fun_prop

theorem map_scaleSeq_countableComplexGaussian (q q' l : ℤ → ℝ) (hq : ∀ n, 0 < q n)
    (hl : ∀ n, l n ≠ 0) (hqq : ∀ n, q' n = q n / l n ^ 2) :
    (countableComplexGaussian q).map (scaleSeq l) = countableComplexGaussian q' := by
  unfold countableComplexGaussian
  have h := Measure.infinitePi_map_pi (μ := fun n : ℤ => complexGaussian (q n))
    (f := fun n (z : ℂ) => (l n : ℂ) * z) (fun n => by fun_prop)
  change (Measure.infinitePi fun n : ℤ => complexGaussian (q n)).map
    (fun z n => (l n : ℂ) * z n) = _ at h
  unfold scaleSeq
  rw [h]
  congr 1
  funext n
  rw [map_real_smul_complexGaussian _ (hq n) _ (hl n), hqq n]


end NlsGge.Signed.Periodic.PeriodTransport

end PTGauss

section PTCarrier
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Signed.Periodic.PeriodTransport
open NlsGge.Probability NlsGge.Pilot

/-- `x ≤ c y` with positive `x,y,c` gives `y^{-s} ≤ c^s x^{-s}` for `s ≥ 0`. -/
theorem rpow_neg_le_of_le (x y c s : ℝ) (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hs : 0 ≤ s) (h : x ≤ c * y) :
    y ^ (-s) ≤ c ^ s * x ^ (-s) := by
  have h1 : y⁻¹ ≤ c * x⁻¹ := by
    have h0 := inv_anti₀ hx h
    rw [mul_inv] at h0
    calc y⁻¹ = c * (c⁻¹ * y⁻¹) := by field_simp
      _ ≤ c * x⁻¹ := by gcongr
  have h2 := Real.rpow_le_rpow (by positivity) h1 hs
  rw [Real.mul_rpow hc.le (by positivity), Real.inv_rpow hx.le, Real.inv_rpow hy.le] at h2
  rw [Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact h2

section Weights
variable (S S' : ℝ → ℝ) (L s : ℝ)

theorem freq_rel (hL : 0 < L) (n : ℤ) : cmPhysicalFrequency L n = cmPhysicalFrequency 1 n / L := by
  unfold cmPhysicalFrequency; field_simp

theorem weight_cmp_one (hL : 0 < L) (hs : 0 ≤ s) (hSpos : ∀ ξ, 0 < S ξ) (hS' : ∀ n : ℤ,
    L * S' (cmPhysicalFrequency 1 n) = S (cmPhysicalFrequency L n)) (n : ℤ) :
    cmPhysicalAmbientWeight S' 1 s n ≤ (L⁻¹ * (max 1 ((L⁻¹) ^ 2)) ^ s) * cmPhysicalAmbientWeight S L s n := by
  unfold cmPhysicalAmbientWeight
  set f1 := cmPhysicalFrequency 1 n with hf1
  have hfL : cmPhysicalFrequency L n = f1 / L := freq_rel L hL n
  have hS1 : S' f1 = L⁻¹ * S (cmPhysicalFrequency L n) := by
    rw [← hS' n, hf1]; field_simp
  rw [hS1, hfL]
  have hc : 0 < max 1 ((L⁻¹) ^ 2) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hx : 0 < 1 + (f1 / L) ^ 2 := by positivity
  have hy : 0 < 1 + f1 ^ 2 := by positivity
  have hmain := rpow_neg_le_of_le (1 + (f1 / L) ^ 2) (1 + f1 ^ 2) (max 1 ((L⁻¹) ^ 2)) s hx hy hc hs (by
    have h1 : (1 : ℝ) ≤ max 1 ((L⁻¹) ^ 2) := le_max_left _ _
    have h2 : (L⁻¹) ^ 2 ≤ max 1 ((L⁻¹) ^ 2) := le_max_right _ _
    have : (f1 / L) ^ 2 = (L⁻¹) ^ 2 * f1 ^ 2 := by rw [div_eq_inv_mul, mul_pow]
    rw [this]
    nlinarith [sq_nonneg f1, mul_le_mul_of_nonneg_right h2 (sq_nonneg f1)])
  have hSp := hSpos (f1 / L)
  have : S (f1 / L) = S (cmPhysicalFrequency L n) := by rw [hfL]
  calc L⁻¹ * S (f1 / L) * (1 + f1 ^ 2) ^ (-s)
      ≤ L⁻¹ * S (f1 / L) * ((max 1 ((L⁻¹) ^ 2)) ^ s * (1 + (f1 / L) ^ 2) ^ (-s)) := by
        gcongr
    _ = L⁻¹ * (max 1 ((L⁻¹) ^ 2)) ^ s * (S (f1 / L) * (1 + (f1 / L) ^ 2) ^ (-s)) := by ring

theorem weight_cmp_two (hL : 0 < L) (hs : 0 ≤ s) (hSpos : ∀ ξ, 0 < S ξ) (hS' : ∀ n : ℤ,
    L * S' (cmPhysicalFrequency 1 n) = S (cmPhysicalFrequency L n)) (n : ℤ) :
    cmPhysicalAmbientWeight S L s n ≤ (L * (max 1 (L ^ 2)) ^ s) * cmPhysicalAmbientWeight S' 1 s n := by
  unfold cmPhysicalAmbientWeight
  set f1 := cmPhysicalFrequency 1 n with hf1
  have hfL : cmPhysicalFrequency L n = f1 / L := freq_rel L hL n
  have hSp : 0 < S' f1 := by
    have := hSpos (cmPhysicalFrequency L n)
    rw [← hS' n] at this
    exact (mul_pos_iff_of_pos_left hL).1 this
  have hS1 : S (cmPhysicalFrequency L n) = L * S' f1 := (hS' n).symm
  rw [hS1, hfL]
  have hc : 0 < max 1 (L ^ 2) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hx : 0 < 1 + f1 ^ 2 := by positivity
  have hy : 0 < 1 + (f1 / L) ^ 2 := by positivity
  have hmain := rpow_neg_le_of_le (1 + f1 ^ 2) (1 + (f1 / L) ^ 2) (max 1 (L ^ 2)) s hx hy hc hs (by
    have h1 : (1 : ℝ) ≤ max 1 (L ^ 2) := le_max_left _ _
    have hL2 : 0 < L ^ 2 := by positivity
    have h2 : L ^ 2 ≤ max 1 (L ^ 2) := le_max_right _ _
    have : max 1 (L ^ 2) * (f1 / L) ^ 2 = (max 1 (L ^ 2) / L ^ 2) * f1 ^ 2 := by
      rw [div_pow]; ring
    have h3 : (1 : ℝ) ≤ max 1 (L ^ 2) / L ^ 2 := by rw [le_div_iff₀ hL2]; linarith
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg f1)])
  calc L * S' f1 * (1 + (f1 / L) ^ 2) ^ (-s)
      ≤ L * S' f1 * ((max 1 (L ^ 2)) ^ s * (1 + f1 ^ 2) ^ (-s)) := by gcongr
    _ = L * (max 1 (L ^ 2)) ^ s * (S' f1 * (1 + f1 ^ 2) ^ (-s)) := by ring

end Weights

section Generic
variable (w v : ℤ → ℝ) [Fact (∀ n, 0 < w n)] [Fact (∀ n, 0 < v n)] (c C1 C2 : ℝ) (hc : 0 < c)
  (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (h1 : ∀ n, v n ≤ C1 * w n) (h2 : ∀ n, w n ≤ C2 * v n)

/-- Constant coordinate scaling `x ↦ c x` composed with the identity-on-coordinates weight comparison `w → v`. -/
def scaleFwd : WeightedRealHilbert w →L[ℝ] WeightedRealHilbert v :=
  c • weightedRealComparisonContinuous w v C1 hC1 h1

def scaleBwd : WeightedRealHilbert v →L[ℝ] WeightedRealHilbert w :=
  c⁻¹ • weightedRealComparisonContinuous v w C2 hC2 h2

theorem scaleFwd_coord (x : WeightedRealHilbert w) (n : ℤ) :
    (show WeightedHilbert v from scaleFwd w v c C1 hC1 h1 x) n = (c : ℂ) * (show WeightedHilbert w from x) n := rfl

theorem scaleBwd_coord (y : WeightedRealHilbert v) (n : ℤ) :
    (show WeightedHilbert w from scaleBwd w v c C2 hC2 h2 y) n = ((c⁻¹ : ℝ) : ℂ) * (show WeightedHilbert v from y) n := rfl

theorem scaleBwd_scaleFwd (hc0 : c ≠ 0) (x : WeightedRealHilbert w) :
    scaleBwd w v c C2 hC2 h2 (scaleFwd w v c C1 hC1 h1 x) = x := by
  apply Subtype.ext
  funext n
  change ((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) * (show WeightedHilbert w from x) n) = (show WeightedHilbert w from x) n
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
  push_cast
  field_simp

theorem scaleFwd_scaleBwd (hc0 : c ≠ 0) (y : WeightedRealHilbert v) :
    scaleFwd w v c C1 hC1 h1 (scaleBwd w v c C2 hC2 h2 y) = y := by
  apply Subtype.ext
  funext n
  change (c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * (show WeightedHilbert v from y) n) = (show WeightedHilbert v from y) n
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
  push_cast
  field_simp

/-- The linear homeomorphism `x ↦ c x` between the two weighted real Hilbert carriers. -/
def scaleEquiv : WeightedRealHilbert w ≃L[ℝ] WeightedRealHilbert v :=
  ContinuousLinearEquiv.equivOfInverse (scaleFwd w v c C1 hC1 h1) (scaleBwd w v c C2 hC2 h2)
    (scaleBwd_scaleFwd w v c C1 C2 hC1 hC2 h1 h2 hc.ne') (scaleFwd_scaleBwd w v c C1 C2 hC1 hC2 h1 h2 hc.ne')

theorem scaleEquiv_apply (x : WeightedRealHilbert w) :
    scaleEquiv w v c C1 C2 hc hC1 hC2 h1 h2 x = scaleFwd w v c C1 hC1 h1 x := rfl

theorem scaleFwd_proj (m : Finset ℤ) (x : WeightedRealHilbert w) :
    scaleFwd w v c C1 hC1 h1 (weightedRealProjectionContinuous w m x) =
      weightedRealProjectionContinuous v m (scaleFwd w v c C1 hC1 h1 x) := by
  apply Subtype.ext
  funext n
  have e1 := scaleFwd_coord w v c C1 hC1 h1 (weightedRealProjectionContinuous w m x) n
  have e2 := weightedRealProjection_apply w m x n
  have e3 := weightedRealProjection_apply v m (scaleFwd w v c C1 hC1 h1 x) n
  have e4 := scaleFwd_coord w v c C1 hC1 h1 x n
  change (show WeightedHilbert v from scaleFwd w v c C1 hC1 h1 (weightedRealProjectionContinuous w m x)) n =
    (show WeightedHilbert v from weightedRealProjectionContinuous v m (scaleFwd w v c C1 hC1 h1 x)) n
  rw [e1, e2, e3, e4]
  split_ifs <;> simp

end Generic

end NlsGge.Signed.Periodic.PeriodTransport

end PTCarrier

section PTAbstract
open MeasureTheory Filter Topology
open scoped ENNReal



namespace NlsGge.Signed.Periodic.PeriodTransport
open NlsGge.Signed.Periodic.GaussianJacobianProbe

theorem withDensity_map_symm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y)
    (μ : Measure X) (g : Y → ℝ≥0∞) (hg : Measurable g) :
    ((μ.map e).withDensity g).map e.symm = μ.withDensity (g ∘ e) := by
  ext s hs
  rw [Measure.map_apply e.symm.measurable hs, withDensity_apply _ (e.symm.measurable hs), withDensity_apply _ hs,
    setLIntegral_map (e.symm.measurable hs) hg e.measurable]
  have : e ⁻¹' (e.symm ⁻¹' s) = s := by ext x; simp
  rw [this]
  rfl

section Abstract
variable {XL X1 : Type*} [NormedAddCommGroup XL] [InnerProductSpace ℝ XL] [MeasurableSpace XL] [BorelSpace XL]
  [NormedAddCommGroup X1] [InnerProductSpace ℝ X1] [MeasurableSpace X1] [BorelSpace X1]
  (Θ : XL ≃L[ℝ] X1)

/-- `T_L = Θ⁻¹ ∘ T₁ ∘ Θ` as a homeomorphism of `X_L`. -/
def conj (T1 : X1 ≃ₜ X1) : XL ≃ₜ XL := Θ.toHomeomorph.trans (T1.trans Θ.symm.toHomeomorph)

theorem conj_apply (T1 : X1 ≃ₜ X1) (x : XL) : conj Θ T1 x = Θ.symm (T1 (Θ x)) := rfl

theorem conj_symm_apply (T1 : X1 ≃ₜ X1) (x : XL) : (conj Θ T1).symm x = Θ.symm (T1.symm (Θ x)) := rfl

theorem Θ_conj (T1 : X1 ≃ₜ X1) (x : XL) : Θ (conj Θ T1 x) = T1 (Θ x) := by
  rw [conj_apply]; exact Θ.apply_symm_apply _

/-- The measurable equivalence underlying `Θ`. -/
def thetaME : XL ≃ᵐ X1 := Θ.toHomeomorph.toMeasurableEquiv

theorem thetaME_apply (x : XL) : thetaME Θ x = Θ x := rfl

theorem transport_density (Γ : Measure XL) (T1 : X1 ≃ₜ X1) (J : X1 → ℝ) (F1 : ℕ → X1 → ℝ)
    (hmap : (Γ.map Θ).map T1.symm = (Γ.map Θ).withDensity (fun y => ENNReal.ofReal (J y)))
    (hpos : ∀ᵐ y ∂(Γ.map Θ), 0 < J y) (hint : Integrable J (Γ.map Θ))
    (hI : ∫ y, J y ∂(Γ.map Θ) = 1)
    (hconv : TendstoInMeasure (Γ.map Θ) F1 atTop J) :
    ∃ J' : XL → ℝ, Measurable J' ∧
      Γ.map (conj Θ T1).symm = Γ.withDensity (fun x => ENNReal.ofReal (J' x)) ∧
      (∀ᵐ x ∂Γ, 0 < J' x) ∧ Integrable J' Γ ∧ (∫ x, J' x ∂Γ) = 1 ∧
      TendstoInMeasure Γ (fun N x => F1 N (Θ x)) atTop J' := by
  have hΘm : Measurable Θ := Θ.continuous.measurable
  have hΘsm : Measurable Θ.symm := Θ.symm.continuous.measurable
  have hae : AEMeasurable J (Γ.map Θ) := hint.aemeasurable
  set Jm : X1 → ℝ := hae.mk J with hJm
  have hJmm : Measurable Jm := hae.measurable_mk
  have hJe : J =ᵐ[Γ.map Θ] Jm := hae.ae_eq_mk
  have hmap' : (Γ.map Θ).map T1.symm = (Γ.map Θ).withDensity (fun y => ENNReal.ofReal (Jm y)) := by
    rw [hmap]
    exact withDensity_congr_ae (hJe.mono fun y hy => by simp only [hy])
  refine ⟨fun x => Jm (Θ x), hJmm.comp hΘm, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Γ.map (conj Θ T1).symm = ((Γ.map Θ).map T1.symm).map Θ.symm := by
      rw [Measure.map_map T1.symm.continuous.measurable hΘm, Measure.map_map hΘsm
        (T1.symm.continuous.measurable.comp hΘm)]
      rfl
    rw [h1, hmap']
    exact withDensity_map_symm (thetaME Θ) Γ _ (ENNReal.measurable_ofReal.comp hJmm)
  · have : ∀ᵐ y ∂(Γ.map Θ), 0 < Jm y := by
      filter_upwards [hpos, hJe] with y h1 h2
      rw [← h2]; exact h1
    exact ae_of_ae_map hΘm.aemeasurable this
  · exact ((integrable_map_equiv (thetaME Θ) Jm).1 (hint.congr hJe))
  · have : ∫ y, Jm y ∂(Γ.map Θ) = ∫ x, Jm (Θ x) ∂Γ := integral_map_equiv (thetaME Θ) Jm
    rw [← integral_congr_ae hJe, hI] at this
    exact this.symm
  · intro ε hε
    have h2 : TendstoInMeasure (Γ.map Θ) F1 atTop Jm :=
      TendstoInMeasure.congr' (Eventually.of_forall fun _ => EventuallyEq.refl _ _) hJe hconv
    refine (h2 ε hε).congr fun N => ?_
    exact MeasurableEquiv.map_apply (thetaME Θ) _

theorem fderiv_conj (T1 : X1 ≃ₜ X1) (y r : XL) :
    Θ (fderiv ℝ (conj Θ T1) y r) = fderiv ℝ T1 (Θ y) (Θ r) := by
  have hfun : (⇑(conj Θ T1) : XL → XL) = Θ.symm ∘ (T1 ∘ Θ) := rfl
  rw [hfun, Θ.symm.comp_fderiv, Θ.comp_right_fderiv]
  simp

variable (T1 : X1 ≃ₜ X1) (PL : ℕ → XL →L[ℝ] XL) (P1 : ℕ → X1 →L[ℝ] X1)
  (hP : ∀ N x, Θ (PL N x) = P1 N (Θ x))

include hP in
theorem det_compression_conj (N : ℕ) (x : XL) :
    LinearMap.det (compressionAt (⇑(conj Θ T1)) (PL N) x) = LinearMap.det (compressionAt (⇑T1) (P1 N) (Θ x)) := by
  set R := LinearMap.range (PL N).toLinearMap with hR
  set R1 := LinearMap.range (P1 N).toLinearMap with hR1
  have hmap : R.map (Θ.toLinearEquiv : XL →ₗ[ℝ] X1) = R1 := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, rfl⟩ := hy
      exact ⟨Θ w, by simp [hP]⟩
    · rintro ⟨w, rfl⟩
      refine ⟨PL N (Θ.symm w), ⟨Θ.symm w, rfl⟩, ?_⟩
      simp [hP]
  let φ : R ≃ₗ[ℝ] R1 := LinearEquiv.ofSubmodules Θ.toLinearEquiv R R1 hmap
  have hφ : ∀ r : R, ((φ r : R1) : X1) = Θ (r : XL) := fun r => rfl
  have key : compressionAt (⇑T1) (P1 N) (Θ x) =
      (φ : R →ₗ[ℝ] R1) ∘ₗ compressionAt (⇑(conj Θ T1)) (PL N) x ∘ₗ (φ.symm : R1 →ₗ[ℝ] R) := by
    apply LinearMap.ext
    intro r1
    apply Subtype.ext
    set r : R := φ.symm r1 with hr
    have hr1 : (r1 : X1) = Θ (r : XL) := by
      have h1 : ((φ (φ.symm r1) : R1) : X1) = (r1 : X1) := by rw [φ.apply_symm_apply]
      exact h1.symm.trans (hφ _)
    change P1 N (fderiv ℝ T1 (P1 N (Θ x)) (r1 : X1)) =
      Θ (PL N (fderiv ℝ (conj Θ T1) (PL N x) (r : XL)))
    rw [hP, fderiv_conj, hr1, hP]
  rw [key, LinearMap.det_conj]

include hP in
theorem finiteDensity_conj (qL q1 : ℤ → ℝ) (L : ℝ) (hLq : ∀ n, qL n = L * q1 n) (hL : 0 < L)
    (cL : XL → ℤ → ℂ) (c1 : X1 → ℤ → ℂ)
    (hc : ∀ x n, c1 (Θ x) n = (Real.sqrt L : ℂ) * cL x n) (N : ℕ) (x : XL) :
    finiteDensity qL cL (⇑(conj Θ T1)) PL N x = finiteDensity q1 c1 (⇑T1) P1 N (Θ x) := by
  have hterm : ∀ (y : XL) (n : ℤ), qL n * ‖cL y n‖ ^ 2 = q1 n * ‖c1 (Θ y) n‖ ^ 2 := by
    intro y n
    rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L), mul_pow,
      Real.sq_sqrt hL.le, hLq n]
    ring
  have hTP : ∀ y : XL, Θ (PL N (conj Θ T1 (PL N y))) = P1 N (T1 (P1 N (Θ y))) := fun y => by
    rw [hP, Θ_conj, hP]
  have hs1 : ∑ n ∈ NlsGge.Pilot.symmetricModes N, qL n * ‖cL (PL N (conj Θ T1 (PL N x))) n‖ ^ 2 =
      ∑ n ∈ NlsGge.Pilot.symmetricModes N, q1 n * ‖c1 (P1 N (T1 (P1 N (Θ x)))) n‖ ^ 2 :=
    Finset.sum_congr rfl fun n _ => by rw [hterm, hTP]
  have hs2 : ∑ n ∈ NlsGge.Pilot.symmetricModes N, qL n * ‖cL (PL N x) n‖ ^ 2 =
      ∑ n ∈ NlsGge.Pilot.symmetricModes N, q1 n * ‖c1 (P1 N (Θ x)) n‖ ^ 2 :=
    Finset.sum_congr rfl fun n _ => by rw [hterm, hP]
  unfold finiteDensity
  rw [det_compression_conj Θ T1 PL P1 hP N x]
  change _ * Real.exp (-(∑ n ∈ NlsGge.Pilot.symmetricModes N, qL n * ‖cL (PL N (conj Θ T1 (PL N x))) n‖ ^ 2) +
      ∑ n ∈ NlsGge.Pilot.symmetricModes N, qL n * ‖cL (PL N x) n‖ ^ 2) = _
  rw [hs1, hs2]

end Abstract


end NlsGge.Signed.Periodic.PeriodTransport

end PTAbstract

