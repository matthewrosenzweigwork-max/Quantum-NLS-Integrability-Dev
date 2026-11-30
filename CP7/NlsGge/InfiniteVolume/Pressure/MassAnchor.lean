import NlsGge.InfiniteVolume.Pressure.MassAnchorFP13Conditional
import NlsGge.Signed.FourierPartitionBoundSchurFinal

/-!
# Source scalar and representative independence for DEF-MASS-ANCHOR

The scalar is the absolutely convergent full differential-polynomial remainder
series on the same smooth field. No pressure definition is installed here.
Exponential integrability remains explicitly conditional on the whole FP-13.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP09Probe
open scoped ENNReal

namespace NlsGge.Pressure.MassAnchorConditional

/-- A weighted representative gives precisely the source remainder, on the
same smooth function, for every charge index including zero. -/
theorem remainder_on_eq_source {p b L : ℝ} (hp : 0 < p) (hb : 0 < b)
    {ρ : ℕ → ℝ} (hρ : IsConvexReference p b ρ) (s : ℝ) (hL : 0 < L)
    (c : WeightedCircle (convexSobolevWeight hp hρ s) L)
    (u : SmoothPeriodic L) (hc : smoothFromCoefficients hp hb hρ s hL c = u)
    (j : ℕ) :
    remainderOn (convexSobolevWeight hp hρ s) L j c = scalarRemainder j L u.val.toFun := by
  subst u
  rfl

/-- Absolute convergence and the entire scalar series transfer to the same
smooth field. The auxiliary support reference ρ need not equal σ. -/
theorem scalar_on_eq_source {p b L : ℝ} (hp : 0 < p) (hb : 0 < b)
    {ρ : ℕ → ℝ} (hρ : IsConvexReference p b ρ) (s : ℝ) (hL : 0 < L)
    (σ : ℕ → ℝ)
    (hV : ∀ c : WeightedCircle (convexSobolevWeight hp hρ s) L,
      Summable (fun j => |σ j * remainderOn (convexSobolevWeight hp hρ s) L j c|))
    (c : WeightedCircle (convexSobolevWeight hp hρ s) L)
    (u : SmoothPeriodic L) (hc : smoothFromCoefficients hp hb hρ s hL c = u) :
    Summable (fun j => |σ j * scalarRemainder j L u.val.toFun|) ∧
    scalarOnDomain (convexSobolevWeight hp hρ s) L σ hV c =
      ∑' j, σ j * scalarRemainder j L u.val.toFun := by
  have hr := remainder_on_eq_source hp hb hρ s hL c u hc
  refine ⟨(hV c).congr (fun j => by rw [hr j]), ?_⟩
  exact tsum_congr (fun j => congrArg (σ j * ·) (hr j))

/-- Every admissible exponential version equals the literal source expression
a.e.; this simultaneously proves absolute scalar convergence there. -/
theorem representative_eq_source_ae {p b L : ℝ} (hp : 0 < p) (hb : 0 < b)
    {ρ : ℕ → ℝ} (hρ : IsConvexReference p b ρ) (s : ℝ) (hL : 0 < L)
    (σ : ℕ → ℝ)
    (hV : ∀ c : WeightedCircle (convexSobolevWeight hp hρ s) L,
      Summable (fun j => |σ j * remainderOn (convexSobolevWeight hp hρ s) L j c|))
    (γ : Measure (SmoothPeriodic L)) (f : SmoothPeriodic L → ℝ)
    (hf : ∀ᵐ u ∂γ, ∃ c : WeightedCircle (convexSobolevWeight hp hρ s) L,
      smoothFromCoefficients hp hb hρ s hL c = u ∧
      f u = Real.exp (-scalarOnDomain (convexSobolevWeight hp hρ s) L σ hV c)) :
    (∀ᵐ u ∂γ, Summable (fun j => |σ j * scalarRemainder j L u.val.toFun|)) ∧
    f =ᵐ[γ] (fun u => Real.exp (-(∑' j, σ j * scalarRemainder j L u.val.toFun))) := by
  constructor
  · filter_upwards [hf] with u hu
    obtain ⟨c, hc, _⟩ := hu
    exact (scalar_on_eq_source hp hb hρ s hL σ hV c u hc).1
  · filter_upwards [hf] with u hu
    obtain ⟨c, hc, hfc⟩ := hu
    rw [hfc, (scalar_on_eq_source hp hb hρ s hL σ hV c u hc).2]

/-- Full source normalizer for every t≥0, including zero. The scalar series is
absolutely convergent a.e. and its exponential has a positive finite integral
before any real logarithm is used. FP-13 remains a named external condition. -/
theorem source_normalizer_of_FP13 (hFP13 : FP13Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (t : ℝ) (ht : 0 ≤ t) :
    let τ := physicalCorrection σ t 0
    let hτ := mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht
    let γ := physicalGaussianLaw p b hp hb τ hτ L hL
    let E : SmoothPeriodic L → ℝ :=
      fun u => Real.exp (-(∑' j, σ j * scalarRemainder j L u.val.toFun))
    (∀ᵐ u ∂γ, Summable (fun j => |σ j * scalarRemainder j L u.val.toFun|)) ∧
    Integrable E γ ∧ 0 < ∫ u, E u ∂γ ∧
    (∫⁻ u, ENNReal.ofReal (E u) ∂γ) < ⊤ ∧
    (∫⁻ u, ENNReal.ofReal (E u) ∂γ) = ENNReal.ofReal (∫ u, E u ∂γ) := by
  dsimp only
  obtain ⟨hV, f, _, _, hf, hint, _, _, hpos⟩ :=
    mass_shift_exponential_integrable_of_FP13 hFP13 p b hp hb σ hσ L hL s hs1 hs2 t ht
  obtain ⟨habs, heq⟩ := representative_eq_source_ae
    (lt_trans two_pos hp) hb _ s hL σ hV _ f hf
  have hIE := hint.congr heq
  have hPE := (integral_congr_ae heq) ▸ hpos
  have hreal := normalizer_realization (fun u => Real.exp_pos _) hIE hPE
  refine ⟨habs, hIE, hPE, ?_, hreal.1⟩
  rw [hreal.1]
  exact ENNReal.ofReal_lt_top

/-- Any cofinal exhaustion of the full charge series on an admissible same-field
representative has the same exponential limit; no charge cutoff is built into
the definition. This is a scalar-series statement, not an interchange of a
limit and a Gaussian integral. -/
theorem source_charge_exhaustion {L : ℝ} (σ : ℕ → ℝ) (u : SmoothPeriodic L)
    (habs : Summable (fun j => |σ j * scalarRemainder j L u.val.toFun|))
    (ι : ℕ → Finset ℕ) (hι : Tendsto ι atTop atTop) :
    Tendsto (fun n => Real.exp (-(∑ j ∈ ι n, σ j * scalarRemainder j L u.val.toFun)))
      atTop (𝓝 (Real.exp (-(∑' j, σ j * scalarRemainder j L u.val.toFun)))) := by
  have hsum : Summable (fun j => σ j * scalarRemainder j L u.val.toFun) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using habs
  exact Real.continuous_exp.continuousAt.tendsto.comp ((hsum.hasSum.comp hι).neg)

/-- Every cofinal sequence of symmetric Fourier cutoffs converges to the
same unchanged source scalar on the same field. At EACH Fourier cutoff the
entire charge series is retained. This asserts no limit/integral interchange. -/
theorem source_fourier_cutoff_limit
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (t : ℝ) (ht : 0 ≤ t) :
    let τ := physicalCorrection σ t 0
    let hτ : IsConvexReference p b τ := mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht
    let w := convexSobolevWeight (lt_trans two_pos hp) hτ s
    (∀ c : WeightedCircle w L, Summable (fun j => |σ j * remainderOn w L j c|)) ∧
    ∀ (c : WeightedCircle w L) (u : SmoothPeriodic L),
      smoothFromCoefficients (lt_trans two_pos hp) hb hτ s hL c = u →
      ∀ (κ : ℕ → ℕ), Tendsto κ atTop atTop →
        Tendsto (fun n => Real.exp (-(∑' j, σ j * remainderOn w L j
          (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes (κ n)) c))))
          atTop (𝓝 (Real.exp (-(∑' j, σ j * scalarRemainder j L u.val.toFun)))) := by
  dsimp only
  let τ := physicalCorrection σ t 0
  let hτ := mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht
  let w := convexSobolevWeight (lt_trans two_pos hp) hτ s
  obtain ⟨hVτ, _, hlim⟩ :=
    ScalarLikelihood.weighted_scalar_projection_limit hp hb τ hτ L hL s hs1 hs2
  have hVσ : ∀ c : WeightedCircle w L,
      Summable (fun j => |σ j * remainderOn w L j c|) := by
    intro c
    exact (hVτ c).congr (fun j => congrArg abs (mass_shift_remainder_term σ t w L c j))
  have hscalar (d : WeightedCircle w L) :
      scalarOnDomain w L τ hVτ d = scalarOnDomain w L σ hVσ d :=
    tsum_congr (mass_shift_remainder_term σ t w L d)
  refine ⟨hVσ, ?_⟩
  intro c u hc κ hκ
  have hproj := (hlim c).comp hκ
  change Tendsto (fun n => scalarOnDomain w L τ hVτ
    (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes (κ n)) c))
    atTop (𝓝 (scalarOnDomain w L τ hVτ c)) at hproj
  rw [hscalar c] at hproj
  have hprojσ : Tendsto (fun n => scalarOnDomain w L σ hVσ
      (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes (κ n)) c))
      atTop (𝓝 (scalarOnDomain w L σ hVσ c)) :=
    hproj.congr (fun n => hscalar _)
  have hsrc := (scalar_on_eq_source (lt_trans two_pos hp) hb hτ s hL σ hVσ c u hc).2
  rw [hsrc] at hprojσ
  exact Real.continuous_exp.continuousAt.tendsto.comp hprojσ.neg

end NlsGge.Pressure.MassAnchorConditional


/-! Exact definition candidate only. FP-13 certification is open. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Pressure.MassAnchorConditional
namespace NlsGge.Pressure

private theorem auxiliary_index (p : ℝ) (hp : 2 < p) :
    1 / 2 < (1 / 2 + (1 - 1 / p)) / 2 ∧
    (1 / 2 + (1 - 1 / p)) / 2 < 1 - 1 / p := by
  have h : 1 / p < 1 / 2 := by
    exact one_div_lt_one_div_of_lt two_pos hp
  constructor <;> linarith

/-- The literal varying-reference pressure. The selected exponential is proved
integrable with positive finite normalizer BEFORE this real logarithm is used.
There is no conditional branch and no Fourier cutoff. -/
def massShiftGaussianPressure
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (t : ℝ) (ht : 0 ≤ t) : ℝ :=
  let s := (1 / 2 + (1 - 1 / p)) / 2
  let H := mass_shift_exponential_integrable_of_FP13
    fourier_partition_upper_bound p b hp hb σ hσ L hL s
      (auxiliary_index p hp).1 (auxiliary_index p hp).2 t ht
  let τ := physicalCorrection σ t 0
  let hτ := mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht
  let γ := physicalGaussianLaw p b hp hb τ hτ L hL
  let f := H.choose_spec.choose
  L⁻¹ * Real.log (∫ u, f u ∂γ)

/-- The selected integrand in the exact definition has positive finite real
normalization; it is not an arbitrary function chosen merely for totality. -/
theorem definition_normalizer_positive
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (t : ℝ) (ht : 0 ≤ t) :
    let s := (1 / 2 + (1 - 1 / p)) / 2
    let H := mass_shift_exponential_integrable_of_FP13
      fourier_partition_upper_bound p b hp hb σ hσ L hL s
        (auxiliary_index p hp).1 (auxiliary_index p hp).2 t ht
    let τ := physicalCorrection σ t 0
    let hτ := mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht
    let γ := physicalGaussianLaw p b hp hb τ hτ L hL
    let f := H.choose_spec.choose
    Integrable f γ ∧ 0 < ∫ u, f u ∂γ := by
  dsimp only
  let H := mass_shift_exponential_integrable_of_FP13
    fourier_partition_upper_bound p b hp hb σ hσ L hL
      ((1 / 2 + (1 - 1 / p)) / 2)
      (auxiliary_index p hp).1 (auxiliary_index p hp).2 t ht
  exact ⟨H.choose_spec.choose_spec.2.2.2.1,
    H.choose_spec.choose_spec.2.2.2.2.2.2⟩

end NlsGge.Pressure

/-! Exact exported pressure identities. Intended to follow the unchanged r45
candidate and the complete MassAnchorCharacterization helper in this packet.
No standalone pressure definition is installed in production. -/

namespace NlsGge.Pressure
open NlsGge.Signed.Periodic.CP7FP09Probe
open Filter Topology
open scoped ENNReal

/-- Complete source formula for every original convex reference, every positive
period, and every t≥0. Absolute convergence and positive finite normalization
precede the logarithmic identity. FP-13 is an explicit named condition. -/
theorem massShiftGaussianPressure_characterization (hFP13 : FP13Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (t : ℝ) (ht : 0 ≤ t) :
    let τ := physicalCorrection σ t 0
    let hτ := mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht
    let γ := physicalGaussianLaw p b hp hb τ hτ L hL
    let E : SmoothPeriodic L → ℝ :=
      fun u => Real.exp (-(∑' j, σ j * scalarRemainder j L u.val.toFun))
    (∀ᵐ u ∂γ, Summable (fun j => |σ j * scalarRemainder j L u.val.toFun|)) ∧
    Integrable E γ ∧ 0 < ∫ u, E u ∂γ ∧
    (∫⁻ u, ENNReal.ofReal (E u) ∂γ) < ⊤ ∧
    (∫⁻ u, ENNReal.ofReal (E u) ∂γ) = ENNReal.ofReal (∫ u, E u ∂γ) ∧
    massShiftGaussianPressure p b hp hb σ hσ L hL t ht =
      L⁻¹ * Real.log (∫ u, E u ∂γ) := by
  dsimp only
  obtain ⟨habs, hint, hpos, hfin, hreal⟩ := source_normalizer_of_FP13 hFP13
    p b hp hb σ hσ L hL ((1 / 2 + (1 - 1 / p)) / 2)
    (auxiliary_index p hp).1 (auxiliary_index p hp).2 t ht
  refine ⟨habs, hint, hpos, hfin, hreal, ?_⟩
  let H := mass_shift_exponential_integrable_of_FP13
    fourier_partition_upper_bound p b hp hb σ hσ L hL
      ((1 / 2 + (1 - 1 / p)) / 2)
      (auxiliary_index p hp).1 (auxiliary_index p hp).2 t ht
  have heq := (representative_eq_source_ae (lt_trans two_pos hp) hb _
    ((1 / 2 + (1 - 1 / p)) / 2) hL σ H.choose _ H.choose_spec.choose
    H.choose_spec.choose_spec.2.2.1).2
  change L⁻¹ * Real.log (∫ u, H.choose_spec.choose u ∂_) = _
  exact congrArg (fun Z : ℝ => L⁻¹ * Real.log Z) (integral_congr_ae heq)

/-- The full source identity holds for ANY smooth Gaussian realization with
Fourier symbol S+t, not only the implementation's chosen law. This also covers
any equivalent reconstruction or support presentation of that law. -/
theorem massShiftGaussianPressure_gaussian_choice_independent (hFP13 : FP13Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (t : ℝ) (ht : 0 ≤ t)
    (γ : Measure (SmoothPeriodic L))
    (hγ : γ.map (smoothFourierCoefficients L) =
      fourierCoordinateLaw (fun r => evenSeries σ r + t) L) :
    let E : SmoothPeriodic L → ℝ :=
      fun u => Real.exp (-(∑' j, σ j * scalarRemainder j L u.val.toFun))
    Integrable E γ ∧ 0 < ∫ u, E u ∂γ ∧
    massShiftGaussianPressure p b hp hb σ hσ L hL t ht =
      L⁻¹ * Real.log (∫ u, E u ∂γ) := by
  have hsymbol : evenSeries (physicalCorrection σ t 0) =
      (fun r => evenSeries σ r + t) :=
    funext (mass_shift_symbol (lt_trans two_pos hp) σ hσ t)
  have hmap : γ.map (smoothFourierCoefficients L) =
      fourierCoordinateLaw (evenSeries (physicalCorrection σ t 0)) L := by
    rw [hsymbol]
    exact hγ
  have hγeq := physicalGaussianLaw_unique p b hp hb (physicalCorrection σ t 0)
    (mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht) L hL γ hmap
  rw [hγeq]
  have H := massShiftGaussianPressure_characterization hFP13 p b hp hb σ hσ L hL t ht
  exact ⟨H.2.1, H.2.2.1, H.2.2.2.2.2⟩

/-- Any version of the unchanged source scalar on any admissible weighted
support has the same normalizer and pressure. In particular arbitrary valid
Sobolev indices, scalar-domain proofs, and auxiliary convex SUPPORT references
produce the same value. The physical reference S is kept fixed as in the source. -/
theorem massShiftGaussianPressure_representative_independent (hFP13 : FP13Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (t : ℝ) (ht : 0 ≤ t)
    (ρ : ℕ → ℝ) (hρ : IsConvexReference p b ρ) (s : ℝ)
    (hV : ∀ c : WeightedCircle (convexSobolevWeight (lt_trans two_pos hp) hρ s) L,
      Summable (fun j => |σ j * remainderOn
        (convexSobolevWeight (lt_trans two_pos hp) hρ s) L j c|))
    (f : SmoothPeriodic L → ℝ)
    (hf : ∀ᵐ u ∂physicalGaussianLaw p b hp hb (physicalCorrection σ t 0)
        (mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht) L hL,
      ∃ c : WeightedCircle (convexSobolevWeight (lt_trans two_pos hp) hρ s) L,
        smoothFromCoefficients (lt_trans two_pos hp) hb hρ s hL c = u ∧
        f u = Real.exp (-scalarOnDomain
          (convexSobolevWeight (lt_trans two_pos hp) hρ s) L σ hV c)) :
    let γ := physicalGaussianLaw p b hp hb (physicalCorrection σ t 0)
      (mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht) L hL
    Integrable f γ ∧ 0 < ∫ u, f u ∂γ ∧
    (∫ u, f u ∂γ) =
      ∫ u, Real.exp (-(∑' j, σ j * scalarRemainder j L u.val.toFun)) ∂γ ∧
    massShiftGaussianPressure p b hp hb σ hσ L hL t ht =
      L⁻¹ * Real.log (∫ u, f u ∂γ) := by
  dsimp only
  have heq := (representative_eq_source_ae (lt_trans two_pos hp) hb hρ s hL σ hV _ f hf).2
  have H := massShiftGaussianPressure_characterization hFP13 p b hp hb σ hσ L hL t ht
  have hInt := integral_congr_ae heq
  refine ⟨H.2.1.congr heq.symm, ?_, hInt, ?_⟩
  · rw [hInt]
    exact H.2.2.1
  · rw [hInt]
    exact H.2.2.2.2.2

/-- Direct independence from the internally selected s and every existential
choice in the FP-13 construction. Any other valid s and any proof of the named
FP-13 statement give the same positive finite normalizer and exported value. -/
theorem massShiftGaussianPressure_index_independent (hFP13 : FP13Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (t : ℝ) (ht : 0 ≤ t)
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    let H := mass_shift_exponential_integrable_of_FP13
      hFP13 p b hp hb σ hσ L hL s hs1 hs2 t ht
    let f := H.choose_spec.choose
    let γ := physicalGaussianLaw p b hp hb (physicalCorrection σ t 0)
      (mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht) L hL
    Integrable f γ ∧ 0 < ∫ u, f u ∂γ ∧
    (∫ u, f u ∂γ) =
      ∫ u, Real.exp (-(∑' j, σ j * scalarRemainder j L u.val.toFun)) ∂γ ∧
    massShiftGaussianPressure p b hp hb σ hσ L hL t ht =
      L⁻¹ * Real.log (∫ u, f u ∂γ) := by
  dsimp only
  let H := mass_shift_exponential_integrable_of_FP13
    hFP13 p b hp hb σ hσ L hL s hs1 hs2 t ht
  exact massShiftGaussianPressure_representative_independent hFP13 p b hp hb σ hσ L hL t ht
    (physicalCorrection σ t 0) (mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht)
    s H.choose H.choose_spec.choose H.choose_spec.choose_spec.2.2.1

end NlsGge.Pressure
