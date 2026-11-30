import NlsGge.Probability.TailConditionalTotalVariationKernel
import NlsGge.Probability.TailConditionalTotalVariationDisint

/-! PB-20 steps R1 and R2 (owned by the PB-20 worker; generic helpers, not the main theorem).
R1 (`good_fibre_ae`): if the density `k0` of K0 is normalized P-a.e. along `Y0`, then the averaged density
`kn (Yn ω) x = ∫ k0(Y0 ω', x) dR_n(Yn ω)(ω')` integrates to one in `x` for P-a.e. ω, i.e. `Yn ω` is a good fibre
of the normalization `knDens`. Route: L1 (`lintegral_condDistrib_setLIntegral`) applied to `h ω' = ∫ k0(Y0 ω', x) dp`,
which equals one P-a.e., gives `∫ h dR_n(y) = 1` μ-a.e. for μ = P.map Yn; Tonelli identifies this with `∫ kn(y,x) dp`.
R2 (`knKernel_apply_good`): on a good fibre, `K(y)(A) = ∫ (∫_A k0(Y0 ω', x) dp(x)) dR(y)(ω')` for every measurable A. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace NlsGge.Probability

/-- R2: on a good fibre the normalized kernel is the regular average of the set-integrals of `k0`. -/
theorem knKernel_apply_good {Y Ω E0 E : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace E0]
    [MeasurableSpace E] (R : Kernel Y Ω) [IsMarkovKernel R] (Y0 : Ω → E0) (hY0 : Measurable Y0)
    (k0 : E0 → E → ℝ≥0∞) (hk0 : Measurable (Function.uncurry k0))
    (p : Measure E) [IsProbabilityMeasure p] (y : Y) (hy : y ∈ knGood p (knAvg R Y0 k0))
    {A : Set E} (hA : MeasurableSet A) :
    knKernel p (knAvg R Y0 k0) y A = ∫⁻ ω', (∫⁻ x in A, k0 (Y0 ω') x ∂p) ∂(R y) := by
  have hkn := knAvg_uncurry_measurable (R := R) hY0 hk0
  rw [knKernel_apply hkn y hA]
  have hm : Measurable (fun q : E × Ω => k0 (Y0 q.2) q.1) :=
    hk0.comp ((hY0.comp measurable_snd).prodMk measurable_fst)
  calc ∫⁻ x in A, knDens p (knAvg R Y0 k0) y x ∂p
      = ∫⁻ x in A, knAvg R Y0 k0 y x ∂p := by
        refine lintegral_congr fun x => ?_
        simp [knDens, hy]
    _ = ∫⁻ x in A, ∫⁻ ω', k0 (Y0 ω') x ∂(R y) ∂p := rfl
    _ = ∫⁻ ω', ∫⁻ x in A, k0 (Y0 ω') x ∂p ∂(R y) := lintegral_lintegral_swap hm.aemeasurable

/-- R1: the averaged density is normalized at `Yn ω` for P-a.e. ω, provided `∫ k0(Y0 ω, x) dp(x) = 1` P-a.e. -/
theorem good_fibre_ae {Ω E0 E' E : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace E0] [MeasurableSpace E'] [StandardBorelSpace E'] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Yn : Ω → E') (hYn : Measurable Yn)
    (Y0 : Ω → E0) (hY0 : Measurable Y0) (k0 : E0 → E → ℝ≥0∞) (hk0 : Measurable (Function.uncurry k0))
    (p : Measure E) [IsProbabilityMeasure p]
    (hnorm : ∀ᵐ ω ∂P, ∫⁻ x, k0 (Y0 ω) x ∂p = 1) :
    ∀ᵐ ω ∂P, Yn ω ∈ knGood p (knAvg (condDistrib (fun ω : Ω => ω) Yn P) Y0 k0) := by
  set R : Kernel E' Ω := condDistrib (fun ω : Ω => ω) Yn P with hR
  set h : Ω → ℝ≥0∞ := fun ω' => ∫⁻ x, k0 (Y0 ω') x ∂p with hh_def
  have hhm : Measurable h := by
    have hF : Measurable (fun q : Ω × E => k0 (Y0 q.1) q.2) :=
      hk0.comp ((hY0.comp measurable_fst).prodMk measurable_snd)
    exact hF.lintegral_prod_right' (ν := p)
  set g : E' → ℝ≥0∞ := fun y => ∫⁻ ω', h ω' ∂(R y) with hg
  have hgm : Measurable g := hhm.lintegral_kernel
  have hm2 : Measurable (fun q : E × Ω => k0 (Y0 q.2) q.1) :=
    hk0.comp ((hY0.comp measurable_snd).prodMk measurable_fst)
  -- Tonelli: the averaged density integrates to `g y` in x for every fibre
  have hfg : ∀ y, ∫⁻ x, knAvg R Y0 k0 y x ∂p = g y := fun y => lintegral_lintegral_swap hm2.aemeasurable
  -- `g = 1` μ-a.e. for μ = P.map Yn, via L1 on every Borel set
  have hh1 : ∀ᵐ ω ∂P, h ω = 1 := by
    filter_upwards [hnorm] with ω hω
    exact hω
  have hg1 : g =ᵐ[P.map Yn] fun _ => (1 : ℝ≥0∞) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hgm measurable_const ?_
    intro B hB _
    rw [setLIntegral_map hB hgm hYn, setLIntegral_map hB measurable_const hYn]
    rw [lintegral_condDistrib_setLIntegral P Yn hYn h hhm hB]
    exact lintegral_congr_ae (ae_restrict_of_ae hh1)
  have hgood : ∀ᵐ ω ∂P, g (Yn ω) = 1 := ae_of_ae_map hYn.aemeasurable hg1
  filter_upwards [hgood] with ω hω
  show ∫⁻ x, knAvg R Y0 k0 (Yn ω) x ∂p = 1
  rw [hfg]
  exact hω

end NlsGge.Probability
