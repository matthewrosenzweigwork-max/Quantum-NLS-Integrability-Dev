import NlsGge.Final.Spine


/-!


fixed-period canonical laws `μ_{W,L}` (FP-01 characterization `IsFourierCanonicalLimit`) converge against every bounded
continuous test as the positive real period L → ∞.  Defined by `Classical.choose` from the PROVED exists-unique conjunct
of ST-02 (`NlsGge.Thermodynamic.canonical_smooth_weak_convergence`); characterization `canonicalStaticLaw_spec`
(existence property and uniqueness) and (p, b)-independence `canonicalStaticLaw_indep` in this same file.  Draft
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe

namespace NlsGge.Thermodynamic

/-- `μ_W^∞`: the unique smooth weak limit, as L → ∞, of the fixed-period canonical laws of the admissible symbol
`β` (ST-02).  Chosen from the proved `∃!`; see `canonicalStaticLaw_spec`. -/
def canonicalStaticLaw (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : NlsGge.Signed.IsAdmissible p b β) : ProbabilityMeasure SmoothLocal :=
  Classical.choose (canonical_smooth_weak_convergence p b hp hb β hβ).2

/-- `μ_W^∞ = canonicalStaticLaw p b hp hb β hβ` is characterized by: (1) for EVERY family `ν` of fixed-period laws each
satisfying the FP-01 characterization at its period, and every bounded continuous `f` on Ω, the integrals of `f`
(through the periodic extension `u ↦ u.val`) converge to `∫ f dμ_W^∞` as L → ∞; (2) any probability on Ω with
property (1) equals `μ_W^∞`. -/
theorem canonicalStaticLaw_spec (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : NlsGge.Signed.IsAdmissible p b β) :
    (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
        Tendsto (fun L : {L : ℝ // 0 < L} =>
          ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
          atTop (𝓝 (∫ u : SmoothLocal, f u ∂(canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)))) ∧
    ∀ μ : ProbabilityMeasure SmoothLocal,
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))) →
      μ = canonicalStaticLaw p b hp hb β hβ :=
  ⟨(Classical.choose_spec (canonical_smooth_weak_convergence p b hp hb β hβ).2).1,
    fun μ hμ => (Classical.choose_spec (canonical_smooth_weak_convergence p b hp hb β hβ).2).2 μ hμ⟩

/-- The law does not depend on the auxiliary exponent and radius (p, b): any two admissible pairs for the same `β` give

`R28Check.canonicalLaw_indep`), renamed: uniqueness at (p', b') applied to the existence property at (p, b). -/
theorem canonicalStaticLaw_indep (p b p' b' : ℝ) (hp : 2 < p) (hb : 0 < b) (hp' : 2 < p') (hb' : 0 < b')
    (β : ℕ → ℝ) (hβ : NlsGge.Signed.IsAdmissible p b β) (hβ' : NlsGge.Signed.IsAdmissible p' b' β) :
    canonicalStaticLaw p b hp hb β hβ = canonicalStaticLaw p' b' hp' hb' β hβ' :=
  (canonicalStaticLaw_spec p' b' hp' hb' β hβ').2 _ (canonicalStaticLaw_spec p b hp hb β hβ).1

end NlsGge.Thermodynamic
