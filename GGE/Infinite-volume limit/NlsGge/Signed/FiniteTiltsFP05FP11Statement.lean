import NlsGge.Signed.FixedChargeReservesConsequences

/-!
FP-05 lemmas only (hard-chain, round 42).  Body VERBATIM; explicit binders turned into ∀.  The literal `CP7FP11Probe`
definitions are the hierarchy's built copies in `FixedChargeReservesConsequences`.  Never a hypothesis of a root. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic
open CP7FP11Probe

/-- `thm:FP-11` (approved statement, as a proposition; NOT proved here). -/
def FP11Statement : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L) (k : ℕ),
    let d : ℝ := η * factorialWeight p b k / 4
    ∃ (hEF : ∀ N : ℕ, FourierEnergySummable σ L hL N)
      (hPF : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hEF N))
      (hFF : ∀ N : ℕ, fourierPartition σ L hL N (hEF N) < ⊤)
      (hEG : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hPG : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ))
      (hFG : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ) < ⊤),
    let νF := fun N => fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)
    let νG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)
    ∃ μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧
      (∀ N, IsProbabilityMeasure (νF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νG Λ)) ∧
      -- Canonical identification of μ, with no assumed convergence or arbitrary choice.
      (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
          Tendsto (fun j => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νG (Λs j))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
      -- Nonnegative expectations remain extended-real until this finiteness conclusion.
      let w : SmoothPeriodic L → ℝ≥0∞ := fun u =>
        ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun))
      Measurable w ∧
      ((⨆ N : ℕ, ∫⁻ u, w u ∂νF N) +
        (⨆ Λ : Finset ℤ, ∫⁻ u, w u ∂νG Λ) + ∫⁻ u, w u ∂μ < ⊤)

end NlsGge.Signed.Periodic
