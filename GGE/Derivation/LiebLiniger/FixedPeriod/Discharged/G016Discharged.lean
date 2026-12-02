import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_016

 


set_option autoImplicit false
noncomputable section

open MeasureTheory Filter NlsGge
open scoped Topology BigOperators ENNReal BoundedContinuousFunction

namespace LiebLiniger.FixedPeriod.Discharged

open Quantum Spectral Conditional Conditional.Nls004 S5003 S5Charge G011

attribute [local instance] S5Charge.physicalMeasurable S5Charge.physicalBorel
attribute [local instance] S5005.cfgMeasurableSpace S5005.cfgDiscreteMeasurableSpace

/-- Every conclusion of `fld:thm:GGE`, directly for the concrete fixed-period
NLS GGE and its retained physical Gibbs law, with all source data arbitrary.
The nine conjuncts retain exact normalization, partition and weighted action
limits, finite charge distribution and all moments, Weyl and finite-product
limits, every fixed unweighted factorial RDM trace-norm limit, and mixed
charge-Weyl convergence. No Birkhoff or Wigner hypothesis remains. -/
theorem LLFPG016_discharged
    (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    (∀ (ε : ℝ) (hε : 0 < ε),
      (∀ i : FockIdx, 0 ≤ lam L ε hε c i) ∧
      (expNegK L ε hε c hc).IsPositive ∧
      TraceCompression.IsTraceClass (LLFPExtChargeFockBasis L ε hε)
        (expNegK L ε hε c hc) ∧
      TraceCompression.traceNormENN (LLFPExtChargeFockBasis L ε hε)
        (expNegK L ε hε c hc) = quantumPartition L ε hε c ∧
      (1 ≤ quantumPartition L ε hε c ∧
        quantumPartition L ε hε c ≤ freePartition c L ε ∧ freePartition c L ε < ⊤) ∧
      freePartition c L ε = ∏' m : ℤ, ENNReal.ofReal
        ((1 - Real.exp (-ε * NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L)))⁻¹) ∧
      gge L ε hε c hc =
        (((quantumPartition L ε hε c).toReal : ℝ) : ℂ)⁻¹ • expNegK L ε hε c hc ∧
      LLFP_A_014RelEntropy.IsDensity (gge L ε hε c hc) ∧
      TraceCompression.traceNormENN (LLFPExtChargeFockBasis L ε hε)
        (gge L ε hε c hc) = 1 ∧
      TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε)
        (gge L ε hε c hc) = 1) ∧
    (0 < g30TargetNormalizer L c ∧
      Tendsto (fun ε : ℝ => if hε : 0 < ε then
        (quantumPartition L ε hε c).toReal / (freePartition c L ε).toReal else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (g30TargetNormalizer L c))) ∧
    (∀ (s : ℝ), 0 ≤ s →
      IsProbabilityMeasure (S5Tv.weightedClassicalLaw L hc s) ∧
      (∀ (ε : ℝ) (hε : 0 < ε),
        IsProbabilityMeasure (S5Tv.weightedQuantumLaw L hc s ε) ∧
        S5Tv.weightedQuantumLaw L hc s ε =
          (S5005.quantumOccupationLaw L ε hε c).map (S5Tv.scaledConfiguration L s ε)) ∧
      (∀ F : S5Tv.ActionL1 →ᵇ ℝ,
        Tendsto (fun ε : ℝ => ∫ x, F x ∂S5Tv.weightedQuantumLaw L hc s ε)
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, F x ∂S5Tv.weightedClassicalLaw L hc s)))) ∧
    (∀ (F : Finset ℕ) (f : (F → ℝ) →ᵇ ℝ),
      Tendsto (fun ε : ℝ => if hε : 0 < ε then
        ∫ x, f x ∂quantumChargeLaw L ε hε c F else 0)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ u, f (fun j : F => LLFPB4_physicalCharge L j.val u) ∂g30TargetLaw L c)) ∧
      Tendsto (fun ε : ℝ => if hε : 0 < ε then
        TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε)
          (gge L ε hε c hc * jointChargeFunctionalCalculus L ε hε F f) else 0)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∫ u, f (fun j : F => LLFPB4_physicalCharge L j.val u)
          ∂g30TargetLaw L c : ℝ) : ℂ))) ∧
    (∀ (F : Finset ℕ) (P : MvPolynomial F ℂ),
      Integrable (fun u => MvPolynomial.eval
        (fun j : F => ((LLFPB4_physicalCharge L j.val u : ℝ) : ℂ)) P) (g30TargetLaw L c) ∧
      (∀ (ε : ℝ) (hε : 0 < ε),
        Summable (fun i : FockIdx => ‖(ggeSymbol L ε hε c i : ℂ) *
          polyEval P (jointChargeEigenvalues L ε hε F i)‖)) ∧
      Tendsto (fun ε : ℝ => if hε : 0 < ε then
        polyChargeExpectation L ε hε F hc P else 0)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ u, MvPolynomial.eval
          (fun j : F => ((LLFPB4_physicalCharge L j.val u : ℝ) : ℂ)) P ∂g30TargetLaw L c))) ∧
    (∀ (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
      {ι : Type*} (b : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))),
      Tendsto (fun ε : ℝ => if hε : 0 < ε then
        TraceCompression.diagonalTrace b
          (gge L ε hε c hc * exponentialWeyl (volume : Measure (AddCircle L)) ε f) else 0)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
          ∂g30TargetLaw L c))) ∧
    (∀ (r : ℕ) (f : Fin r → Lp ℂ 2 (volume : Measure (AddCircle L)))
      {ι : Type*} (b : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))),
      Tendsto (fun ε : ℝ => if hε : 0 < ε then
        TraceCompression.diagonalTrace b
          (gge L ε hε c hc *
            (List.ofFn fun a => exponentialWeyl (volume : Measure (AddCircle L)) ε (f a)).prod)
        else 0) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ u, ∏ a, Complex.exp
          (2 * Complex.I * (((inner ℂ (f a) u).re : ℝ) : ℂ)) ∂g30TargetLaw L c))) ∧
    (∀ (k : ℕ), 1 ≤ k →
      Integrable (LLFPB6_physicalTC (volume : Measure (AddCircle L)) k) (g30TargetLaw L c) ∧
      Tendsto (fun ε : ℝ =>
        ‖(if hε : 0 < ε then (ε ^ k) • quantumEnsembleRDM L hc k ε hε else 0) -
          (∫ u, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u ∂g30TargetLaw L c)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∀ (F : Finset ℕ) (P : MvPolynomial F ℂ)
      (f : Lp ℂ 2 (volume : Measure (AddCircle L))),
      (∀ (ε : ℝ) (hε : 0 < ε),
        (∀ u : (G014bPolynomialOp L ε hε F P).domain,
          LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1)
            (u : FockSpace (volume : Measure (AddCircle L))) =
              gge L ε hε c hc (G014bPolynomialOp L ε hε F P u)) ∧
        TraceCompression.IsTraceClass (LLFPExtChargeFockBasis L ε hε)
          (LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1)) ∧
        TraceCompression.IsTraceClass (LLFPExtChargeFockBasis L ε hε)
          (LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1) *
            exponentialWeyl (volume : Measure (AddCircle L)) ε f)) ∧
      Integrable (fun u : LLFPPeriodPhysicalL2 L => MvPolynomial.eval
        (fun j : F => ((LLFPB4_physicalCharge L j.val u : ℝ) : ℂ)) P *
          Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))) (g30TargetLaw L c) ∧
      Tendsto (fun ε : ℝ => if hε : 0 < ε then
        TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε)
          (LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1) *
            exponentialWeyl (volume : Measure (AddCircle L)) ε f) else 0)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ u : LLFPPeriodPhysicalL2 L, MvPolynomial.eval
          (fun j : F => ((LLFPB4_physicalCharge L j.val u : ℝ) : ℂ)) P *
            Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ)) ∂g30TargetLaw L c))) :=
  G016.fixed_period_full_quantum_gge_classical_limit L hc

end LiebLiniger.FixedPeriod.Discharged
