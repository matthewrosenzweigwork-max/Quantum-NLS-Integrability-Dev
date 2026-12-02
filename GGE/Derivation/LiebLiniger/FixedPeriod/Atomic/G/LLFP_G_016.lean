import LiebLiniger.FixedPeriod.Discharged.G004Discharged
import LiebLiniger.FixedPeriod.Discharged.G006Discharged
import LiebLiniger.FixedPeriod.Discharged.G013Discharged
import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_015
import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_007
import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_010
import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_013
import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_014

/-! LLFP-G-016: assembly of every conclusion of `fld:thm:GGE` for the
concrete fixed-period NLS model. Source SHA-256
25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561,
statement lines 147-170, standing conventions 54-128, proof 1215-1254.
This is an author package; independent review and acceptance are separate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter NlsGge
open scoped Topology BigOperators ENNReal BoundedContinuousFunction

namespace LiebLiniger.FixedPeriod.G016

open Quantum Spectral Conditional Conditional.Nls004 S5003 S5Charge G011

attribute [local instance] S5Charge.physicalMeasurable S5Charge.physicalBorel
attribute [local instance] S5005.cfgMeasurableSpace S5005.cfgDiscreteMeasurableSpace

/-- The complete fixed-period quantum GGE classical limit, with the concrete
GGE, physical Gibbs measure and maximal spectral charge polynomial.

The nine conjuncts give exact normalization, relative partition convergence,
weighted-action weak convergence, finite charge distribution and spectral
tests, all joint moments, Weyl convergence, finite Weyl products, every fixed
unweighted factorial RDM in trace norm, and mixed charge-Weyl convergence.
Integrability, absolute summability and trace-class assertions accompany the
corresponding totalized expressions. The coefficient sequence is unrestricted
within `CoefficientBounds`; no Birkhoff or Wigner premise is present.
-/
theorem fixed_period_full_quantum_gge_classical_limit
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
            Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ)) ∂g30TargetLaw L c))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    have h := Quantum.llfp_s5_003 L ε hε hc
    exact ⟨lam_nonneg L ε hε hc, h.2.2.1.1, h.2.2.1.2.2.1,
      traceNormENN_expNegK L ε hε hc,
      ⟨one_le_quantumPartition L ε hε, quantumPartition_le_free L ε hε hc,
        (free_partition_finite hc L ε Fact.out hε).1⟩,
      rfl, rfl, gge_isDensity L ε hε hc, traceNormENN_gge L ε hε hc,
      diagonalTrace_gge L ε hε hc⟩
  · refine ⟨S5Density.classicalNormalizer_pos L hc, ?_⟩
    apply (S5Density.relative_partition_tendsto L hc).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos : 0 < ε := hε
    rw [dite_eq_left hpos, S5Density.quantumNormalizer_eq L hc ε hpos]
    rfl
  · intro s hs
    exact ⟨S5Tv.weightedClassicalLaw_probability L hc s,
      fun ε hε => ⟨S5Tv.weightedQuantumLaw_probability L hc s ε hε,
        S5Tv.weightedQuantumLaw_eq_map L hc s ε hε⟩,
      fun F => S5Tv.llfp_s5_010 L hc s hs F⟩
  · intro F f
    refine ⟨?_, exact_charge_joint_spectral_tendsto L hc F f⟩
    have h := exact_charge_vector_distribution_tendsto L hc F f
    simpa only [classicalChargeVector_eq_physical] using h
  · intro F P
    have h := exact_charge_polynomial_expectation_tendsto L hc F P
    exact ⟨h.1, fun ε hε => (polyChargeExpectation_summable L hc F P ε hε).1, h.2⟩
  · intro f ι b
    exact Discharged.LLFPG004_discharged hc L f b
  · intro r f ι b
    exact Discharged.LLFPG006_discharged hc L r f b
  · intro k hk
    exact ⟨(Discharged.LLFPG011_discharged L hc k hk).1,
      Discharged.LLFPG013_discharged L hc k hk⟩
  · intro F P f
    refine ⟨?_, G015.mixed_charge_weyl_tendsto L hc F P f
      (fun ε hε => LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1))
      (fun ε hε u => G014bProduct_eq_gge_polynomial L ε hε hc F P u)⟩
    intro ε hε
    refine ⟨G014bProduct_eq_gge_polynomial L ε hε hc F P,
      (LLFPB6_traceNorm_toOperator (LLFPExtChargeFockBasis L ε hε) _).1, ?_⟩
    rw [← (LLFPG014_weyl_nuclear_support L ε hε hc F P f).1]
    exact (LLFPB6_traceNorm_toOperator (LLFPExtChargeFockBasis L ε hε) _).1

end LiebLiniger.FixedPeriod.G016
